import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31512 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304224555201) (lf 155655) (lf 155655)) (node (lf 810740302977712260) (lf 138551552344108) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 128107132035271) (lf 9371954901322555981888) (lf 128107132035271) (lf 128107132035271)) (node (lf 13208337187768711561254) (lf 8560289130689348747284) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4228243471) (lf 1135024766928781398) (lf 4228243471) (lf 4228243471)) (node (lf 14966972559) (lf 108860778528776) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845590572) (lf 127557308317776) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 85769423519772) (lf 16711622825) (lf 16711622825)) (node (lf 14832853203) (lf 6936714439023520940044) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 114362363281476) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237020685) (lf 107212853051420) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 1035937876733116456) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 7231970431693979353102) (lf 1843297) (lf 1843297)) (lf 139105067049149))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 745539) (lf 126457259884646) (lf 745539) (lf 745539)) (node (lf 57731273498665) (lf 8707601877799440515098) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11745353871) (lf 3350935) (lf 11745353871) (lf 11745353871)) (node (lf 12886327464) (lf 126456924340326) (lf 12886327464) (lf 12886327464)) (node (lf 6107586579) (lf 8191237149027105013768) (lf 6107586579) (lf 6107586579)) (node (lf 61030076833839) (lf 129757271130206) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671546503) (lf 3285391) (lf 10671546503) (lf 10671546503)) (node (lf 137451705696443) (lf 900825489059872796) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332555767837) (lf 8781532961585907662860) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926621024313) (lf 8781695121958818873412) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 990895282651873420) (lf 1116999920441557020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441222253865320504) (lf 109963242799148) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 6913040483) (lf 8781641049076476379150) (lf 6913040483) (lf 6913040483)) (lf 9445872510601273245884))) (node (node (node (lf 13221798021) (lf 3391763) (lf 13221798021) (lf 13221798021)) (node (lf 12416524453) (lf 1008911878976176192) (lf 12416524453) (lf 12416524453)) (node (lf 1794187) (lf 9298194964217533874272) (lf 1794187) (lf 1794187)) (node (lf 136904835899593) (lf 9445777885523826507802) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10109185061857406386195) (lf 3342663) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 1098979476296204436) (lf 7084252369413516525592) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 7231763265011608305676) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144045712696787118) (lf 8117504231320823922724) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 84122707067016) (lf 3449251) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738221977629) (lf 1008892085954936860) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103053717661) (lf 140746884644876) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523849851) (lf 8560289158177139441734) (lf 8523849851) (lf 8523849851))) (node (node (lf 855771350710796430) (lf 1144021518340046878) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 1008922871206674476) (lf 1630403) (lf 1630403)) (node (lf 57731139018789) (lf 122055723565076) (lf 57731139018789) (lf 57731139018789)) (lf 1153061709118423230))) (node (node (node (lf 13356032135) (lf 3195173) (lf 13356032135) (lf 13356032135)) (node (lf 1342130966160048162) (lf 126457260105830) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449747535) (lf 78074452492296) (lf 7449747535) (lf 7449747535)) (node (lf 16040960235) (lf 127555966140476) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182836931263069331474) (lf 3408215) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3825639465) (lf 9371657643955939688476) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 7231817308207136849932) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007699) (lf 108864268189756) (lf 1007699) (lf 1007699))) (node (node (lf 102815008792731) (lf 878294296514854936) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472885) (lf 900825489194090526) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664121374) (lf 8117261024846317568014) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889607277) (lf 127558113624156) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 55528088969251) (lf 107214463729708) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172895966150788) (lf 9298167918430513791028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134705812644005) (lf 108861583835156) (lf 134705812644005) (lf 134705812644005)) (lf 70926889590849)))) (node (node (node (node (lf 548883) (lf 1157564759124213952) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 109964250431534) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455598217) (lf 1117009269243183188) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407277777063) (lf 90170288537626) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3522869) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 123152819290179) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271053890756686) (lf 122054918258696) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135037413930598604) (lf 1802332) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080579607) (lf 3539301) (lf 2080579607) (lf 2080579607)) (node (lf 4228358203) (lf 8264925057125391384604) (lf 4228358203) (lf 4228358203)) (node (lf 16846151899) (lf 8707601870102859120652) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 9445669822222513602628) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914386186389) (lf 864776899690758172) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575583) (lf 8265096200508301541416) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313297) (lf 7674728318260832927758) (lf 70925010313297) (lf 70925010313297)) (lf 141304224653533))) (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 109963646165050) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695949) (lf 1135043458961997944) (lf 1695949) (lf 1695949)) (node (lf 66528037642341) (lf 8117450182627737239578) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171593) (lf 3522881) (lf 1171593) (lf 1171593)) (node (lf 11363716799950966136868) (lf 136348770959472) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14698602707) (lf 114358336749576) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 130857453863016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1008916278163537948) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 8560181039900245147660) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1693419988130267192) (lf 8191291226307494019142) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 34636696870927) (lf 1144021518205829148) (lf 34636696870927) (lf 34636696870927)) (node (lf 17248559295) (lf 1135009369000722476) (lf 17248559295) (lf 17248559295)) (node (lf 15369789603) (lf 84672327663636) (lf 15369789603) (lf 15369789603)) (lf 14093889002893577273406))) (node (node (node (lf 1543577607) (lf 3408153) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160357) (lf 105562445316160) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832771277) (lf 9298276029010826690656) (lf 14832771277) (lf 14832771277)) (node (lf 1117020816129425608) (lf 114360215797796) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403111059) (lf 3260747) (lf 10403111059) (lf 10403111059)) (node (lf 516135) (lf 8264898033328603856920) (lf 516135) (lf 516135)) (node (lf 134704470204565) (lf 81373255860236) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856946257) (lf 127554355527716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 1026906484464451612) (lf 33538661785629) (lf 33538661785629)) (node (lf 9298167940976811278492) (lf 9445723834631716569100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8255135803) (lf 9445777909713082318918) (lf 8255135803) (lf 8255135803))) (node (node (lf 999903581552427150) (lf 878307491728326696) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1459221260487139394) (lf 1008901981559586862) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 64328208785445) (lf 140747421515796) (lf 64328208785445) (lf 64328208785445)) (lf 70927023841401))) (node (node (node (lf 145137145552902) (lf 3375401) (lf 145137145552902) (lf 145137145552902)) (node (lf 3020201997) (lf 136352864755832) (lf 3020201997) (lf 3020201997)) (node (lf 5302181903) (lf 8190993954647226564616) (lf 5302181903) (lf 5302181903)) (node (lf 16846282987) (lf 1605700) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525670547) (lf 3539287) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543129) (lf 8264898035527627112476) (lf 4362543129) (lf 4362543129)) (node (lf 122060220711062) (lf 90169349013516) (lf 122060220711062) (lf 122060220711062)) (node (lf 2007267) (lf 114361826410556) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 878307490654584856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1135012671898730676) (lf 8486511167091189219358) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140202833862871) (lf 107761669537806) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889361469) (lf 127558247841886) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528894341157) (lf 107215269134380) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1144024268998164538) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497435301) (lf 8191291198819703324692) (lf 130307497435301) (lf 130307497435301)) (lf 70926621089889)))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 1138821) (lf 1138821)) (node (lf 6912548903) (lf 1135014320159031342) (lf 6912548903) (lf 6912548903)) (node (lf 936859236700815496) (lf 123158725001312) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071984270166999238) (lf 1261594) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 147337511141389) (lf 3506487) (lf 147337511141389) (lf 147337511141389)) (node (lf 16040583343) (lf 1135030264486920288) (lf 16040583343) (lf 16040583343)) (node (lf 184725470445649) (lf 140746616209416) (lf 184725470445649) (lf 184725470445649)) (node (lf 1135037413930598604) (lf 1949806) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5838659603) (lf 3457383) (lf 5838659603) (lf 5838659603)) (node (lf 8254906427) (lf 8264952078723155656732) (lf 8254906427) (lf 8254906427)) (node (lf 9224371956933029675162) (lf 8560136003903971360780) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 129755526299716) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730843) (lf 954870333855924252) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 8486529186987256873000) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 8560172033800502018062) (lf 141302345490641) (lf 141302345490641)) (lf 139104664527037))) (node (node (node (lf 10000343173) (lf 3260685) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440740) (lf 102263910432826) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679499) (lf 8486511196778003169364) (lf 1679499) (lf 1679499)) (node (lf 13282160193960349040680) (lf 120956614574106) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1712265) (lf 3227973) (lf 1712265) (lf 1712265)) (node (lf 101716973625493) (lf 139647305891952) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 127552476479496) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 140753461313646) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1261021641035644936) (lf 3424627) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723839311931) (lf 1135017067730141212) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218715) (lf 8191291194421656813580) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 120959567364166) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613777399830) (lf 864777999202385950) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 123158724870188) (lf 17248559289) (lf 17248559289)) (node (lf 8634112179769926238370) (lf 8117261028144852451348) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358887647))) (node (node (node (lf 4764852231) (lf 3522841) (lf 4764852231) (lf 4764852231)) (node (lf 15637749897) (lf 1135012668542779456) (lf 15637749897) (lf 15637749897)) (node (lf 13758931085) (lf 1117018059967430756) (lf 13758931085) (lf 13758931085)) (node (lf 1117020816129196200) (lf 127554355527716) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 1515687) (lf 9371756720948718764056) (lf 1515687) (lf 1515687)) (node (lf 1098995421161226388) (lf 7674512144379207122956) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926084186217) (lf 8191345250811324891172) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (node (lf 95509714830349899516968988) (lf 9150620974244193681436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690034775) (lf 8707908114877520871436) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980598971) (lf 129756331606096) (lf 16980598971) (lf 16980598971))) (node (node (lf 319523) (lf 963877533915988008) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 7822284277342989189172) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425509) (lf 7305757411287486660628) (lf 128108474425509) (lf 128108474425509)) (lf 70927023808625))) (node (node (node (lf 92919001325703) (lf 3506473) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234829) (lf 139651400097918) (lf 7315234829) (lf 7315234829)) (node (lf 14027448519) (lf 8191020976244990836744) (lf 14027448519) (lf 14027448519)) (node (lf 68727060930667) (lf 129755526299716) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117108525703317) (lf 3244381) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639513) (lf 9150341751067296202780) (lf 8120639513) (lf 8120639513)) (node (lf 6241869907) (lf 114358605185036) (lf 6241869907) (lf 6241869907)) (node (lf 1859795) (lf 130854501072956) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 1026927927625547800) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 7084360464600666636328) (lf 4362592315) (lf 4362592315)) (node (lf 140202699612375) (lf 127552879132686) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792889672658419772) (lf 129757942218856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10773348927599370608674) (lf 123158389325868) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466157489772093634) (lf 954873085050912832) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8707908163813707907236) (lf 122055723565076) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 141304359002361)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 954870335466537012) (lf 15503532199) (lf 15503532199)) (node (lf 1044949476249731208) (lf 1035953272043389028) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1071983720075411622) (lf 130852219371546) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1216014782356905990) (lf 3506491) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 12953444521) (lf 125357412712548) (lf 12953444521) (lf 12953444521)) (node (lf 15101206729) (lf 7305757404690416893960) (lf 15101206729) (lf 15101206729)) (node (lf 62129856929839) (lf 129757136912476) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268893319) (lf 3195245) (lf 10268893319) (lf 10268893319)) (node (lf 138001528627387) (lf 8264979100320919928860) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332555816989) (lf 8117450174931155845132) (lf 53332555816989) (lf 53332555816989)) (node (lf 16443547829) (lf 8560280149878373056580) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730829) (lf 1026927927893983260) (lf 121508719730829) (lf 121508719730829)) (node (lf 1441187619047702584) (lf 9150620980841263448104) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589668572) (lf 122055320911886) (lf 140752589668572) (lf 140752589668572)) (lf 9445872513900345131196))) (node (node (node (lf 11074117765) (lf 3211535) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 1144021520219095098) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695883) (lf 9298185950421209350228) (lf 1695883) (lf 1695883)) (node (lf 128108608659625) (lf 130852219371546) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1812111379) (lf 3162439) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 1144050654123114616) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 8560289124092278980616) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773255855) (lf 8707709969688055742500) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1261038683667202056) (lf 3252619) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 33539064438813) (lf 9298113862040845713436) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218709) (lf 122055186694156) (lf 139103322218709) (lf 139103322218709)) (node (lf 140754200461496) (lf 130855172161606) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 122606218076303) (lf 86870747643934) (lf 122606218076303) (lf 122606218076303)) (node (lf 581699) (lf 136352864600108) (lf 581699) (lf 581699)) (node (lf 55531981545509) (lf 107762072190996) (lf 55531981545509) (lf 55531981545509)) (lf 140204578824383))) (node (node (node (lf 10134610055) (lf 3293467) (lf 10134610055) (lf 10134610055)) (node (lf 3959808045) (lf 116561655914580) (lf 3959808045) (lf 3959808045)) (node (lf 8707854109071898083468) (lf 7231754255613330292744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893035) (lf 107764756545596) (lf 893035) (lf 893035))) (node (node (lf 29139004497941) (lf 3342673) (lf 29139004497941) (lf 29139004497941)) (node (lf 1368215) (lf 1008889886931681304) (lf 1368215) (lf 1368215)) (node (lf 1540282755446358038) (lf 8781316788803793485836) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 13577380161132323242088) (lf 8707908128071660404772) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10404369013426501156891) (lf 3473791) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399665309) (lf 9298275991627431346204) (lf 103916399665309) (lf 103916399665309)) (node (lf 52232909938719) (lf 6936642382528994508814) (lf 52232909938719) (lf 52232909938719)) (node (lf 16846250171) (lf 8781641085360360095824) (lf 16846250171) (lf 16846250171))) (node (node (lf 15235080355) (lf 1116999921246863400) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 1035937877538422836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134706081112293) (lf 107762072190996) (lf 134706081112293) (lf 134706081112293)) (lf 70927023743041))) (node (node (node (lf 11342651529) (lf 3309867) (lf 11342651529) (lf 11342651529)) (node (lf 59927477723149) (lf 1135023667417153620) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972615) (lf 84671522357256) (lf 14966972615) (lf 14966972615)) (node (lf 68726792429613) (lf 127556637229126) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117110136283269) (lf 3162463) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711622837) (lf 864776894657429532) (lf 16711622837) (lf 16711622837)) (node (lf 6107586587) (lf 127552744914956) (lf 6107586587) (lf 6107586587)) (node (lf 8121131109) (lf 8707908141265799938108) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025421) (lf 878288799225069596) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341807) (lf 8265006128515753967656) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 6936714440123032567822) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224768221) (lf 8560289170271767347292) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 99517145063557) (lf 13087146028) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466157489704943750) (lf 8486511185782886891584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 140747421515796) (lf 1892455) (lf 1892455)) (lf 141304358969537))))) (node (node (node (node (node (lf 286727) (lf 141303956119745) (lf 286727) (lf 286727)) (node (lf 1026919682362613922) (lf 139647305891884) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912455614601) (lf 9372062987713613070400) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407277777123) (lf 9445777882225291624468) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155211) (lf 3424565) (lf 1155211) (lf 1155211)) (node (lf 7449468943) (lf 1144031966183538774) (lf 7449468943) (lf 7449468943)) (node (lf 16040714383) (lf 114358336749576) (lf 16040714383) (lf 16040714383)) (node (lf 13429788193594314358828) (lf 129756331606096) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822230220957683957892) (lf 3375461) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622809) (lf 1116978477548273692) (lf 16711622809) (lf 16711622809)) (node (lf 16846135515) (lf 7231862344203410636812) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 8117504248913009967172) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569877) (lf 878297595318222876) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341855) (lf 109962437984296) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 7305757407988951777294) (lf 53332690051153) (lf 53332690051153)) (lf 141304224719085))) (node (node (node (lf 1335435) (lf 3178761) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 1135014320561684532) (lf 15503515783) (lf 15503515783)) (node (lf 876611) (lf 1117019164847833190) (lf 876611) (lf 876611)) (node (lf 66528037642343) (lf 7305757414586021543962) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 1117019164512288870) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 8560172030501967134728) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 130856782774366) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429708439) (lf 3309935) (lf 14429708439) (lf 14429708439)) (node (lf 1126004373065261210) (lf 7822284264148849655836) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725987057693) (lf 9445615748240659480588) (lf 68725987057693) (lf 68725987057693)) (node (lf 1693423836756607080) (lf 9445777908613570691140) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 8117414155484147122316) (lf 1134992877333479452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441222253865304120) (lf 1135006070465789996) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7181492323) (lf 8560289127390813863950) (lf 7181492323) (lf 7181492323)) (lf 2089087))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342749833) (lf 1008913531800387648) (lf 11342749833) (lf 11342749833)) (node (lf 1925259) (lf 1117015860944175200) (lf 1925259) (lf 1925259)) (node (lf 136904835899561) (lf 103365099356196) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319459988) (lf 900805697581842456) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 134705007206597) (lf 78074720927756) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712428351662) (lf 8707800041680603316260) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 101165338640532) (lf 3473785) (lf 101165338640532) (lf 101165338640532)) (node (lf 68723839311925) (lf 9150593952646429409308) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344076) (lf 8191345237617185357836) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615707) (lf 8781650087062056714310) (lf 8389615707) (lf 8389615707))) (node (node (lf 999886538786652302) (lf 92368305225768) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 1135023662652096556) (lf 1728707) (lf 1728707)) (node (lf 64328745918533) (lf 127553281785876) (lf 64328745918533) (lf 64328745918533)) (lf 1153061708313116862))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1342130966965370924) (lf 126457260564582) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465167) (lf 6936615357632695353352) (lf 5436465167) (lf 5436465167)) (node (lf 15906726115) (lf 129754989428796) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981059645553156114) (lf 3424599) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3825639449) (lf 756690502258327580) (lf 3825639449) (lf 3825639449)) (node (lf 122060220809414) (lf 84671790792716) (lf 122060220809414) (lf 122060220809414)) (node (lf 811091) (lf 8117459208518689669180) (lf 811091) (lf 811091))) (node (node (lf 102815008776339) (lf 83572212203544) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472861) (lf 1008916278297755678) (lf 139101174472861) (lf 139101174472861)) (node (lf 105785658228184424395685918) (lf 8191048001141289992206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 68727732019293) (lf 129757136912476) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29140078370853) (lf 102263909990444) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 9298023806540972556346) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 8560181044298291658772) (lf 128108474179749) (lf 128108474179749)) (lf 70926889525345)))) (node (node (node (node (lf 548899) (lf 1157564758855778496) (lf 548899) (lf 548899)) (node (lf 1026919682362613892) (lf 1026927929101942830) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128106595131529) (lf 1144030867007455316) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608413863) (lf 103364428267546) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 17985404941) (lf 3359031) (lf 17985404941) (lf 17985404941)) (node (lf 11745419407) (lf 123158389456992) (lf 11745419407) (lf 11745419407)) (node (lf 184724396580942) (lf 127552476479496) (lf 184724396580942) (lf 184724396580942)) (node (lf 138554371817700) (lf 1818718) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1677910023) (lf 3359079) (lf 1677910023) (lf 1677910023)) (node (lf 4094124059) (lf 6862999529118679597084) (lf 4094124059) (lf 4094124059)) (node (lf 14967070875) (lf 7305757406889440149516) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 120959433146436) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506572230805) (lf 878307490923020316) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114341567) (lf 9298113868637915480104) (lf 17114341567) (lf 17114341567)) (node (lf 1585337444088905808) (lf 107761669537806) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 141304224653501))) (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 31338833158153) (lf 109964250529850) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679555) (lf 1144050658216755320) (lf 1679555) (lf 1679555)) (node (lf 62129454227497) (lf 108861986488346) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1712271) (lf 3547567) (lf 1712271) (lf 1712271)) (node (lf 11363716799950966136852) (lf 136352529055856) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14430134419) (lf 8117504215927661133832) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567638062) (lf 140753058660456) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 13745439023113) (lf 3482023) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026805) (lf 1026930676673052700) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 9445624755439914237964) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1693423836756508728) (lf 8560226107782356140102) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 52228882915343) (lf 878294296917508126) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953559225) (lf 109964048203820) (lf 12953559225) (lf 12953559225)) (node (lf 15772475619) (lf 6936669407425293664276) (lf 15772475619) (lf 15772475619)) (lf 14093889002892771967038))) (node (node (node (lf 4764803079) (lf 3424537) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 107215269527616) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906513101) (lf 9372063005305799114848) (lf 15906513101) (lf 15906513101)) (node (lf 1117020816129425576) (lf 1343524) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14161207443) (lf 3293515) (lf 14161207443) (lf 14161207443)) (node (lf 516119) (lf 7084360455804573614104) (lf 516119) (lf 516119)) (node (lf 1098999269653364932) (lf 6936642381429482881036) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 70926084202601) (lf 129753378816036) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 32437673631771) (lf 3219847) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570810925) (lf 9150611967044938924060) (lf 68723570810925) (lf 68723570810925)) (node (lf 9298154428528259072156) (lf 8560289126291302236172) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114833147) (lf 120960238452816) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140077751713934) (lf 109962438205480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 178126521409602) (lf 7084387492795500675124) (lf 178126521409602) (lf 178126521409602)) (node (lf 107598678076773038304280612) (lf 6936714443421567451156) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70927023841393))) (node (node (node (lf 145138219294726) (lf 3408169) (lf 145138219294726) (lf 145138219294726)) (node (lf 7315234853) (lf 136352865214584) (lf 7315234853) (lf 7315234853)) (node (lf 7449862223) (lf 81372987424776) (lf 7449862223) (lf 7449862223)) (node (lf 1126030764565946594) (lf 120959433146436) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117110136283283) (lf 3539291) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705081) (lf 8412471988117571960860) (lf 8120705081) (lf 8120705081)) (node (lf 999917328870719638) (lf 103363488743436) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007251) (lf 120958896275516) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 109964250251288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1135012671898730652) (lf 1008893185466564638) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123710025162911) (lf 1163278) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 129757271130206) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10773132750418941878306) (lf 13423370284) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 127007083520135) (lf 1008908578629353530) (lf 127007083520135) (lf 127007083520135)) (node (lf 134705543946405) (lf 8560226080294565445652) (lf 134705543946405) (lf 134705543946405)) (lf 70926621089857)))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 878304193998700596) (lf 6912598055) (lf 6912598055)) (node (lf 8560226109437932765320) (lf 1117015866312949856) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071984270166999206) (lf 120956614574106) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 918820095354028164) (lf 3522871) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16040452239) (lf 1144037459983581280) (lf 16040452239) (lf 16040452239)) (node (lf 123709085573321) (lf 6936714436824497684488) (lf 123709085573321) (lf 123709085573321)) (node (lf 138554371768524) (lf 2097280) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 5838725143) (lf 3539303) (lf 5838725143) (lf 5838725143)) (node (lf 8254873627) (lf 9297969746852769595420) (lf 8254873627) (lf 8254873627)) (node (lf 1810525) (lf 7305793435686459179020) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 130855037943876) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386137229) (lf 963877533110681628) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 1026913081534218280) (lf 17114325167) (lf 17114325167)) (node (lf 141302345474257) (lf 108861181181966) (lf 141302345474257) (lf 141302345474257)) (lf 139104664395965))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378440712) (lf 107214866874426) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695939) (lf 1008922872280514644) (lf 1695939) (lf 1695939)) (node (lf 13282196222757368004648) (lf 122056126218266) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 114358739894408) (lf 3260741) (lf 114358739894408) (lf 114358739894408)) (node (lf 103915996881045) (lf 139651063988336) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995625029) (lf 130851011411976) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773485231) (lf 7231970443788607258660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261038683667218452) (lf 3473779) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 33539064504365) (lf 1144024266984898588) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766869) (lf 8707800028486463782924) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 122059079008326) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87421577519247) (lf 109964250300446) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231151800) (lf 125357748158508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 9445426601454356086804) (lf 1876069) (lf 1876069)) (lf 141304358887615))) (node (node (node (lf 10134560903) (lf 3162395) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 1135014321366990912) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611405) (lf 1117019159479058534) (lf 15906611405) (lf 15906611405)) (node (lf 1117020815994978472) (lf 129753378816036) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 15944596496403) (lf 3244369) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515671) (lf 7822284261949826400280) (lf 1515671) (lf 1515671)) (node (lf 9003002017000365523092) (lf 81373255860236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 8707854084876131860516) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 50031738707987) (lf 3359103) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557187765) (lf 1116978477548830748) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825498701911) (lf 9445777877827245113356) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816747) (lf 130855843250256) (lf 17114816747) (lf 17114816747))) (node (node (lf 811043) (lf 1026927928699289640) (lf 811043) (lf 811043)) (node (lf 125908377215173) (lf 9298023803242437673012) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681093) (lf 8117414150532183326740) (lf 130307497681093) (lf 130307497681093)) (lf 70927023808609))) (node (node (node (lf 110511187370119) (lf 3162411) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124849165) (lf 1008922877850550356) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966989007) (lf 8559955857719852957704) (lf 14966989007) (lf 14966989007)) (node (lf 68727060930661) (lf 130855037943876) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516071190661) (lf 3277149) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 9297915703657241051164) (lf 12953526453) (lf 12953526453)) (node (lf 8255152219) (lf 1146892) (lf 8255152219) (lf 8255152219)) (node (lf 137455329886418) (lf 140750105870396) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 15944730714125) (lf 107212585173016) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 900818892795314216) (lf 4362592303) (lf 4362592303)) (node (lf 122610245099679) (lf 129751902421006) (lf 122610245099679) (lf 122610245099679)) (node (lf 114852675792889672121417788) (lf 140753058660456) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517145063587) (lf 125353654517804) (lf 99517145063587) (lf 99517145063587)) (node (lf 7896134315035445444742) (lf 1008916280579457088) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003056068993060733092) (lf 127553281785876) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304359002337)))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1008913530995081268) (lf 11745419427) (lf 11745419427)) (node (lf 647235) (lf 125357748256868) (lf 647235) (lf 647235)) (node (lf 1908841) (lf 140747824168986) (lf 1908841) (lf 1908841))) (node (node (lf 1216014783430647814) (lf 3522875) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1433769) (lf 1117018065000661092) (lf 1433769) (lf 1433769)) (node (lf 1008921229322191048) (lf 7674728314962298044424) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 69826572574823) (lf 130856648556636) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14429659287) (lf 3244397) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393243) (lf 837755300114546716) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605909) (lf 8191237151226128269324) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443416757) (lf 9445723865418042146884) (lf 16443416757) (lf 16443416757))) (node (node (lf 846763051944411276) (lf 85771236016156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601592) (lf 1116985074618597416) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942032) (lf 127552879132686) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872513900345000124))) (node (node (node (lf 13221601413) (lf 3244303) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 109964250579008) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 1008923971792142422) (lf 1794243) (lf 1794243)) (node (lf 136904835915977) (lf 140747824168986) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570207763) (lf 3211591) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163456660) (lf 1144050657881211000) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12544308438262509879316) (lf 9445732839631948070920) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1144045712696983758) (lf 107763145932836) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 84122774184073) (lf 3375481) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860077) (lf 8265105201110486532124) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890928797) (lf 127552744914956) (lf 123709890928797) (lf 123709890928797)) (node (lf 136905574121656) (lf 140750776959046) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 122608365592731) (lf 107212987826206) (lf 122608365592731) (lf 122608365592731)) (node (lf 680003) (lf 138551887888428) (lf 680003) (lf 680003)) (node (lf 64328745951333) (lf 114359142055956) (lf 64328745951333) (lf 64328745951333)) (lf 140203773386943))) (node (node (node (lf 11208351879) (lf 3440927) (lf 11208351879) (lf 11208351879)) (node (lf 7181033517) (lf 117661167542358) (lf 7181033517) (lf 7181033517)) (node (lf 1695823) (lf 76974940848136) (lf 1695823) (lf 1695823)) (node (lf 7449960547) (lf 1540156) (lf 7449960547) (lf 7449960547))) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465954029718) (lf 711654505984540700) (lf 104465954029718) (lf 104465954029718)) (node (lf 1540278906820018198) (lf 9445399575458545303564) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 13577380161132323209296) (lf 7305793462074738245692) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10404369013426366930962) (lf 3506559) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021045) (lf 9372062967922403770396) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 81373390077966) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846119099) (lf 9445723872015111913552) (lf 16846119099) (lf 16846119099))) (node (node (lf 124255955353763) (lf 1135014319756378152) (lf 124255955353763) (lf 124255955353763)) (node (lf 7822338331541218279556) (lf 1144024268595511348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132933) (lf 8117450179329202356244) (lf 130307766132933) (lf 130307766132933)) (lf 70927023611969))) (node (node (node (lf 13490135177) (lf 3326251) (lf 13490135177) (lf 13490135177)) (node (lf 1433647) (lf 1008923977362178134) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 90169080578056) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314408036) (lf 1704016) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 6641530511650192507012) (lf 3277151) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526425) (lf 109961632120860) (lf 12953526425) (lf 12953526425)) (node (lf 8255135771) (lf 129751768203276) (lf 8255135771) (lf 8255135771)) (node (lf 8121131093) (lf 108864805060676) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069837) (lf 756690508633669660) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 954873083440300072) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 90169483231246) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224768189) (lf 8781713156148537688168) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 125906229469349) (lf 136348770959404) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614661) (lf 1008911877164236864) (lf 114912455614661) (lf 114912455614661)) (node (lf 61029942616135) (lf 8560280123490093989908) (lf 61029942616135) (lf 61029942616135)) (lf 141304358772929))))) (node (node (node (node (node (lf 548871) (lf 1157564759124410592) (lf 548871) (lf 548871)) (node (lf 1026913085091496068) (lf 139651063988268) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147913) (lf 1008922878186094676) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608643271) (lf 8781713109969049321492) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1171595) (lf 3473717) (lf 1171595) (lf 1171595)) (node (lf 61026049777679) (lf 1026943873429831776) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1114120) (lf 1712209) (lf 1712209)) (node (lf 139104127639781) (lf 130855843250256) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 7822230220957885309060) (lf 3391845) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9150449853405299277976) (lf 1134992876326191132) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14832853147) (lf 8117306059743079727116) (lf 14832853147) (lf 14832853147)) (node (lf 7852564565) (lf 8191291225207982391364) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569869) (lf 878300893853155356) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 1117002670025932840) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 103363622961166) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719069))) (node (node (node (lf 1597579) (lf 3211529) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1144021519816441908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 136352864600176) (lf 876635) (lf 876635)) (node (lf 62129454243881) (lf 103364428267546) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9597722761) (lf 3408193) (lf 9597722761) (lf 9597722761)) (node (lf 33538661720085) (lf 1135033563021803622) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 9445615746041636225032) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 140752387571806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642887) (lf 3375473) (lf 14429642887) (lf 14429642887)) (node (lf 137451571470490) (lf 8265006121918684200988) (lf 137451571470490) (lf 137451571470490)) (node (lf 68725718556701) (lf 108861046964236) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710125199416) (lf 114362497499206) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 990895282651824268) (lf 1135014318951071772) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575613) (lf 864793387331960876) (lf 12953575613) (lf 12953575613)) (node (lf 15504023779) (lf 8781650056275731136526) (lf 15504023779) (lf 15504023779)) (lf 70927023726687))) (node (node (node (lf 1105927) (lf 3277077) (lf 1105927) (lf 1105927)) (node (lf 15637749925) (lf 1026927930309902400) (lf 15637749925) (lf 15637749925)) (node (lf 8634058124478226382986) (lf 1135030259722092640) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 128108474212521) (lf 107763145932836) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 516153) (lf 8264843990133075312664) (lf 516153) (lf 516153)) (node (lf 121510330671253) (lf 8559928838321111941132) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 120957285662756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101165338640520) (lf 3506553) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221912093) (lf 9298167905236374257692) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265136760400524181660) (lf 8560280119092047478796) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615675) (lf 9445732873716808532038) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459926) (lf 107213658357800) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1859779) (lf 1135030259721961516) (lf 1859779) (lf 1859779)) (node (lf 64328745918501) (lf 129752305074196) (lf 64328745918501) (lf 64328745918501)) (lf 1148555359906676926))) (node (node (node (lf 1122313) (lf 3309861) (lf 1122313) (lf 1122313)) (node (lf 1342130966965354530) (lf 13422911600) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6375989319) (lf 7231763262812585050120) (lf 6375989319) (lf 6375989319)) (node (lf 16846266603) (lf 130854501072956) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321931657363) (lf 3473751) (lf 86321931657363) (lf 86321931657363)) (node (lf 8120639541) (lf 900812294920142876) (lf 8120639541) (lf 8120639541)) (node (lf 122060220809366) (lf 8117261023746805940236) (lf 122060220809366) (lf 122060220809366)) (node (lf 1666398940121808978) (lf 8560181066288524214332) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 120409073901723) (lf 107212584615960) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100905971869) (lf 109961766895646) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025195735) (lf 90169483231246) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492573) (lf 130856648556636) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 55528357437477) (lf 107214866432044) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 1008916280176803898) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 134706081079493) (lf 9445624759837960749076) (lf 134706081079493) (lf 134706081079493)) (lf 70926889525313)))) (node (node (node (node (lf 1161964990027153414) (lf 1157563659344150720) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1368103) (lf 107214061568046) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 1026943873765376096) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407143526599) (lf 107762474844186) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 17985536013) (lf 3408183) (lf 17985536013) (lf 17985536013)) (node (lf 16040452263) (lf 1117015862219309152) (lf 16040452263) (lf 16040452263)) (node (lf 184725470322766) (lf 129751499767816) (lf 184725470322766) (lf 184725470322766)) (node (lf 130307833233612) (lf 1900648) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5838675991) (lf 3408231) (lf 5838675991) (lf 5838675991)) (node (lf 8254890043) (lf 7084360458003596869660) (lf 8254890043) (lf 8254890043)) (node (lf 14698569883) (lf 103363488743436) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 122058944790596) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386186381) (lf 109961632899100) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 1008898683024703528) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212113) (lf 8117450176030667472910) (lf 123710025212113) (lf 123710025212113)) (lf 141304224522429))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1026927929907249210) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794253) (lf 1144052857240010876) (lf 1794253) (lf 1794253)) (node (lf 66527500738601) (lf 8560181047596826542106) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155209) (lf 3178821) (lf 1155209) (lf 1155209)) (node (lf 11363716797751741415444) (lf 138547794247792) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14698569875) (lf 120955406614536) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332299202606) (lf 130857722298476) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 31337759285257) (lf 3359091) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026797) (lf 109961632677916) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492372788973043740) (lf 114358605185036) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956283625) (lf 8781587036667273412678) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 52228882882575) (lf 86870747086878) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197728441) (lf 1135012667535654956) (lf 141300197728441) (lf 141300197728441)) (node (lf 15504007331) (lf 7231817312605183361044) (lf 15504007331) (lf 15504007331)) (lf 141304358985967))) (node (node (node (lf 1543626759) (lf 3473689) (lf 1543626759) (lf 1543626759)) (node (lf 12416524425) (lf 1116998270033264704) (lf 12416524425) (lf 12416524425)) (node (lf 14832738501) (lf 1035953266137808996) (lf 14832738501) (lf 14832738501)) (node (lf 1049465172316979368) (lf 120957285662756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161240211) (lf 3342667) (lf 14161240211) (lf 14161240211)) (node (lf 1396149973103722518) (lf 900818891721572376) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 990909030104334484) (lf 7231790286609372577804) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856913489) (lf 130852890460196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 32437673615379) (lf 3391869) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723570745373) (lf 9298185919634883772444) (lf 68723570745373) (lf 68723570745373)) (node (lf 9298167940976408625308) (lf 8707863078881247084556) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599019) (lf 122059750096976) (lf 16980599019) (lf 16980599019))) (node (node (lf 1335331) (lf 109964250382376) (lf 1335331) (lf 1335331)) (node (lf 178127595151426) (lf 837768494254080052) (lf 178127595151426) (lf 178127595151426)) (node (lf 130307766132963) (lf 90169885884436) (lf 130307766132963) (lf 130307766132963)) (lf 70927023841377))) (node (node (node (lf 145138219417609) (lf 3424553) (lf 145138219417609) (lf 145138219417609)) (node (lf 4094009357) (lf 138551888470140) (lf 4094009357) (lf 4094009357)) (node (lf 6375989263) (lf 6051198663690790535176) (lf 6375989263) (lf 6375989263)) (node (lf 1941613) (lf 122058944790596) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 3178845) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825541145) (lf 8486258964412544385052) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 107761535320076) (lf 1794139) (lf 1794139)) (node (lf 2056419) (lf 122058407919676) (lf 2056419) (lf 2056419))) (node (node (lf 8043618171440365453450) (lf 954870333587488792) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429913244) (lf 109962437427240) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140202833862863) (lf 120955809267726) (lf 140202833862863) (lf 140202833862863)) (node (lf 68726792364093) (lf 130856782774366) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10773348923201055662114) (lf 116557561364524) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127008023109831) (lf 9298167921729048674362) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074085041039229124) (lf 9445669795834234535956) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926620958785)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 11342766243) (lf 878307492533633076) (lf 11342766243) (lf 11342766243)) (node (lf 1044945627757707400) (lf 1135030264822464608) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1044962122311188646) (lf 127553684439066) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1171471) (lf 3391803) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1144037463741677664) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 8117306057544056471560) (lf 14027448521) (lf 14027448521)) (node (lf 1957999) (lf 122060555403356) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3309929) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751533025091610) (lf 7084387479601361141788) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 53332555817045) (lf 7674728317161321299980) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549813) (lf 140750642741316) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572181645) (lf 1008892087766876188) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 9150611973642008690728) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564942032) (lf 8560181040999756775438) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 139104127525053))) (node (node (node (lf 13221568645) (lf 3326221) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786378424328) (lf 1116999922454822970) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1794255) (lf 9150593983432754987092) (lf 1794255) (lf 1794255)) (node (lf 136904835916005) (lf 127553684439066) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 3293509) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 1135043454868357240) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 140746616209416) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452495) (lf 8117414159328276348964) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330428896601853558792) (lf 3506547) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064504349) (lf 8265096193911231774748) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733455517) (lf 9445669791436188024844) (lf 121510733455517) (lf 121510733455517)) (node (lf 140754200461544) (lf 127556637229126) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 122606218076311) (lf 963877533244899358) (lf 122606218076311) (lf 122606218076311)) (node (lf 1597507) (lf 126457259802668) (lf 1597507) (lf 1597507)) (node (lf 59930162520133) (lf 90169885884436) (lf 59930162520133) (lf 59930162520133)) (lf 141304358756543))) (node (node (node (lf 11208302727) (lf 3195163) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1144019867797536832) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14832738445) (lf 1144040757645934694) (lf 14832738445) (lf 14832738445)) (node (lf 1925227) (lf 130852890460196) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074131) (lf 3260753) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564839) (lf 1144024266716463128) (lf 1564839) (lf 1564839)) (node (lf 1098999269653250196) (lf 8117234002149041668108) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 70926084186193) (lf 9445723847825856102436) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10404224882845128286226) (lf 3383707) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187741) (lf 1134992876326748188) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690001951) (lf 81373390077966) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816731) (lf 140751448047696) (lf 17114816731) (lf 17114816731))) (node (node (lf 11208532131) (lf 1035935127954047016) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 954873084245606452) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307497681061) (lf 8560136008302017871892) (lf 130307497681061) (lf 130307497681061)) (lf 70927023808577))) (node (node (node (lf 10268778629) (lf 3195179) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723173) (lf 116561319690324) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040730831) (lf 9445399573259522048008) (lf 16040730831) (lf 16040730831)) (node (lf 62129722662957) (lf 140750642741316) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136316053) (lf 3293533) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622761) (lf 810733698323677212) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 120955675049996) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 8560280145480326545468) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 1116999920173121560) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592287) (lf 8264952085320225423400) (lf 4362592287) (lf 4362592287)) (node (lf 140202699612319) (lf 130851414065166) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792886373586534460) (lf 130857722298476) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125905424130211) (lf 125357412614188) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 109964048597056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074083391570215076) (lf 129752305074196) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304359002305)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1026927929504596020) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 1117018065336205412) (lf 745551) (lf 745551)) (node (lf 62129454243941) (lf 90170288537626) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1216014783430770703) (lf 3277117) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1581231) (lf 1135032463510175844) (lf 1581231) (lf 1581231)) (node (lf 5839167571) (lf 107761266884616) (lf 5839167571) (lf 5839167571)) (node (lf 62129856897071) (lf 140752253354076) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610971) (lf 9150422815860589019164) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398294557) (lf 8560172032700990390284) (lf 51133398294557) (lf 51133398294557)) (node (lf 9298276040562678857908) (lf 8560289157077627813956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 990878240020267148) (lf 107212853608476) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 837768490630152236) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668560) (lf 140747018862606) (lf 140752589668560) (lf 140752589668560)) (lf 9445872513899808129212))) (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (node (lf 11342766217) (lf 954870336271843392) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 9298185957018279116896) (lf 1925315) (lf 1925315)) (node (lf 136904835915945) (lf 8560289133987883630618) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3227975) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675520925860) (lf 1144052853146370172) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 121510330785989) (lf 9445777875628221857800) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144045712696983726) (lf 108862657576996) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715094446217) (lf 3408249) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570860061) (lf 9371909845535072895004) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 129751768203276) (lf 139103322218701) (lf 139103322218701)) (node (lf 140754200363192) (lf 8560280150977884684358) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 122606218043535) (lf 1134993976845107230) (lf 122606218043535) (lf 122606218043535)) (node (lf 811075) (lf 139651399532588) (lf 811075) (lf 811075)) (node (lf 59930430971973) (lf 1212436) (lf 59930430971973) (lf 59930430971973)) (lf 1153061709118554334))) (node (node (node (lf 13355835527) (lf 3490079) (lf 13355835527) (lf 13355835527)) (node (lf 7181131821) (lf 123158725681248) (lf 7181131821) (lf 7181131821)) (node (lf 5436465223) (lf 8559919828922833928200) (lf 5436465223) (lf 5436465223)) (node (lf 8255299691) (lf 120958896275516) (lf 8255299691) (lf 8255299691))) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 7895918118056491204636) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 84671790792716) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007733) (lf 107764756545596) (lf 1007733) (lf 1007733))) (node (node (lf 10404369013426501148690) (lf 9328681004) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021021) (lf 9372080982320913285148) (lf 139100906021021) (lf 139100906021021)) (node (lf 105785658228184424664186958) (lf 8191020979543525720078) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9372081034554964132026) (lf 8781650092559614853200) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 1144021519011135528) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8486511179185817124916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 8560172037099036901396) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590897))) (node (node (node (lf 13490266249) (lf 3440943) (lf 13490266249) (lf 13490266249)) (node (lf 3154436111) (lf 117660831318102) (lf 3154436111) (lf 3154436111)) (node (lf 13893165199) (lf 103363220307976) (lf 13893165199) (lf 13893165199)) (node (lf 13429734148749317144620) (lf 120960238452816) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711688377) (lf 954848888547016732) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 130851279847436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131061) (lf 8560181070686570725444) (lf 8121131061) (lf 8121131061))) (node (node (lf 51131384569883) (lf 878294296783290396) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 1008916278968844328) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 8117306060842591354894) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 9445795942803289505896) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905424130181) (lf 136352529055788) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147973) (lf 9150593972437638709312) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029808365639) (lf 8707854076080038838292) (lf 61029808365639) (lf 61029808365639)) (lf 141304224751841))))) (node (node (node (node (node (lf 286739) (lf 1157564759124410560) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 878307492130979886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035269) (lf 116561655234644) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 9445804903823055896596) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 3506485) (lf 1269899) (lf 1269899)) (node (lf 61027123585039) (lf 123154631360608) (lf 61027123585039) (lf 61027123585039)) (node (lf 62128917192783) (lf 120955406614536) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 140751448047696) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 900815593455075356) (lf 1531963) (lf 1531963)) (node (lf 14967070931) (lf 8560027917512914272268) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 8560226106682844512324) (lf 7852433461) (lf 7852433461))) (node (node (lf 86322065875085) (lf 878304192388087836) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 1144024267790204968) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329681) (lf 8117414147233648443406) (lf 70925010329681) (lf 70925010329681)) (lf 141304224719037))) (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 878307492936286266) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972610) (lf 139651399532656) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 66527500754985) (lf 8117414153830718210074) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171597) (lf 3440961) (lf 1171597) (lf 1171597)) (node (lf 11363464596172608667668) (lf 1144040762276560998) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14295916691) (lf 108860778528776) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834702) (lf 129757942218856) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 137451705688218) (lf 954873082634993692) (lf 137451705688218) (lf 137451705688218)) (node (lf 12839492374438441861204) (lf 8117459182130410602508) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1693423836756607032) (lf 8117504250012521594950) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 1302559) (lf 1144000076588236828) (lf 1302559) (lf 1302559)) (node (lf 141300197744829) (lf 109963645501484) (lf 141300197744829) (lf 141300197744829)) (node (lf 15772459235) (lf 9445732842930482954254) (lf 15772459235) (lf 15772459235)) (lf 14093889002893577404478))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 1035935129564659776) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432133) (lf 1144037459111051360) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 108862657576996) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (node (lf 466967) (lf 6641584554839210524696) (lf 466967) (lf 466967)) (node (lf 134705007206549) (lf 5682263784414951669772) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202605) (lf 122056797306916) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 101165338624136) (lf 3539321) (lf 101165338624136) (lf 101165338624136)) (node (lf 68723839311917) (lf 9371954881531346681884) (lf 68723839311917) (lf 68723839311917)) (node (lf 9298167940976811344028) (lf 8781641047976964751372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523833403) (lf 8781695123058330501190) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459918) (lf 878300894658461736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1613893) (lf 1008916279371497518) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 130851816718356) (lf 59930162274341) (lf 59930162274341)) (lf 2105473))) (node (node (node (lf 22541666164743) (lf 3326245) (lf 22541666164743) (lf 22541666164743)) (node (lf 4094009381) (lf 13423370352) (lf 4094009381) (lf 4094009381)) (node (lf 7449731143) (lf 78074452492296) (lf 7449731143) (lf 7449731143)) (node (lf 16040943843) (lf 114362363281476) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190675) (lf 3490135) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543145) (lf 7822176177757792567324) (lf 4362543145) (lf 4362543145)) (node (lf 118211594469526) (lf 9445426597056309575692) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056437) (lf 8781541995173441486908) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 878300893584719896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864795044787683484) (lf 1144024267119116318) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 140202833862875) (lf 103363622961166) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889492541) (lf 140752253354076) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528894308389) (lf 105562444922924) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 1035937877941076026) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134706081079461) (lf 114359142055956) (lf 134706081079461) (lf 134706081079461)) (lf 70926889394241)))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 1116999921649516590) (lf 3154452519) (lf 3154452519)) (node (lf 1044949476249747652) (lf 1035951073020133472) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131407143297191) (lf 114359544709146) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 147337511141389) (lf 3424567) (lf 147337511141389) (lf 147337511141389)) (node (lf 12819226767) (lf 1117015865977405536) (lf 12819226767) (lf 12819226767)) (node (lf 1513271053890756686) (lf 130851011411976) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 138554371817676) (lf 1933420) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 2080563219) (lf 3424615) (lf 2080563219) (lf 2080563219)) (node (lf 4228341787) (lf 900818891990007836) (lf 4228341787) (lf 4228341787)) (node (lf 16846119067) (lf 8117414146134136815628) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 127556503011396) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506572230797) (lf 109964250284060) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 9298167911833444024360) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490653) (lf 8191237152325639897102) (lf 141302345490653) (lf 141302345490653)) (lf 139104664527069))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 1035935129162006586) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925325) (lf 8412724220483030745172) (lf 1925325) (lf 1925325)) (node (lf 66528037642281) (lf 8707800036183045177370) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1712269) (lf 3195205) (lf 1712269) (lf 1712269)) (node (lf 103916265447589) (lf 138551552344176) (lf 103916265447589) (lf 103916265447589)) (node (lf 8043744303020015894674) (lf 122054918258696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773485287) (lf 140753327095916) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10330428896601853558792) (lf 3391859) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026781) (lf 1117002669220626460) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890978005) (lf 8117504218126684389388) (lf 123709890978005) (lf 123709890978005)) (node (lf 141303956283577) (lf 9445669823322025230406) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 52231030431759) (lf 837756401438113822) (lf 52231030431759) (lf 52231030431759)) (node (lf 17248559293) (lf 116561655005228) (lf 17248559293) (lf 17248559293)) (node (lf 15772442787) (lf 84672327663636) (lf 15772442787) (lf 15772442787)) (lf 141304358985951))) (node (node (node (lf 2617368583) (lf 3490073) (lf 2617368583) (lf 2617368583)) (node (lf 15637881001) (lf 1116999922857476160) (lf 15637881001) (lf 15637881001)) (node (lf 15906480325) (lf 9150621013826612281444) (lf 15906480325) (lf 15906480325)) (node (lf 9150634525732254580904) (lf 122056797306916) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 945840594210685075) (lf 3178833) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1564857) (lf 9150395792063801491480) (lf 1564857) (lf 1564857)) (node (lf 1098999269653364884) (lf 7305577262904345001996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084202577) (lf 140748495257636) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 50029859659795) (lf 3416479) (lf 50029859659795) (lf 50029859659795)) (node (lf 95509714816837451367415836) (lf 1035913683719208988) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 9445732841830971326476) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 127557308317776) (lf 16980599003) (lf 16980599003))) (node (node (lf 303139) (lf 954870334661230632) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 9297996781644673400884) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474425541) (lf 8707601874500905631764) (lf 128108474425541) (lf 128108474425541)) (lf 70927023841345))) (node (node (node (lf 10268778631) (lf 3457321) (lf 10268778631) (lf 10268778631)) (node (lf 7315365933) (lf 139651399639166) (lf 7315365933) (lf 7315365933)) (node (lf 7449731087) (lf 81372987424776) (lf 7449731087) (lf 7449731087)) (node (lf 62129722712165) (lf 127556503011396) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 99516339658901) (lf 3195229) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639529) (lf 756690506821730332) (lf 8120639529) (lf 8120639529)) (node (lf 6376104027) (lf 108861046964236) (lf 6376104027) (lf 6376104027)) (node (lf 2056403) (lf 129754989428796) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539877081226) (lf 1008913529116033048) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135012671898681500) (lf 1035920280117411880) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 140202833862815) (lf 122055320911886) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 140752387571806) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10773348927599102173218) (lf 116561319460908) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127008023044231) (lf 9298185936127558189114) (lf 127008023044231) (lf 127008023044231)) (node (lf 9003074085041039229092) (lf 120956211920916) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926084087873)))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 109964250480692) (lf 11342766215) (lf 11342766215)) (node (lf 1044949476249747592) (lf 1144037464077221984) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1071984270166769830) (lf 129752707727386) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1215997190170861574) (lf 3440955) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1071961176664227982) (lf 1035953271707844708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206735) (lf 7231970428395444469768) (lf 15101206735) (lf 15101206735)) (node (lf 62129856929895) (lf 127558113624156) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671562903) (lf 3178861) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 900822190524940316) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057755) (lf 107761535320076) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547861) (lf 8191345268403510935620) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730837) (lf 1008892084880957468) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 1035920280788975656) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 120955809267726) (lf 123709958095056) (lf 123709958095056)) (lf 9445872513900345131228))) (node (node (node (lf 10000375941) (lf 3162383) (lf 10000375941) (lf 10000375941)) (node (lf 11342766245) (lf 1135014320964337722) (lf 11342766245) (lf 11342766245)) (node (lf 1925327) (lf 9298167936022699835476) (lf 1925327) (lf 1925327)) (node (lf 128108608659657) (lf 129752707727386) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 3342661) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 1135043458626453624) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672045637) (lf 8560280116893024223240) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203773452463) (lf 8560136017098110894116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261038683667218440) (lf 3539315) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860085) (lf 8412670146501176623132) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890928845) (lf 120955675049996) (lf 123709890928845) (lf 123709890928845)) (node (lf 1153058410180968632) (lf 129755660517446) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 105014032031887) (lf 1008913529518686238) (lf 105014032031887) (lf 105014032031887)) (node (lf 565315) (lf 13422690348) (lf 565315) (lf 565315)) (node (lf 59930162520101) (lf 103364025614356) (lf 59930162520101) (lf 59930162520101)) (lf 140204578824415))) (node (node (node (lf 13355786375) (lf 3277083) (lf 13355786375) (lf 13355786375)) (node (lf 3154485283) (lf 1144021520621748288) (lf 3154485283) (lf 3154485283)) (node (lf 15906480269) (lf 5460866824533992112136) (lf 15906480269) (lf 15906480269)) (node (lf 7449976939) (lf 140748495257636) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 3293521) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564823) (lf 8486511163792654336024) (lf 1564823) (lf 1564823)) (node (lf 1761367) (lf 8559955859918876213260) (lf 1761367) (lf 1761367)) (node (lf 70926084153425) (lf 8781650068370359042084) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10404368998033204142098) (lf 3441023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472891) (lf 1144000075715706908) (lf 139101174472891) (lf 139101174472891)) (node (lf 69825498701855) (lf 6051198666989325418510) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816699) (lf 8191345275000580702288) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 107213658914856) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1008916279774150708) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 7674728321559367811092) (lf 125909316706469) (lf 125909316706469)) (lf 70927023743073))) (node (node (node (lf 92919001325701) (lf 3244331) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 1117009268907638868) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448463) (lf 7231817306008113594376) (lf 14027448463) (lf 14027448463)) (node (lf 68727060930605) (lf 1622086) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 3342685) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622745) (lf 837755296490553372) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 122055186694156) (lf 6376087579) (lf 6376087579)) (node (lf 8389599349) (lf 8781641074365243818044) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129237069845) (lf 1135014318682636312) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 900825489865179176) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 140747018862606) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224768237) (lf 140753327095916) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125906229436579) (lf 126453166161964) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 1144024269400817728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 130851816718356) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 141304358969569)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 107214464221236) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 1144039663100477540) (lf 876623) (lf 876623)) (node (lf 66527500755045) (lf 8117306067439661121562) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671480967) (lf 3309885) (lf 10671480967) (lf 10671480967)) (node (lf 1581225) (lf 1144039662764933220) (lf 1581225) (lf 1581225)) (node (lf 6107619411) (lf 8117450172732132589576) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574767) (lf 127558247841886) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 104466222637210) (lf 9297996768450533867548) (lf 104466222637210) (lf 104466222637210)) (node (lf 68725987057749) (lf 8707745985290935238668) (lf 68725987057749) (lf 68725987057749)) (node (lf 2039929) (lf 9445732872617296904260) (lf 2039929) (lf 2039929))) (node (node (lf 990895282651873428) (lf 1116978478823964700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1441222253865320508) (lf 864790088797028396) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 140752589652176) (lf 8560280120191559106574) (lf 140752589652176) (lf 140752589652176)) (lf 9335178535360133824700))) (node (node (node (lf 13221666949) (lf 3326223) (lf 13221666949) (lf 13221666949)) (node (lf 15637749927) (lf 963877535526600768) (lf 15637749927) (lf 15637749927)) (node (lf 1925339) (lf 1035951067114553440) (lf 1925339) (lf 1925339)) (node (lf 128108608430249) (lf 8707908122574102265882) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5570256915) (lf 3293511) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675520925844) (lf 1144052856904466556) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785941) (lf 78074720927756) (lf 121510330785941) (lf 121510330785941)) (node (lf 1076488969238724782) (lf 114360215797796) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 828746454143238280) (lf 3424633) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738221977645) (lf 8412724189696705167388) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 130851279847436) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056315) (lf 9445723866517553774662) (lf 2056315) (lf 2056315))) (node (node (lf 122608365592719) (lf 1135014319085289502) (lf 122608365592719) (lf 122608365592719)) (node (lf 1614019) (lf 963886874261880876) (lf 1614019) (lf 1614019)) (node (lf 59930430971941) (lf 120956211920916) (lf 59930430971941) (lf 59930430971941)) (lf 1153061709118554302))) (node (node (node (lf 13355901063) (lf 3178789) (lf 13355901063) (lf 13355901063)) (node (lf 1342104577880981538) (lf 125357748936804) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376005711) (lf 5682236760618164142088) (lf 6376005711) (lf 6376005711)) (node (lf 909419) (lf 122058407919676) (lf 909419) (lf 909419))) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 8264852999531353325596) (lf 4362543157) (lf 4362543157)) (node (lf 118211661586583) (lf 6936669403027247153164) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007715) (lf 8560172059089269456956) (lf 1007715) (lf 1007715))) (node (node (lf 87421711769747) (lf 878287699444989976) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115557138589) (lf 900822190659158046) (lf 106115557138589) (lf 106115557138589)) (node (lf 105784551419033653416149022) (lf 7231817309306648477710) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2072701) (lf 122060555403356) (lf 2072701) (lf 2072701))) (node (node (lf 24741763391523) (lf 107214061027372) (lf 24741763391523) (lf 24741763391523)) (node (lf 8412670170696942895236) (lf 1008905280094470196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134705812644037) (lf 9445615752638705991700) (lf 134705812644037) (lf 134705812644037)) (lf 70926889590881))) (node (node (node (lf 110512261243017) (lf 3375413) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449468967) (lf 1117010368419266646) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 107761266884616) (lf 16040845519) (lf 16040845519)) (node (lf 13429788193594314407980) (lf 122059750096976) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230220957885309074) (lf 3440993) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416524441) (lf 1008892084880769052) (lf 12416524441) (lf 12416524441)) (node (lf 14967087323) (lf 140746884644876) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 9445624786226239815748) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537050976269) (lf 85771235459100) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228243487) (lf 1026930677478359080) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 8191093037137563779086) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139105067180221)) (node (node (lf 125906229436549) (lf 138547794247724) (lf 125906229436549) (lf 125906229436549)) (node (lf 110514274869385) (lf 9298167925027583557696) (lf 110514274869385) (lf 110514274869385)) (node (lf 13208364209916567371814) (lf 9445723839029763080212) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 141304224751809))))))
set_option maxRecDepth 524288 in
private def p31512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a405086c08e5f11848588f1508b242b438ec44d1ec91166044848708c2118c20f841d0b021214289845921721d7c291842d085235ac38e857d0f623a4238ec05d085e10b421584310852069c0de81bf03723a447478e110f6242bc138891d0af23a34047867d09ba20ac2d985bf1292392c429804102b2055c18380b501721d740168dbd03ae075415986f305b61324397871ca17310b42148e910f6215f485c8d6a923b247447e8833011542e60dc8e8f1c2205ec13890b4a16742cc04650b78eda09e40c290b58cfe3e8404748f5a14223d2859cfa10cfd42c622f8e8aa15f181c1fe83f49e2b117c2278e6d1e2a113c2318581085e10b421490ad0f6215f436080a11b153c56229844f1e16162478a50ad88c23c4a855c7b11ce542a646c88f70916107429450a78042004c22b809284a7094c09e8080a14b00fc22684c507b5428e1088f7ea14323f448e509f88a2024a84ec04107bd426e21b843f0af5426608f84e4a0630e4481850978e821f2c34f87a6955303bc528c2f7057d29365288a4d156a1f94554483780d220dc4a48822919b23342135095915e2342849c08d2123122c847c83511422362846c38f063d4176046882f00d6209e49c882692a741744a9508b92962462844d0330555421e1818fbe95631f243ee8ab095732ae43e58aa8a10b021c042908385a60b3c0e05081914625564aa8952a0ff13dc0d58156a0fb02e40ab48af929622ba83dcfa7105541d683a808aa0f3191c7fc50778246128c2735075879641ce41a88a1116d41c645e8939107522a645488ab12a1220e4a08882a0df03741555069a0d2280a836c1fb06cd36b60bd8daca0d7021c1ad9008a0d3279c3ea89faa0af086430a49a7933e1f444d350478b9a1bca80fc301205124b606c892d05552a363218736950f2aa455c87d715192956172904694930e4c35f4a4194822a1c55487ed1491290680f8a550fd2290252ac7eb0fda2a1a26aca5509a9414e82b87e90fa62ac246fc6fb1f3a1ca482e88de9f6f08c41668fb710d129568298a5499cb060c6724a93840a0b02444c3911525207e40f8888a0cf1d2c3de48db929e236a4c4c9890fd6266a832d0550269409e29f9026a0c70d8417990618e2a0afa813c0870106409a82fc62f14c941764aa893a94a329443f087dd1491294655687eb14a14146177905090df24ac4374a93810e1d5c19349a393461f744cd4a5594aa1fb4549505b914e24fe4a0893ea0b31c443cd5057950e1f445495055903a2512829c7d30faa290281ec08720794146119904f8e524136437892b1285412e17982bea093020c721826d19d1411e39482a9038f220449e41c383860b5c0e34dd382ee33726d5cdab02f6374a822c7150f35410e38a874b0f35410640f88a8a07f16942f6503d870a0c7a472c8e5122324ac488503b8e1640d41688736a0731c3c17c8736925b40dc0994821904224b437250379102212281ac5a50c2940ce4528881929e2202818c7570f81222e410888b059940be453886d928221b2485c955121540b6099902b859a3edc423484b9096250445350298e121cda494c92b1251409e1b181a0909b0bb4119813710de24ac42650258e961bca811c719058140864518398a03f29343f78a8ca03b05ec6df484f82ee338240ec81d109d406e3ab86f2a033242c4aa8846a02f0794118501592162554434501384e2196433f501192aa237a807c74b0f7d40360ea8224908b2484422500b894613423d0c50502d11e763d086e70f3940263a8832496e30bac1728b70a00f046c802c4a309c9400e389879ea0030e841668fb7114517de10e85ad0c2517c637386ef099d051e2f886e90bed05060a382d302813ffe6008c470fd6312a7fec2cf05aa09527fdc7fb1f1f0e2c3e0491587620ea416d48199032245248dc91b116324e4458473d85fa1cf243ec03b1f1d0a2614482cd10fa250444743f587820fd27fcc3010e79135655c8a8d0fb62932266c4cd0dd613527fbc6e70dde132a7fac2ff1fe7046c0a24ff18432185a7f7c3010e753fb607a84d09fd70c0c39e4fe986061cea7f3c2211fcb16943094fe38e161cd27f0c1230aee0e547efc4e50dde1f027edcfdb1fbb25244394fdb876e20ac45683cb096202440b8854a9fb30edc2de83cc9faf0bcc1d94fd590623f4e49088f29fa30edc2e383cc9f9f08b40354879903221e27e6c66108893f2e1e68815902a22c27e4c3b7079a07c445a886591fa21927e3c5070de53f163c786f290eb252c43a4fa39f4621d27e1c50b08893e7e7cf808c9f83012c0354fbf8e121ce27dec4d90dca23847ddc94f125d205640a882f011922e64a488b89f730b3443f8fb792aa222a7dac873129220aa7d9c051013503b61ca874b01d93ec604d8faf883e09827d6c09b1f5720ac7d4c949106d3e9e4a488529f4b21547d1c94b10713e8648e88fd10653e7e0f68863905e24e44314f9d893a1362076c56f0fe61f02072c0e501da00b27cdc47f0d853e6610c82da9f2f0e441934f9587221d5c1914f938906028a7c8c1f503fa00b27c7c45107b93e361ba83a09f170bec0a24c538d6e2e6e110861897332e6c629862b17312e6e30e862117353e2630e8c249f0f08643094f858c3a16842e54f838236139211fc24f047e0b6a7c0c2df06560e6a7bfc5a10bfd2b3e16f82e9159d) (ReplayFast.packedGroup 6 0x45f60f283cca2f70f342fd88ad11720f9a8bcc5dd0d1945de389879aa2eb22e44115173889e176c346517190a645aa8b7c4a7019d45b63d88578a2d702e40bb8156a2d31d6c87b4121823a048401651679f5202628b2c75f0d01214e429913ea2c7073c13051618c0e0fc28afc8ad09ea22327e1c47f1f8545761ed915b8e2e17ba8acd00707e5455e32c81cf103623328aad131079921ee130887b1199454e21f86baa03b075c80e51518c5601aa8a7c28304c1453627788cca2970754016514989821bca8a3c1810121451601f83e0a287109429551418bae17ac379513f89720f2289dcfa709ea44ec0ab513d9f4e13d40ad913b8012223286ec4f521b944e62fd83e6a1cf03140b450b9889a00fc26283e090af11ec42b50b1808e0262857c47b07e540762e886030b613fb6023809a9f9711f402e80a29f5b01ec1f94f898eae0e441904f81835641fc00080989e87009c07d4f298c0e0fd2126c05d118d08f611e824d05b52ae60238fac9563026c001826094ab113489b494f822e05124a6c45d2225252e22e848c92930edc87349418dfa295249cc3b71f950a562418294926f19a485c42538062094a49ac47f219924ce5588ab8926305cc80e492f8e363fb21e5c3b707950f261db83c8879b0edc1e643e787720f9a495c61f1f110f961dc83e4920f0dc47c049019e5211747a148c788f642ba455c47f2161226e455889a90a322ac42848a19282231a420c9411081206e450881a90f7228443d48679142219a41fc8a1107d22464a58890801b252c006486192962182473c90111cd237648088dc920b24ac48348fd929e24ba060c94f018123e64a7894c91d7253c4824895929e225244fc8fd113d204e49c8812917b24e445e488d92922232407c949101d232e4a488f88dcb24dc37248c9926a1b92463c9310dc9231649986e489fb23ac27e44279192109a461c8c7084d22464628426911f232c213488d9186109a166c8910599210644782cc9023223416640c190820302006c8110019206e40d800c902f205c006481390260032407c80f00193ece2348fb2a26f00d41ee509f8106427a84bc381212d44d62559098951b0c04546509d877e427281dc63520751e8604387a096e30bbc5b8416b810e05aa0b3c08702cd05b6043816c82df021c0b743f987820fe21f8c3c107e13e4e0428f92814702140514acf85d62b3a0b4c08702d112be1e184ae8127020c04943db877e0f6a1fbc3c107ed0fce1e083f28b630f142d843d9877e0f621f0c3bf07c10f7e1df83de87bb0efc1ee512f877e44ba852c3bf214921f61df887c924312c42a248fb924223ea899c60f044944c64578824a25f010422684c30bd60f82896c47b08893d762818f5ca25716cc1025129885210d42a2512785164032491c8fd124544962e785df0de5448e2269121877e105c1ee46ab8f4a1aaa88fc48305261afa88ec03d0409446e1078fb69f9709dc2e38fcaa22f014c88b51198bf2193288bc05505b53ede035806905da3eda80ad0150461445648d867c905322844145113891a4446468910f905a022a886c76d0a553eee16686e51f762232105c24905b5080e10580150405442e0d982da9ebb14043794f299e5211942338f5c91270b344558892a1972024865880a90ab252c42a5109804e0402883c4110c9944161df844707b5440e6758e0b9cba05ec7055101904a20b64a5882ca1ff0f0c22250fd877e01041ee4f15810e3c5220dc41d083612e429683cb11e723cc49088b2a1f713fc2a250f98eaa1f0286dc76d0cfd21ce86d8872852b1ecc14a86c0a1ef0e3c19150f5a1ea06140be8cdca1eb33d40bc8e12a1e71bcc79683c50889243e4a0890ea1e3056c0038264a1df128c379492f925e1b92876c037030e031408150eb803a081242ec90110b943a61df840b2149439e2de8fcaa1cb14a447788d0923324644a588d0a1bf11341df90df0a85438e26184bd1e59438608b8f8aa1bf130c25e90d6908724e442150dd8172056a47fc93f11fd214e42990db929222b2471c94111c5436618182daa15b252c42a90aca1af3cb422250d5863e1d72796c6690cce1bca794cf431e5a11ac7944f4388c2117c7a150d380521112868c12901f9433e37486ed0f3d43363d886c0a1971c243cf50c98ea20c82863c3c50de543162c2852aa18704f416d50c1883a41f285fc3bf0812429244ec921113920d64508834a1731eb436048ef929623ba858c4ff0f62163c2be50ab810e03143d04f15818a142c0b44d8b883e42ca42bc6070d7d1cc6045882b105a25244a58853104a055c000806a88b339a422684591d111cbe39886f288b311642c48e9288b3116422e8e768e3b03f41af8100890f248442b44599b1642c439784591e2a121c2308463083e1604855871d21723dd43b68ef0a15711342318581085a10a43d8857d1cb642ac8608179217d43066b681b91c2542fe20e8429085a16043d8857d034e113485590bf1d3142ae243841f216e3a3a6c5c4631b1642c42308581085a10a486090ab0af943063978f152162116420e81a7037239c47068e5902f242fe13c808f1056252442990ad86160562397ccf308a239a222cd0b11e2a118c22c872f215942f601a80808f0f1dec3c386f2a177015c1ff83f4a15b365c2268d8a8e5f1604858842d08521cbc3d8857d085e)) (q (ReplayFast.packedGroup 6 0x44da960c6fb0faa4b0287bc16121ed4be697c8b851702187c5bf52f9a5f218b43138c18a5f3308c3108c1ca5ef1f8417592c1a5821c9a97ac463091a4bce951809aa5e3198434752ef8e961f02976c44b0935431627790c4919b06ac27b88cd01314056417882d11623f4480a83cca5d713fc974c47f0889448e0209122a5cf09dc04652e588c21b34246529b87724a6a971d2a31f654b462458229021a4b427cdc7b11f354b8602592dfa2161b3496d52dd8c62206445f52dba50e252a96cc7a5188d4b5e1ca87c4a5ab16243678488a5a719543af868ea5a3160c2c488e2a59f12bc8f348e38db2249c48788e30bfe1b8c26c509b886e426c2bc83950f7d4b36364894aa597073c0e9c1d303a223aa956d2ad040940560258825117601a403583e705da405290cc66124321112964c82721a1496602584ef24b14b1e4378884a497492c87348eb846223ac2e552c58a2a0f2a961c43f0d1923ae475886aa583416c1cd52bf806e065404951498992452295bc03b0bb64ada95ec50b030e439a95dc03b0bc609141f0820301ee024a95cc1a7064205ba95bc09307c2150434952b58a0a05b2959c4f524b945b623f916ca2cf459c41152b1905a4abe138808ca36317748d852ad839a00328f2c6930d1a1d348f2519b84d2073c8cd52ab887e1a22954c8d109154a9e3328663098612f43794fab9f564632952c66122e54a76231929d09154a8e41f88d8a543069c2be529f911a233a94ec8cf1f5242c248fc0b909ea455a433c26b0da619642df867d2506219c48f52998da64a6294dd10b0cae230a94cd20912964a5e41488d8818300340608810a52b1964369804b08ba252c46888cf11a6422c45c88270cfa49ee93d83e69b9709a46e5528588ba4a144a65293845a09a47cf52918f12150a947c5e90405448e2f49122a51b43240b7528b906620ac43288b907ce189430e81eca507073c0f651e988ba49fc8f49282a51314342575287917a234a941c04b104a22ec94152858096022c415882f1172209c941c3e70c4a3f02940c67d1f42023293fc94b24fb423c046527b8c423f0293cc3c10b52169401683f707ea11e489a527788f2401a93ac60b05b549ce4398fd0a4e311e41fa526f85ee050a936c50b039149ae45783caa4d3198436048cd907e233278ac1b91e29499e06182daa4cb105c43e43238ea20c8a144c3790511474623391d0a307460c1e652638b4a1bca930c5090a0e490a92fc21b03b5497632c888ca4b701442348098918722f446150d187964344034525989e613c41f28069021a4962868c4b121a149661e583cd07ca0f9c25b85a11f79495e32c8890a3e3102c8f852558cb20982929c16d241a05a2928c2e50e49493e1418fb2a49b1d5c1c887bea4970e3c0b652498946133a923c5f10cd54916287850d2487174c2f286f2a48308742d681daa47f0ffc852523d91620f2a91dc5b31f3d48e60d390e6a46f048c274523588d622328f5d1eb012148ce1c68320a46312fc8f3522f837a06fc16d522d831603140b6522b888a05b43ac8320a45313fc2a1510fa21e2092913c0c724171374257489b83ee00b2372c89b0dc9016e32f826080b3016402d82daa273113c905510b88ce44e246ec1b7221523260b681b7219113e627c84fb097623744645225a3ce111280ac211202a428a470c49d09b212ec46d88e0a44700741034fb58cb209c41328fb5011d48863d8859e91d3224c47451f9878247e290fc0330486020290ec06105b543068608098a4370e3c1905219878a46ca90bc0991f56022a90ac6570d3a19f2909c4530f1e131c2a552118cc23f0e0438fc2a41f05b4906c38f2191482e2f49188a41308b47e0520784e22522902c2f70289480e0238068a40347ac0454f2988f63ca240bc879102d0c4e18783131f7547fe303864ca3fb115c8fdc039012547e6330912ca27f41cc89f51f78116211441851f58f123efa8f9c70f238947c622785db226d07ce0f9802ca3df03ec38d80fca3db02348f5d073079947a6416808ca3cf19948f2c6630de5478e07d80fd0e360af28f0c68f088a1d7c276852ca3bf02e40b9907ea3bb080410285e7057d476e3c4868ea3b30f9c13d85f90d7d475e134914f8cbe073c8a74fc588a611142a486651f8947567ae86f30cca11128e9c65f1119474632f8890a39f16cc1e651cd877e113c22251cb8de213928bdc46722f54726113806aa37f113c8df51c78cc2215a8e2c2f90e71470e06384aea383009c10251bf8bd243f288ed11d057d04161f390711f6503fe082801301fd46f60018f9ea37708b48c0913100d546e622785d30bca0f4c7ae854b0d0a11128dbc50d0de546d62d082110bfe1c1448688eb0b9546ce229868921ff1e3c3be8f5d21fe1bca8d8c245235f00f4102802701f946b61c690c8a0fb05cc83e5101a20202328d5c181097241d28d4c8af104e45fe8bf808ca34f20bc4138068a34b1e0c37951a388a646863c48688956320cc41588791f522ac28cfc44f07fe17a489b519d89720f2a8cdc80f232d4666254857109c9465e4158090a32b01042f483e0a3270e443ab87c4a08f176482351918b9624144624faf9f5e3fb28c7c7f10f35463623782831fd9462e21484370d194626330868ca30f13840935185906a022a8bdc5c122f5460e45c88aca30317041e6517f9f82) (ReplayFast.packedGroup 6 0x41a467951f78f161a3a834d1f720d209a41369408a7fb21b41185069a7fa41a48fb80ef12fd41a68fb817920d2502e13494099cb60acc725506982f605e48fb8e8920d20acc72d51a7808e469c0465069a3ee03bc07a82f7088210c42a2854b0e2a41ac15e878d06c21ce44f1814b135a03b48348e92a80f02146b5540584d2424aa01c9190cfd50061c6831ea7ff35ac0d58e8aa3ef020c679808723ee38429fec0871c214fee3ca868ea3ef0a8c09491f71b794fe6002809aa3ef02e40b991f701c14fde1e083c327094fd63868fe8a7e700cc157824704014b8e971894aa7e306648fd53ef831e024a806c60b20191e4e3c986f2817b02f40848156a6cb3ea49b2537388da4dca9f6c2f705751ab602e88d70d5a248c21286a6a27b0c2c32f913ca7d710f4016529fa53e12229f4d1ef099603f2875c00f21d54f9e00e85f707e94f9623393b2a7c711c4201805707e94f862d28610a2eb118c023848d252e01aa42cc94b252e3f02211c04b1f8245d488544218842002421193dd061621649efc87904c94f76185817d02b54f6e1598200a7b3062478a53d78472075410053d5818604ec08053d382f6055a7eacfd5011d4e7632f939ca7a3179c2ea86f28d5b11f446b88cf1246232c2b0855d034e135c05183f904f617e435653cf8b06117c2474459891a116424852c3885a4b0a9e6c03507bd4f2e20c847108294f263b6865721694f1e230919d212a4b5293dc8d1119e234c45788b9104e49ec1e653c588c21b2424750d3810e143c18d90d287cb11a41f250fd888e43f28c8c4610919197632b865d23214f0e4ab87a89fb34d4c7ec53c18bba476622b9188890f01447d488b923b2026a15ac2050406075c15a86f2884f1964137830b084e223c243887902b6001c99453bf9fa222d443c90a10b8e073c13586591f924ca434082a3060e1d7c1b653bd89de44329ddc9190cf94ee62059136a76f111c1fd83d887cb22e47d4805107ca026426b9338a76b011c8dd53b380960f9a9d8c75f0cf524860b88920a75f0f2c4798526a75b048c27253ab8bba1a2a8c2c44707f60f6a47bc52b230a23da9d4c50b09ba033425753a78e26133a9d2c78b0d154a4627f858f25213e761448264858f0ff487e413982263e72098c139058e04c29d1c2e50e4d487602f921ca74311441ed42ff80f20bfc09f539f9f0220aa9cec7a50d4d4e6e36b8490a73301ec0a0539789fe11e42bc5395815a10429c9c04708c620ac4178fa9104e026c04c806b00d204241bf820f05da40b29c8c1791f014e3e01d83e0a71b0c2c71b512d804e00540805109807a4424104509180f60512591c32102d92b2e46a848a95832c8c56080db15952f46848808a959703645e84ac195962b02569c3c1225920de0238463106e42c2565cacb01be2b4a9c5c78f1d1d4e2602e847d07e5458623d9160a70f0bec1d953858236139a869d0d302d94e0e0079222a703071c156537f889a0f829bec1a71f25486e0b6921b02d14dee01e8101004e081a9bcc44d006a0f829bbc46907c92c8e5608b0d01ba2c8a9bac46309154dce0d590b0a6e305fc045536f84e602429b6c44d07b13b7677785c71db94dae37d8726a6b315bc1ca87c2a6a311540cc8092a4e3139c93884e4a2cf075421d8441006601540164ef9a28201041f04b9f868a0d2419c8bca973b2e7419a8af506562be219acb9d065e0cd45cf4b85a6a22e143118b809773011c8b3806a975b2edc5d9862917712ea6138826d1df12d7e0d5830b16bd2e9605c935b02b52e7657b8b9d06822e925d1d359175a2e8c1958ba8a6b34d645d28337173d4d6619883431739237e08988de9c5b45540344d9581ea4d6208ccd95035638b208ac119022a00b29b4c46301354d9e023883701354d96467848ca6c7171c2df8d1c9f033e9c7d4846d1f014d8641688d109194d7e08f802ca6bb18341fc535b890e20c404853598e360b02683cd070b8e3542817c373041e40ba9abc46301394d56231848ca6a74254246525196222c6419b8b4492a31bf4928481f903e25425a7c627169d4d46317862518454d3e40a83caa69b011c035534b80be0fd29a4c04725e94d1e01e80faa68b18ec39d507f9f4a41fa9a1c6372069499e01e926701f94d069a09343183618b461253438c5618bc60e534197062e143148b7ea67f20ac046533d88ea126a99dc65708c222322b1c1a709ae158a99cc1a70af54cde0bd84f502ad4cd60c093271faa14a2999c4ef08be22422a6c05107cd151e2a3842d0a9943de3a890f687cb01441f240e3a1ba038c19b852ca2d713d48b5533191e614b2337c66f07994cbe4798528a65b423c247532b808e446e7f6809900d601a41bf810922354ca632c8264a64f0604045532580960f92991d09507954c860bd808aa05f0b9c8175037855a40dc09a531f8f861ef41678fef8dce1ce2349c6471fdd1a2e345842f0d254c761108612a6370b6430a53198ad23fea98bc50b02d5086e016821b05b54c564a390411f1940be119902f07414c4e08481368e9b1d343a78444a6230c0c0a2438187021e9a987c00f003a0822986c40500ae3ca2985c3bf089a1112984c5bf25014c1e37e8728a60b0d7c1d953038e821e9a980c70105d20d0c83752ff9d4e3aac3b28e96a0ab1bec09990550e4d0e761bb839ca5fb0dd41ce52fb888e))) (q (q (ReplayFast.packedGroup 6 0xfcaa04c4790889501e2298544a803039c01653ff8a6211129e9c45f0b06122a9e1d1f30ca54a4e0e785c12525431e1e190c6959b037c56650d1830e031486853bd883a122a9ddd3bb12954e8e3868734a1af121c411452f877e12f429790d6a7271184364848ca71b101c2f190fc88cb0ee4277846511194d6e35f86bd072a19a42b787c090cf08b44335121807e448297bc44f080e176c1ee4acb8a52117c7e98acaa32b113c8ca5169806a0ffc1ed416582ca45a28a5d19d0265440e0b5816f018a0692835c46d013141a601b809293c71b4c4a546c388f211fc30846bd8d8610dc35e41c793c6071c4a8505388ae024a815c583267623b49de5027818a059a805c3c100c2452a7d8c5f3089e17ba1ebc3d70bda114c2694ecf8236050a359c6b30d721112712c6ff0e8a19cc3b84abd810e020c55ad0f522052ab62aa8138950f1c6c07a8a50949b084c34e8f7e94070d1c33c877093e71be431682ef0e49279e178936a935f0bbc317872a8f5742043d546938e1a1a4a371c04d13ce27cc4d786e293ff1bdc317872493f7083c11849ed8e060aaa46dc04d11b5279e22184310d19278e37e82a893870bcc4dec715057926e63ff82fd1f7d26c629f859e8dc7020c0118011041233a4011801113e6082437149af84d2020c4d6c26b19f5269e37e93a29347090c1024989810e50024bfc7450629258e1c987c292bb1d043d4438d871a1b02499c023002247cc7fc820691b7008c0088208913b25543d3415b9fba3e9c131825f084a001c0ad404d8106013467948958dae22261169174809b021c0269409281e502c010804d02e200448348087281203f42589411098a4d3c734486390c607c2424c2690dc709c476544fba726023205fc4f526b64f4a026c04d12fe02fc1ccc26d1cb502fe05f84fb07322272370c78b1d250e66749878b073113ee0268443086213ec4bf427d8a9606a62d984b10791013605f8087010601348358365034206a44f18e5b010e505a0d4c26d1de61e241388eee809b06a413e835f009a110c21884fb8d1e0e6213ec4410862021c041819b034203dc2a141a9888610c40d4868f04fa0d7c026839984e23a3a1acc7470f510136043804d1c2109f6221843103521a3c05f8087010602140d0827d05e650343708359135a13ec7084359810a0e6427d83588dc3021c04281c30712163c1d944fba7fe163c7494359937226f44d7867713f509f604380830342110c21881a90d1e021413e858f271a0d641cc93ff136226e44de83470cee3bba1ccc08704da38921acc087010a26b4187d3ff1c2109f605f80871de638ec136804c8353021c04181a8817f021c04187c723e609f405f8a4d131206a61b281a884fb1f1c8f982f304fa0d7c1b089a3133d09f63e383b3071624cc13e830f204e2ad455687d115790c3e4d3899a84fb414c54341a98a7e06820a6c047221e01aa09bc71b201501368348963009a279a085c2f50e3207ec16040bf8f8e47cc52040978b664802027c62b24010136a03804d012220ac7d48fa70006001c02781a9012d02f6387810a812f0134048882b280e3e047d3800703a20ba405e809713c6056c444906b09f6280c4ff87cf10824f0a04bd407012220ac05e82e91082229c1858398809f50540ab404d812220bc4158fa9106621e4a039069112a258c4ae897f017e22741af835913fe279c1b8874505d2013404b8047009e02f4174888b108e04da04bc35f06b22574a038443010e021440980b9029a26b404b80990386421413d846f1b7a0acc15b8ecd126a4bdc767404d8652501c04383151c3a225c1598daf009a204c05b884104fa3ec2026c04d009e210205fc97f20d2258ca0382a3010e020c0cd80f713da0c3c7088091105602f405f430f85da0ba44e1829f13cd02f67d38fa9017902fe048883310f20c3c043897f01060684289819b01a2257405f813289770e241d9430f85020c3c12f40bf9092236c048882b1f4e3ea441780bf0e020d3c72d40bf89761b8c37080bf2056013c4094faf90563ea441988791f5d505e1858e10a71b021c04281c2a5ef1f1c39c8a4ca0070be415f4edd81ee15042f8900282170be439d40bd821602f24fdc08713ef4e34777489585460244419886503e227dc4bf889d13fe0d7c4f3835906e20ca497b89fb05460244419886503d607c44fb897f113a27fc834896305da3b741af89e706b20dc44ae832903ba20ac7d38fa910f220bca0382f90e720b043e380d1112a22941cd48958e8a1bfc44a88f9062a1dc492a85b704fa40aa97bc6ff25ed3b761af89e706b20dc437f83290e1e4bdc4fd49f7812220cc43282a303e216cc0f581dd280e41a42218431010e00444b1897f05da38ac4fb941728321b9c38d8715064a0f8434889e306163b72a0cc5b303ba10c40438011057a0b0c16780f7063e0f844f1830b1dba3bc68c48ef0a82f501c048883310f2475a4fbc83310f220ac8a789f69c570be438782bc93ef021c71c89fb0df218b43948e351276242c85189f70886021c21c86071c56121e2348486a057505c023804d205604d2a0bc813017a02fc7dd489d86ca25fa1acc35913c50d3e0bc830b01220d3c44e8830931326244cf40bd821202f4a0ac41d0131504e38d80f720955046708817b1d11503e0bc8e10a81b0d4c81e54099c2205cc6de50698106) (ReplayFast.packedGroup 6 0x8faa97c6570d9219faa96c6570d9219f2a95c46f2a530a0c558cab10119549e8db816ea6474c8c2465525a1923e2440455238c9a17e42a6539d830a4e72a90c5832125547e49c8d7a8bc3178438a8202a4d712c49354f2988f6181c79486512696018439982db2a3b0a443d986bcaa37194c32885a50be90a16084837f050a3eda0adc30b02f2056c8cb4921905a22bc490551980ba0fcaa8bc50503221522a51c2b3294554562248593093552a60c594a8a45311242c69228aa2705cc04553538d9211849a953618d924d82a88c30b02b5543e7b885c11d9513e627a84f8a9b7030ca6d550d870a0d5c86454b7a96e01a2a85c8dd1f9554261e281d700592d263168b48a36b1c442fa51a991a2234c8d491b4aa0f22e4a0d550588ba405232ec6b70af1196e32d865caa070bcc16d5501915e3f42895d12b28a153fe0b98dc4a2e313d48b848f58d6e192a341c8f50d0552ce36494b2a9fb3fdc19354f9a33a23cca7c54fb89ae069c2af54f989ea12e40bb8528a9ef0ac407f54f589ce15faa79c8d127a518c62fd8630a29716242485019a14640648a5491b879a246c34054f189463e0c07d54ef8e2e132aa76c63707f149661db88b924b222327dec65708ce224225bc4b709663ef2a75c38b0f854dee034806b0252089c9bd54e98b06122499988d0a9cf09ec35e54e58eb20c92a71c3f307f2181c20c547d8c1e0fe28dac04b08ba234446788d328fa22bc45c882707960f349d991b500d5538625c8e88a9bf3a24a6ec76d1cb5536e06281c49fe744d408180fd05ee3fcaa6cd20b0de5535e1138858a9ab075c2d8537d808a4df2a69c5831911534630383f8a99f195c33f54cd8f6e1d72a65c109206d531e01c94c6a9931adc1fc54c783260acca62c103004e0822a5bc0d5101d243647e890d214549ce9399162827b04f4a5b54c38b8e16f4728502b89de40aaa59c5c729655306064802ca97f413439254bd85aa07127ddc7431f7552ee123823905b552e60c4816ca96f0ac49a354b58276030c09351638cb209ac8b154b38cae4452213c4f502fa109a93ac40504a649d41fa54a78066091ca5354b1804e0802a57d135005952b61598368a7df11549f7423ba676233a105c23b041552ae064816ea95314142a554a785620802a52c0c5030e03f2a51c0c503124d1aa31c50b28c552861598142a93f0734102511f8cc2447a916c505245936a60bf8dba926324c46d48e138302384a6d4c9311b51226e0ff889aa383004c8e0549d84820ac410150f582da03348f34e0b811243d4705549b830a39f2a4cc1a528c60682a4bc4f502f614aaa4ac42d087e1a3a6dbd495030a06046db54959cba05fc6df54939cca061474d532f89724cbc8ce54918946132aa1bc179061650dc048548f8f2a1a2a8a3d147233949f693e848ca91b32442c48c86a917323c3678c90a8e3114c3ca947127f5522675885871d45521e2c185891d49521674b81811b85520e6de817f1cb5016e0e7805aa3ab114c8ea548188a61a2421f8542a88710a4a21547f88ce4c92a3ec45d24f7012c93d50cd89020a4c33090cc9193031446490e6a8f709a4728523589de197c91a54798096442aa3bc24128c94ef69de852aa8eb047408b93469c1339340bd8e08a473062491c5473818a062401e82b3020546de28791b6a8e310fc2a4546fa12a1242955c42d255551b646893cea8d74cb4045546988320fd29b0c08d08c24d82a33c01700560802a32c2af0405518e062816ea8c31c6415e545f8dce1bb42f9545d864e0d9aa2dc8d327a5516609182daa8af0da40b0836ea8ab1e2c977511f8c0e447aa29c5c128591aae23586aa98ab17ec36587a518a95146a1c894aa89f1604248544d879a512e84a93d2a8931d7c34553e98566080a9e4c11f27d10d3e136834ea27b05f489e539d84f24f2281bc2e3206d233623688cca5830bac9604a038dfe280a05fc17b017d2e7e235939c866b2e7c19a4ba582e62e9282ac2f120a94c2613b9308a5ab118496a41c785ca071a9eec4f527b93b761b28edc92673f8c49949ff8fba27fa210c00b08414ade22b92b6a60b0bcc98252bb88a24aea8c3c05f230d46ae1db91aaa88f0e249c34a4d8c3a29329eac03127a94f5e01993d68a9b11a42a6435986fa0d629aec47b26b94d163869344a60f0b94983531182364c4286ec17721b9428e31090a2a22b44541e652bf88aa4afa9f8c45527e1504e1af941293870d844e154458ffa421a9d0c03b27414e3e228938e9b2b0bdc6ca501d8cce4072546c70b1519510e21b868ea883197c132415d9f4a0572a1fd43909194fee22993faa87b203c411806aa23b4474101543b87821112a1cd095079950de419865f27bd50d6136808ca85f114c12880330bba080c8c4820503aa075c345878928660074a175433880a18648f9864aa85f50bc0405431822e0722a17d0870ca550b61e6909525c9157e277855ea8571a6404d53e98236137c9f454298e3217b2a13c44b2311292652486ba934700cc4d154258b4a18e47c353db807a4f6a89fd13f264d3f663698fd8a13b178c84e4921879624840455423876e41d284fc03b213d42ae0c590aaa8430ffc89b52fb88124beaa0fc503248550760258068a83711749d954198a0a06442a5541789de4cd28a3d073228d50561818738a81b16cc8c4540b88e2)) (q (ReplayFast.packedGroup 6 0x496c446810d0ab2238279cd18d1e713d4eaba8d6b013a03448168ca91ea640b627d8c849f5f0bb40238fed0132083c8164f53a34e4d3c046882b105e209c45883cd0b664d341768227117225247a983c70822548c7924f538e0a02344158fa9231a3d4c330885704f64b2c7d75579879a16cc3454e5f9de6161c72f50f1883a107c8785437839e50daaa2c68b0f224792a9ac1851acd21464288132a893114c91690ab071e5122a38c1b505b55126a4783212192199434451b1a36203fc71593a523e54d9e344932b887e152a6d2c4611b4944662d99118a4ab023441788b1079a20b4468882b11723ea49a795350a3a4dd2907c65f2a5540b6084837f205946be60887e517e50276136809ca1f718643254ef182e2025a723c795291e4feca4a8663242617ca704c58d21f5027604e80b11c12391c73082452ad9391e704809d129231f46b38e630896391c0b89201029a022c2d981e5050a3bc2723c09d12923824731844b1ace3984ab681dd0bba4624732846f05064d9c9958129115e46ba704c09d016202747048e4702e2322c6b8814d2402089c2d981e527d23942723c09d1c12391c6b8844b1c12483c1138c8b269a209441188af1f520f342d99189231a3aa2907cc8b24aa51ea723c09d1c1225247b84e09a41e51242258e0902e2391a704d4490896483c7048e47a8e209147235471889655c4723ce47240147b61348c7a9c8f16cc8c4826918f6551472a4e09a89255e4225920f1c8e09147044e47a89255e4225920f2ae23826a388e0904d2021c63d91ed0b660f3445688af1f524cac8c6846908da39547238e4f0cc2142c56951ed876e46243468e550caa11bc8f6932a9c1309a470455798896523c3ca93fb0b9a1764a4a9443088655de21e854b097e4752a24d20f129251240b88c8d029a480411385b303ca4fa47295449a41e2524a2482452ae551264a48c8d24aa55ca907c9491ae6483c1229566a41f55c4ab348e5818a0f342d992c30d16483c87346e186b6040a04ed4492ab20274746451da41a239204ece5b04a2252404e8e832ae255a204ec2512aea55c404e9201011616cc416948f0d1623443c5937528e216241348e56813b0944aba957108c60edc0b8909528e205ecabb851d11a24dd429085890a320f2c456888d04b6027437094948a3b05c41db88af079a0f2c2d9851d2586224412d809d813a069c8738e10a8e309a47265095a91e51c42d98581079a42549ba557790723ea445788cf079614849ba557592923a3aab9c2691ca555c62ee93e8a8935564a248d70a8df51bc1e654499ace2524ab3825127d217746b953bda8924ef2761c2691d8555be3bb86f2aadb09a47214c9384d2324a75cc2691d7135e61348d78aad716042454ed984d23b62ab4c2691c91559e1348d649aff4f4c6bf556580d609ec11382a0a9cf197c8f6c8af2a9e2242556c6cf23212526138894903a202c40e880a91cf62ab41884f7f8bf2539a556c1d104e24c3434a861b011a47b49a7882b105a3ea445c88d11ad64dd473b88e58a9a4ddc92d8fb304263dfc4728aacaac70e2c360431184e20c428d7c3cd079616cc25891ae9b5336a477454e3851a538aab0c18921cd035e06b8090aabf3ecca8fc27b2ab5541629d84cca9c70a4416d5207879a0f2c2d984b1240d48367d9869d0a99481e01e82b3032e53120e8cc85240e074280ac22d250524e6855922d241a52a20e8ce8d03a202ac49c81d104e240529a3d18d1bed405612291ed0b664d1c326808d202a02344158fa90c0e35ac8c68e90a68f0234200901590563ea46b58e77231a405249cc9391d92074405581d104e202348f685b3105e209c41588b91f5224e4a8f804700d6089c9a3864d0bf2153475e918d0c0e3b329a3c4011d7a0a1480a5255a7d20acc9ed85b3004e0f349a388b7025220a490141d183a209c44a45127a01a48ba4a4c9491d19403602e82370c1e449a7dbc8b9105507460e88e7a9c7317e488341d183a2321270cc20305421cce1d791f283a30744138808d0c364d84a828e7684c705e413144b59eda06e471c41d1aab2017423e827123da16cc49c861b078e392c12281d1201a3f2c188860729c61af43258123072a15dc7f081c50e662372188d3611d21098e1859329000e05520e8c08d105e209c419887923da16d42e185b3269e4d8449c827b05160a4c147865924aa098c00181d1060e01ac03482ed046221a41888e65061a056c4108e19096a12cc6e3922d1d350c46a3b93e905b6371c08384b51f6e0c44410555d8ffa47caaadc3af0541556604480b2aaaf22e499255558a221112aa9c4ed02dd21ce439805aaaa3235c9c9554f8a3a0f2a48dc5c7123512262c384889fbf181c8b0934b0d7629247ef554d88da2232a67c765299d552e13d8ab0996b3dcc65a930d1e7555267d7808caa8f1c6452843f780ae0fda8afd15f23395516142808aaa87487427083f8a47b48f443b55418cae1b1c33d4deb9dd205fc6f5452789de149a11dc23b272554fe1ad816c802b009c00a8102a657209441c932aa3ff10048ff50b58ece05fc85a553d85624872a9dcd5b228e365aa67c6c7299d40562349014aa7316cc8f655378b8e3b22a9ac46324f954ce7d5808c850b11bc023882b105e3ea4413809901360a1403455319e9612e46f34f2988f6181c794934b2a3a) (ReplayFast.packedGroup 6 0x3c0490a80851906035406b80bb1c8d035e0258d3308ce0ee4761808d0cbe073c419882b10f2203c44691b102a60c1c9168e2e81ab3ba4741845319e209cca1b8e0f0a0a48b40c5830711923f6c8d840bb8f2a065c229948f27f65254a2185cd0bb255da05bcf01016e36ec6788e7d2ad2451a05bcf01242a0ee4641804b1d0602dc6dd8cf1291e09a42d983cd116e073c41a881b01ae3f2205bc04b08ce0ee47748dbb19e205fc139917b26de3a04419882b105e21e445c88b127660f341e585fd0b92197c8cd9437111a035470784ed054a099c8d8805b060e0c24186827f015202d405d80b702de23f40d981b7102208fc16e822b057604fc5634c838152320a9e5c30726cf06e4a315353818a52e290ac0ab24294cb618591b0a42b4854996529b8096119c94d5347845a108a996c0ab1e014b763b29540a59717ec362822d0b7e4b749f2527385de08c290ac0a91d7e32a42e38fd1116a22b4939826b214222e490a93e4a4db16cc85c525582f24dba8ffc2690119472e2fb81db23960fe28edc4370852476a8fac9e103ce27d28f6c11b09d146c60e79440a35316746234eb384da09a475951a7854a07c2431c17f054a218c048517f923254b210dc085051e086a87ad3531fa1425667b84ef19e9421e2c18cf69c4f05cc713507586de515c0ce44898dae122275bc3b7105a22bc448954f012136c6134826d1d6d36ae6d58179030a36c2816c8af2af1391e0cb8e469e7353846de4ef183ce3b22439c87323012e7e3ca95168f271b2c5cf47818f021e4a761c2711d853a1673e8e7f246a3a1257ccaf9063e2e7257ccaf502da2be4864834316093ae6996808c986b09c461a4e638d0a150a6e5c26d18f935e6a9a8d6c984b0acc0aa41df970a309461086271705056641c883b1f5222bc41388cf079a45442464155807a077a003c15502b2001c6adc42504c931be42191c098db49b40b64c3584da3ae2619c4b91ec5239636b8ef29087090411b82da8807398c0c28e9883bf0f341e585b309625312033c0671d19027602b84032815019e03380b1013a077c42148e1986a1f746194843829a36f20efcd6b00ce55d4a1781df1cf6023492a883310f239dc9868e4b23ae3a420efd42f03be55a21ccc26d2ad9087e3c48d5683bf3bc41cc41d388ba122a069c21b043e0b6a033c0d300ce05368d58e8880cf019caba9559013a0534637808d105e22c41e685b3104e112c9a68227241e37dc8ff88e0829b027463580d300ce55d4aac809d029a17741348db4829b55d4225809d0d164624134814d01c209142f09086829b112c34691890d164b0c3c88db5048a080c1b2835b21ea24c404588e51055034e0338949076e210c069808d269e20bc45883cd03a63212069c84300ce55d4aac844b013a034c0a685dd23d90536a47868b2312324c3c7908681a725241db8047029a31b42d985dd079a22dc414934d2406034c40d81df1c9531b6a4794829087019caac809d108631bc046882f11620f342d9882710563ea48d3934d1e72089c47291ff1bc123967d49346908755d4aac844b013a210c2ee88e504d231b2472c09d2aea556422588430b660f344568fa900ce239422588430bba0382472c44b0f2a4bc49a34843a91e1a2c8c4878f210e03861368dca80cf55d4aac809d01c254ec04e95752ab203846ad8c672aea02749a7808d105e22c41e685b3291e112c42188271066219441583b70d1646243c790871af6361415281cf02fe019a070c0e103d735548d58d6c81c3239481680e10b6641d490040e188961a2c8c4878f210e09b46bc4067a96e07ac000806701c1074e382808d105e209c0e9882a992709b4649414d876e0532843c2450406418c7a982bea0eb05fc6b3502d8f2a4eacab34f5385420b448164ef1a91e3bc484a4d59848a17749d5820323824b0ca9f4d5788a61a2ca4a8ef10a9132ce22e848b0cb7117446888cf11a620b4457882722fe46a41e683cb24b21c14259865a91cb23941368d5891cb1e549d582691aad10161368eee83a7469c023934d05da4b2ca5b414da40241d4045882f104e20ac3828047029a480ca5b81e503a5095e12b800c83a704b40e9425382f63e0204ec09d1d1903969e5943b0829027665980b1196655d46b5809d01ca54e412982510d1602344158fa9117210147928fb30a9a09ec2fc82a11372192a202d2551ced094e12880310782101402b864d0ca60204302860b011a20bc45882531ea6021c4724f538112382c0d08afa91cb094401880c5005a076c10180ef11c9094e9d290870d15039604e9539013a55d465980e5269e12c4a478453285e0944345918b0d1a4624221843d0cc6094c3268653173626e415042538f121e3c018807b23aa031c08089bd05a250ca072c453285e094401883c1080a015c32686530102094c302860b269e076c25891f529021a248d8844301c932ceaba8d6b013a3d4ca91953908961a348c486552a5632ca8d8d1b1288a4d9aa91d5751ea6112c6b5809d01a2548c470d1a7269e0234415882f104e22c44704f39a69a11a47d748e1879a16cc3828fa90d1a462447086551e7211a492c5523813a55d46b5844b011a20bc45883cd0b66209c9a6822708e210048ff849b0ca61934305868b0ffa26e47df82a1205b0b3c14b48e191723ea41db868d2312195479c846926ee)))) (q (q (q (ReplayFast.packedGroup 6 0x16e602e847d046e09042dc45fb898a42e4226819709fe489c985854b0b4e1e022f0c0c5063652e22dcd22f103515462ce92d88a334ac44684405824640142a542bb8b56184a0e8c7190de505562f185fc816f029c05b41118bd2448206ad093269e148490040b7815232140e880d107c602a405b811102aa035415d92e104da39842028ea7089e44842f4947a880b4b843649393276225344698e5102e2496206ac3c703a202a474084051dd2035446493471c9103561f192cb2536392406a917b1cf910167409479117621841e381d107c602a42028e83089e44842d985e91c9208b41399282880b3a0496586c5273a39247178e7c82ab044405b81d1015210140aa8cfa880b33e4a3c88bf103233c436683e3089e3a148908ce90b6608b43184155822233e4a3c88bd11a64b346784111816e07440688cf31cf60aec0888155242a00fcab9844f0bb60f841ccc4c1061b13248f2415581a209c415d411184e20e642028245275645cc8ca85e10982479a06ac4ef09ea39fc9ec8e0e817754bc85088d7129502de05b80bb25c23a3205dc0b703a2035405d811102aa0c3428c8e7104d2451c72245198a32451c1348e4a8a33186c025846707723a64ab98245221e197c65993e9115a16cc446851924010c3667d8ced19ea0c3467a909509ea4f6466e430d8cbe119c1dc91d1111a234445692d5079a3f6c67f415581a20aec67d914719d2034415d81cf19ea119c1dc865f02aa4f6466e84f510f5055667a909519ee2244a79411181aa07441f18695022233cc0548399007a09148838404822303540e880d1016e0aec67d80a907c602ec67a941f19d2073c6768ceb0096119c1dc830d079a16e42d98cdd02aa20948e48110861b22d44568879227a48d4a208cdd279633da0aac3b910ea4744a2084ed061a4252088c3e3117638e4a0d40bb81aa02dc0e880d10d2a02a404281110aa20aec0aa80bb2ae505560cb83e327ca0acc7a18e71226205522a8c0bb19f5044606a80b703a202a408842bb8096119c1dc82ba82230f8c34a81110aa20e649f284048aa333ac67d93e504ce33a2088c04b01a2119c1dc811105774174046927d105620bc41688b9104e2344a0d947f00d2122c34b810d05da2234099849f0aa2211c80884d88223034423383b907c61a546758cfb19da114c9f28ce9022216e466e4111a45a24e418384b1247a46c206ac0b703a20354088827119e50446364865726c233b4a59911519d216cc12293e881ab044406a421ba3064c92088c2710435035605b936119e502de0e883b907c61a540548cf11cce02dc01e80d51d02104c7f885fb28f22ed445d826d115e47447748c25240e062473e84f51c1d035605b8e6719e2252474181d101aa451c08840b7816e3922088ce7d12923a0c0e882bb1dd23924a4d803d0bba091410281cd04da044404840d59cce33c44a48e8303a20f8c34a80a9010a02ec9f280d51c9113f644984fca83f091401e8695220f177410281d7220d502e4578c24a7cb114c01e824522f24eee2ee8663040a441e0ea8619220d3fc67f893e10bee081299fc657267d4ec613b9360a6f703140d0533f8d924eea7e0c03d048a0acc7e0532d889e0efc0cb8795214a131485c91b9255310d42a55259904e3d0a7e0c103004e4f6a7a1c2b3007a012c7e08069044e04a47a193daa42b09142f193e8a2f7429485c85e3082d21ee8e8887b11762344a0d869d0919451e1229570a21f0acc1e683cb184a16cc2588171221e4dea2dcc2670cbe0c2c8d8887710f222c444783cb0b720f320e8c0a703a13f6e2d993a48b93199419345b98b9216e427c4309839e0c22761d063054138be1f18e671d0251e445d908b22463a0c32b86c51c5e16cc138867c9c5f105c2fe48c987c602a47338e851d0517f6020844d07b9074673d81d119e5086e1378cea83a3086c46485fd0152074497084671d4e370c76191ab09162ab474b8581043e3aaa464c21b1192119c34a8fdb015207446468c6b0bba46ac6438e2f291e372a7edcdbd015207447478ec3155a46ac9d58e890f123a4a761c8d111a620b4457882701160f2c06d941c843733cc2fe821b1d1e3ade138936084374b8446483e30152086c7378e85882e46fa10dc3e30d2a02a404282450bba4eac10185e121d6470496182a320c60a840508e85077e01048ca844f2a1247940a08b9b0946192c09382f904353a166dc8e851cea1b3c4a6817102e605a47064e858ebe1e249d281a51cb205a41a78e0c9c8f1e24a404b9f88a62e7a717d34f011a49f484984b1105e522c2c088b10f120f342d994809b7740b42c092a8919323247254d338b664ec2464c5fd119239ea48cd2d51232533a641c501283d2326464826919e523264648cf2958f1e2434548c988ce023493e8833105621e445c941b0d3a016a40dc29b014517f60548c84896f176c1ec40b7814e02da184c0b90616204c43b91b081af099c99640b79e0202dc06b8c83061233c2186c3070372526478a41118cbe012c23383b9105620bc45c9235111a203c45893b328fe13cc1e585fd022212da184ce7d07721a54ab4830902e205ec7078f151d0a4cfa184c4670cbe3adc45d93b30bfa51fc02583b90122466c415882f022248d444688b109e612dc1e542bb9dd239f4233949b26de20ac41788b1104e197c92c40d7816e) (ReplayFast.packedGroup 6 0x56060c09284a6ef252c9439376a66b13bc2c19334aaff197c466557d8ae21aeaa94c22d2a51398e22a92a71cc64e3a99cc42d2a5545fe7d4888d013213b499c510b80a2442c366917eaaf7135c21f916c820b01442348104aaef1cd47f187090d1155ce23188ad11623ea445c88d324b64ddc2aa848aaae3117423f94b9090e3bcc46786d712951eae37c872687431eac1d04215842a00b2ab7c539099955b637c86290e491d4e3a987bca7bf19649ef556988a613fc3c4923d0a9212c40b89422aacf0edc91a533589724cd2aacc44b0d1d3f3604284831f99555e81883950386072487c811d02d9555629f83630f39553eaa791e70f061764345554f8d1a1a3c2ec85cd2add55062e385bf1e3154fe1e083bf082954ee2d481daa46f15ac91b55398de21bb42884e0d86163832a9bc02b03b61bc437685af2aa9313637886e909952e5e08b856f03892e563128b9497270f04a9b4b91972231345c9861f172d3136316862718992e4631786230c522e42a9bc471088918f631e90568db71a6c36d43efa26a00b41f7812509d11b6e3d386db2a6b24a44ac4e419de60c2c720552d83262f3aa95c31f06420314287922aaa5306ac5dc5225877e49849125519a4c24b0a889d4232402444c416851d2a31548e92d92a303a5546646881d29f5f3ebc03455178cc211fc8e652c9915e4b22a89c44f22d1543e925922aa87b00fc92183dca3bf00fc84a517fa50e4d527d2d1df1f4a4dca834c18117a1405e0e7943ca00345fc9e24e259e5a469a70dc43f090d2b362c6847309352b0e56180db15992b0e56180dd161d147641588b91f52153428e4bcf88ae41a2454c7e506620e6c4548e248eeb083c80b47738ee61b743ba4b1f8616386a589c2e704224002585c6371fc90e8e3f89066873f0e8c162839e873b0b7c844839c86932c2c199834b06922c7a585cb1316160d345e74b1386760ce45894bcb86960cec5e554f388ee126a24bc4970b2934061968347067e2f3a61aceef186a09ac68054e185a20b640a2507d806a41f2a1ec3b9009650f28e4c44f2391533e01a83ff00ae020297ed5371dbd17be22b85ee85d30ba497e53498da64d228e8c3b923a151fe2ea947ea49703149254b9d8e0e2e72a5ac4572521489e283922693ff014ca5a453785de27fa297c5370a5d48ae043922aa433114c90c51b9877e46e2356c46b0d59230e32f88c328f1531641388b122a20f328d7d1af1829530e062924b162952e602887b108fe041636086bb04f617e408251538f6245b423f9152a95f1554aab527580ae49d22a6c82b105e22e4458854d293718741e6548587fe015c12585e3217a4566a1093cd08524562a41c11f1de521ee2e6887a91e70f34479852aa90300ec84a547f83ae518e306815ea88b123494b92029e530ff4794517d904e22c48be934ca877231c0079094a86f1aec52490f8a8671bc437484cea85f1314a0fc03f2309505e20390a4a81309c4a9453e587e240169a59004a79747cc07d53b18f46157208cc1191e814e76a61950ea5830ddc9604d079a0e16f42e08d08a6c314140c585448d631ac411082ba8bc3143c2f0507da8420ffc02b9279250541ee83e907b2a251b8637094188bdf063c01d80928b4f00d489b83db0e2e169c2f744378cca10dc02b916923924cf625183f2a677526498b52e18a16021c96dc3c128114b66953930aa5ab0edc27a92d4a59720e445d88d125954b56446882b26414b3600780611fca0f72965d20d26a94a6e0dc857ca4c7141c284843f08fe1ec4978868d0d761e0c93150e3a1c6469a948c78b25e14a2e2c8933ca50750848ad9168a4b3163427f8795032e1522924c18d23f548f62299290a44708742d68614a287023c419883121423f4c8a186808dc3065c06286e1245947be054806698971c349244c0385fa1c2c401873885f70bec7674b9d85c60374156490d8b422432591d4430d812c5626680c5027a021c7fb8033222e2c5407a813b05b652ec0ea8207005a1c5c8634b15899a03147fb91ef2946132c2528b22961b2d5c5a987d316810cd65ce8335162a2c2c1968b0c962b0cfc1998b14980330046018bfd0fb2312a601c7d70fde300a600c7eb0fd21f44600516f807a0acc1044f6f9a1e332c0bb8cde9eab3dbc7b385831ea93dbe2c285871e953d367b78f4d0b123d7a0afc6630b6103a608e815f01d245ba903d131230147269219420a0ef13fc8b690771155469e1df844d25d5460ea428cf88adb00cc91180808acf15b42b38444823f114c3c492f0819f12ac08f80cea0d7011c835517b8e1a1ce28b2d2db283544f61c583850eb9107e36982772612107c93e512180ba11f41fa415790aa055a02dcfa300b53fb62318feca22b09142ee8202a21f198422992eaa20f4a2c93f5095889e176c1fe83dca023160ca0b407780ee01c40164fdb866e4ca240bc81726513e86369927c9d07073c8d34e81890a02ca73fc26d241d394603280b29c730a941338ba0896f113c1fe84b69c5f114c8fc4e0f8526120c33086be99bb03f417b8102976b09142ee93ab06ca080a464c45323ca1e3c34548bf8f2a4eaa43dc5d923a91e0612285dd2756080c329878f20051b1613b92e71f4254b234bc05d08fa0f04042869680db08b40364697aa324f9ca574005800a4cea318c915101517f62d991650a85)) (q (ReplayFast.packedGroup 6 0x7ce037854703e60e2c1af92050ff602a48f9823d189e00bc71d93791bfe01d403d8aa926823dde7648f77204f019c73741f380de0bdc81381f2805f00bc9a85027856e050a0f9c06f06c20d7c71d8f4d240a03bc1a982f71eaa07cc16080f3074a07627bbcd51277e34727b7c4450afe11242ce41d9878a540c88b81d900593d9e10a83a52a053d362188f6683e71bb41e286f100660ad47a681f31ecf11042a54f559eba314211cc2391551151e037835f06c238ec2a34f4d885610c40f9c03300e207ca77bc2b303b6085a71dc2f701ea050a6ffc06f06c21a2a6d7ce971c6a05ec67c4cdb897236ba0bbcdff02f605dc66d4dff9a9205cc6ff4dd399a6374c69b4b3f889e0f8259bcb4d166e147c59f4e2793321b8c016498f931a263c0164e15966a1bec5a14dab8d3e0e02677c44f2289335633995350db12c7603c814496072c745ac833b16053316107927297df200c3294b2b96322fbc5a24a2d945a2caa60ccb43167e18b4574492b9256306261ec429255130e60a58e10985f30bc2908523187130be6178525187932060eb86f298db2e242928b8e986b10a4216857c98433bcc77685871dd1056e136815a983b3d547a64bef86762bfa5aec06108f651f25abcb5d0fba1f245ab4b558fbe2d525ddc7dd19a92ea667c91ef1cdd2c1e0548cc523de3642554c1d5040901be5ca806e950f2fbc5438dab0302389a543cbef1edd1ba6073814280df01340374339841e49cc17786fb209d0af605b8c8082fb33f405b8cee82cb11bc32b940881df10bc995406f8dd2059417b806f0e1e1c6415e93ed01de05f491692bf06720a7c3298aa91d910ce658b865304a2051209cc55b027105f60378719150e0af49f680f307be03bc073870f0e2a1ba40b2829f0ca61a2c7648aa902fa409c63680a706722c1c5d4840317764bf43b69540960f341c68e433997660ce461a4aa995ca2cac0f28afa930708fc32942bd80de0ae4937406f85ee051437482f7057e05944c1922d15520af40568a8701ce02a4636806f162e2c1a2e8c3f707e611ec2fb406f85ee2cf412180e70ca617447ae806f0162226c219842b218e4fdc2a2854b10021d2c2bf859c967b1ce44dc88030a8d2c5e67c8e1502f23982583c29d162e2c1c12c8afa93070bdc15f8aa9057a1ba40b28983288e4e1c8138c1d240a02b48f98c21167a2d3c672c5dd0ca52cf63ce816515524e1c17b82bf015a30848f9838b288e409c59e8b0d0162167a59ec79d015a2cf47794b5d96aa2d643e88b5c961b2c3466a87e30f962d1a66acb590fd22d120bece611c2a05f474b4b4f9c2a33e4730830b169d307617b8c1d05792d465968b17165e2ccc3e88e40964702a40a2498396460bdc15e891503aa0afc5548165240a01bc14e82171302261c12c8982969f09b457b4b2385ee0ea415f80e7155205940a280a9015a2c8a374c61b017a1ba255ecabd13191ba617b829f0dd20afc09f871900f64d02591cb9915691ba65a7829f0dd20a7459182b919aa03bc079861b150e4d045a881df0b4a17b41df83db15c210a42178c4f0d82184a5a7c6e905722c8c14f861b05ee2d3c66a9341214a40fa66ac2f721212c8e14f82f716462d3e84881de96471ba414f82f719ca03cc66a84531c76175407782b901ce0a7430d8a871eba152c3c4938705aa2c8c5a786129c77186c5c18205231217da672c2bf20c61c643454cd5853e0bdc077909126822d4466a81de96a32af45a84cd58dd2175407982b901ce0a7430d8a8716462d3c805861296a3267c82f897a969f183c330847b189e1b02591c5d5053a3fc481a866105aa4e1c49a8f8b23da459c25786f30eee1eb45914aed96a22d3c576862315dd2d3e3178b4e96a32bc45a9862516a1331e3479495259d31b61c48c22967b3ddc7b38d411c7605f459e407380e60512628c4af0eba1bca627c38b2a05308e5cc81c098430e248138ab4925724ac6118629184130761219204972b01ec7c54b918b662e545c84bef97de3074663817d19a930760ba8ce497df05fc6d54a2d95ca18b459746e9809a0bdc15e86e927da38aca30861b145a0a7c5f74c19983a30643118c1a97df2e0c30a83c126820fac9208216945b0bdc9f680ef01ce03cc4e18e2b28c20594516821515c22e0a19cc34d06722fba5cccc6d02cd2b8610e8ae0945b0a7c21e842b0d12024c5c88b95145a27d454e833b18692e56316862913ad2e464ec8aab0c562a6a0b2c2f7070a0594ac282bc97072e445cc8c51172a313a570c223042d05961c282f726722b840b2911721c12e065c1862118412dfe5c08b7f0c4a30625bfcb7f170318743158b8082cb0a7481e82f7070a0c8416d933915c20c7c0b186e7057e03cc805820d10861d643768f8921920594a008a87042e0894219842b0a961b04ac182f70866210c54386c10c22562c0a280652b0e562477b86f72b1a41444e7558d8a4a3a2277bca77157627f45558a0f0a4a1a7c1a68ef6ab17210c31a911cab1329e44ed8ab70df64142ac3c97d132226944d0870120a14ce6ac28aa8967b09e43b68b0495c3561c1c28ae121ce0c7a570c43508764ce256ecadd15c22cec2ad8b4695c3155c2aa8b3c95bb2b7c56e855315c1561e17b8385057e56163738320ab07186c3084afd95fe2c1428f8afca803075416d421781e6500210ac2170429) (ReplayFast.packedGroup 6 0x6c442e889887130e240e45145888e0f62880c8ef11224b4c29550db89de553286bc50b02d14246025806b0c4a506a11cc0b904712b2e2c184ef159541fe7e9904f91aa4f4a81fd5731c373bb41f2c47f115a386c1f2483d8cae118ca0446a9a8f2230441f918c8c93463441e89231076011c32f828308de1924a6286a880b70a0c9b48ef700b540f63d88eeca00703140c3803725913fee25485710a213f2692d92a313c53ee6173839a89ef1fe43df415d83564dcc27b815c9f6341fc9b94fa39c22055e9b981ab09ee02e40ab883887cb22b445883e511a616040e9485390a643727c5c4dd07f13e0e239850708893dde25493d096b73ddc5ad87db16853dde3ea87ed168d3dbe73a8f679d3a46ac6e44f55887e484c9184f4d8b1e55a277bc04722fa20ec9b44ed987f646fa76ad15526990186030860f07e93b0608a81429ccf102c0aa4e3b8cb209bc86d4e178da6222229ac53b0a6a150486f4dff8cc24fea6e9d101241114be261852e9b2b111c97d85a52505347e02590d700d5341e2c4939a9a0b113c8e484c122d12cfe227803f167e489c09f4d0388324e22663c77f0de532563308597126a167a636c3751f72256a1abc38510020d5c1d9453d8a7a4ffa628c3930e964bbc807879b221e1e6261ec7f125dd30be17e873697df0bf4401917a97870e2c87c4bc1977600f4715495b8e060d0c15443838e1a505209cc55b070604e44ae88e712b52eee38790029767058405081c2972b1c3c17c82c0971704949af4b59822a00ba5aacfeb1fd21c244044b4d920a221259ec10d02692cde251927086470d7419147538ea6419c3474b2d845a392a591c26723612c768fe84550bd2465495385410d212bf607e810105660682579c6950f8e1b2c3d29067184d2b9e29d84ca95cb14e42654ae1848a080a48dc26f039e171c32c8fd112363f2445a833727bd2ae6134920e945b0a0c4d6c2691561245e277858311ed23fe3118a6090ef011c13491011f9d204e0e782692a9108e613581cf22ae08e4409883910ee02640a89328918f11245664649a31a20e441d88af104e19241e6477580ba11f4a344733a3ae3e8c8c646e995720232328c67d122e3f748a7464f808e0a0c97a46498c424d322d4c659216d162e7d193688a8f231c00783fd22c210bc33483db07ba128c892440d808e118c33a848d25ea08f48ba88cf041e0bb47d48775013221a41d3c37f0212222a11cc875039e495c006822582a64ca209fc5e5244903ce2c48e66805f00bc7c540e787a61332037cb2f15ca18bc596402f80de0bdca50802e80f301e45a18bbb168101e603c8b590fc62d4a03cc7e916a901563ae90c6805f0bdc017902301ce03cc6ca8079074e1c640378361074a015403d86512a0604fc88b821d005a01c421883db0d1e103202ac06f05ee00bc81180791b2a03cc03d83a50e32540c02a829d047216942d4822485f709c417d440daa36051a17dd4ff1c2d03be07793fa847317cc7d883da827f4fdc09f41d99aca0a0c72a413f877e0f142158cc70be901fe0ec8cec80ef24c46e940758eaa3f1a017ce3b005d01ce0198238805f00bc17b80ad028900be17d8b9524de01bc0738075005e37fc1af835306c20bdc58e807300fe0ebc8f98077027e4d046a8413f963a0e949a0813f1aa636bc3b28b4c80e70bdc93780f300de0acc58e82fb172a0f7c03a8dff06be0d842068d031a3e4d8c03b8072881b37fc037926f056601d42068d0680ef2fbc9e1407380e6079403b440d85ee2c745ca83a70ca50bee0178dff1ec60bec03a802f05ff02b467a42fb85fe01bc93782b3172a00bc6ff8129075e2ecc17d826b17650bfe5ca926f01e60f7c03782b3005e37fc7858f630b8e3b1203ac2f700ea050a0ecce6b030236e203ac2f7163a2e5403780e700ea0e9c044802f06be0d4c17b83a503b24d0409f8daf15f504fe5918b9880eb0e9c5ca8dff00de0bdc03a926f05660a7c138835f145a0e940ec8ed880eb01d4138840c80eb37fc03782f70302151c17f813f1b8a01d41d2950304ee2aa46da45479bfe01bc1598848888723fc2c5440d805e37fc74c43a78e6601ba17dcc951da63b541388d05015e029c7608d7d0daa08f215bc479082508f6231944480ff30bc59b407395fa01fc0398bc480ff14942918bc080ef01fc03b85230a3e2b9a03fcb8b171e1484579407798da2ba2039c521178501c622193ea805f01bc1af835306c20bdc2a38e3b01de48147a6802f00e210ec280850309fe3e0c7fd926f01e6039c15b8b3d00ee0e9c0ec807f00e6192c01685ad1ea907663298f990c9101de17b85471c764814937806f06be0adc59e807109fe00bc03c859d081a194a038c06f06a60bdc0389353028501c603783610a8e38ec1af854b08563d349028c3d01de0bdc0ec858f028603cc07382b305f608f4038807f042a01dc6278f6f1dee49043789270847b01bc1b0835f0a8e38ec0ec82f7240a163c0a191f30a9610ac0178f4d074a540c570823c85f70e2405481c0847b01ec32741f3909226b467441d980de0d842a38e3b06be152c224802f1e9a481461e80ef05ee050c2ce87fb074e01bc15b80e701e60d4c1b082f703b249d48f68c50805f0bdc374806f06c20d7c71d8f4d03e64fdc17d82b301e63d9c05e9205005e4de46ff83a50152540c5708b831eed))) (q (q (ReplayFast.packedGroup 6 0x443428017088a1b0c1f68a030396345468d8d230a7b161c36b8c108437126c238847527c1072e0fe8393038e14c40ef82b704361df43ca80330072005c00880130baa177434286870e2216cc7ae84450a8a1b0c25883c9115a22e429e8ad31fca0b6416a832124a6072c6718d3919862d7c686453d8bf234b462d941b1a4914c610d85e90bba3c3c01c847780ce34ea1f6c0130baa17741f684af27a10fb61f6931b09d10ade15b821b006600e4059441b82e62b0c59342b78a7e005c00886850a7a0e4c3c4879500ea07f401c80130bba11c423a93e11fc6077c15b9009162e2d4215bc53f0a621e54929421b8726005c00886850d0e086ca7984770a79086e3c485dd1fc60e4c3be879500ea00f40fe8039056e120c240847d27c2077c10d85391406106c69d8df302fe398220dcb2f16522ccc3e98f72856f005c00885d50d0a1a1c3888f5d0889086e2ee85e9006610d422d803d0072004c2d993d1095e135c10d841b1de63c8c15b8e02843734a462e821b1a39106e22d841b1e3a3c1c76f8ddd0b0e05fc5e8441b879a22c4469845b240205c46f5956b22510e4e38886870d0a17742f48011006617547ae80e4856f05fc900425d88ee11f420941c78f12177434286872aed01d60e3874b03fe00f401981fd0072005c00885d50bd2177434286870e2216cc9e88075056e0e8c27686dd0a1a129412e90f917860e4c0fe82a084bb1d7c3c587890fea068c7ca83351dda396454383b72402343c66f8ccb08362174429915f22e212e412e8555177d0e8e2228ad308ea104a15bc74b007a00e400986b520ce4b5c3e291930f161e243fa952717b6068c543833515da3b7c1d18d1080eb01d47c182b708890e8e3c4878b0e9600f401c801325ae464ca938a872401071e1d1874b03fe07f42ea85dd0d0a1a1c38881c727a10e8e3a585d50d0a1a1c38883a30f761ec444143a38d0a1a1c0fe85d50bba1c442b386b503be0e8c807838b17ed1ad63f89029059e403a2b3c01700221b0c03a844487471ed43fa87890f161a1434380170022159c01e80390bd217742d983a32a4a07fc01e8039034a0cd21d1cedf1dea344489f8dd4838f1d2c01e8039002607740e383a320ce4b5c3e291930f8e1e2c3c487f52a4e2f6c0d18a8703be306a0e3c03d0072005c00881dd182e1f1c3c587890f661fd43f88c1f0d6a4324222850d03462a1c5978335161e01bc0e34c1f83ba077c15086b30a1a068c7ca8a8718372cbc19a81c7161d305e3a588831f1e2fde1c982a097d30044007847b07e612a48fc4883a5de005c00887bf00ea4ba236ec74f1eed185e8d8844f07b90aae3ec82df0736229c451888312aa0aac36e87a88b57185430b85ab0f7611fc3604b819702306a5edc2d50f66184a341c05704461852296d3a110fa12c42d986830a592ef61fe91608977420c25d4b878e961c243f88798940715048bb46df81ba4aa2098c7e3026118b60f286790dfe18b44f98943127a241447c85cb0dbe280a56ac2eb2ada416c97e42a799fe09c4757422f85c208bc96382a6830736dc56a8cc9030633d25b3c7510f3d0cbe1978341179904f6a53802702792d361388cea95ab36dc6754235a97e08d2029c08700a65302394c2f120ca1ca2537c50b09024a6a426d089073d212e0338cf28e531bec39447ab821a21321a2c10906ea222a191c70303c60aa496389fa842b0aa45a68f848263147c3b9410b8fca0e6a07ccc2b068a2f6c07c894720822fdc60b87ed05d6042c5de83231f1a2d9a085cc1717ee30ac1a28bdb17d203e65fb8c170fda0bac5388a6f26d6302c3d58ad50e4e1cac37b86f90c3630b460f90f7170e042c17a81fb01a203ac07c89bd042a0ca412a80650262212c1cf47ab97ee305c3f687ab170e43de4d78c268f572fdc17587ed26d6302c07a810b0f56307a1a2cc2b182e2fdc3f689a718562fdc60b834517d31fb44a39041073d0d163f682eb06520d041a1832b166630b45f490f716ce4c544d34323868e30b4196834517d22ccc0b0c161071e0c8a97ec37307354b4e31781e3038d4b3e1088232a59348741fc405980b2028a954c2e313d949e606f80db12cd26664be898503ce2662496c6fd125949d611082daa4e71aec11086c0a4e3113c2f4868ca4df30445be8625181d4986139808ca3af113ca1e5105889e0f6a879d2230c2a0f14016504f8cc21aea769c4bf098e43ca710cdcf1c4253e47694f558cb24c2257ac33715e93ae601a910491f7160c277845f0526120c47d8561034e028c02283e7250e4f4a47dc8fb209d320e22990c71eba3f32640d1d71f9903be3ca93fb1eaa03ba622c77f0f2246542f484c1190245ba302c4631d71140e6218c450fc22fea220c44d22d212f4261942100ae0ffc01a84410a0649e437945b199064aaa0b9c1731c210f6622685010a0644941ec84c3086a10fc7ae86050b6200741fa52258c1a5352909cf5d097a3cb49854e1382e6384a907c0ad19a5481616982cf039147b63ca80ee8dc300fc22684c50dc1475e2808441086a21ea8d8d2612a2d41de27f858f20ee150a8bec50d27a1459e422868e926f09ec49b51578eee1e0c86348458efe1e4486340e3817213d425c919d115a22cc7d388451fa6038a479c037030e414a44cc18d213d2176347868d0ebe16cc47945738ae64eb21bdc37b062a) (ReplayFast.packedGroup 6 0x1e2c01e803909d22a1c69b8d1719a634340718ce280eb17742f48033039601d4055841880eb097411087770f16071c0ff803d03fa00e42f481a500ea0a8491983351cb101d60e58039006602cc24c8495038e00f4110878b034a060c20d807503fa17542f485dd0d0a1ffc14e8aed24d2124c30983e90ace0b641c48add1e1909762d99201038e08843bb878b007a00e4009845b27a108860e3803d007217a42ee875f044209746a28cd71a3a354c25c86c31a96159c1c9425d8442071c01e80390bba460c0e585dd0bd2088401e81c7055600cc00b80110d0a1a1c3af85b324023c646ee8f23264e0a14418825d1fa611143a690c527a2141c78e42ab8442071c01e8033002e00442f485dd0d0a1a1c3af85b3196e328c6398cbd079a060425c88b30d863f4c65c91e108e60e4a142c5dd0bd207743af8d91011620c41428fd31e42431415b8f1c8443071c343801700220e4c0e584950b661a1415584450442480401e803909d201da155c3930396125400b80110d0a1a1c22284e907261a1c0088685002e111427685310442159c0e3803d006617a43af84970746327c1558ca0874717a401e81c70442125c343801700221a1422284ed072614c42b3875f07463c5c6ed8e291f4a02ac6c643a391ee161473642218726159c34285dd0bd2071c298839300ea00f401c801700221a1c1108ccd1a3634643658445074613a442746cb88ea11c49f08d2118aa344a1d1c0330bd200e462c803d199a1a141c9801700221a1c22284e919c202e40558fb1198108860e38393044201d401e80390e9e0e8c36e86cb1a8602ac03b819d03862b721d1c5310726072c0e38075006600e400b80110bd21774342868707462e4c9f086cb0f251d3e274874e8f27350c6a38c551a4d1d3e1c981cb00221a1400b8687092a1112365c03d0072334c29880390ebe12e467b86c389de16149d74531807214c46a04567802e004434286870acd14c60e3803d0bd23dba274c74f22f9122622f8488892f384c6d68dda8443071c110859889271b2c3084393839600cc2f485dd083108860e58033002e004400785e90bba1a1434386c30832124c22284150aca0fe20e5c03903fa00f40e381cb083608841c985dd0d0a1a1c3618882844307f420d81cb038e00f401c822107271e2c3fe839288b705c4543850d24a50e4e0d2818300dd088611081cb0b02071c01c85e90ebe0e4c22d84971a2a34bc69884b909de4eba22dc41b00ea00f401980390bd2177434285b319a2333462b83cd0a6222b466786cb117251e466c43938442072c2c081c7007a17a43af839308b6125e0fe841b00ea17542ee86850d0e14c436586111105116e7818dd709d23c121c9c2210836071c03a803303fa177434286870b660f3445a88ad124622e424b88830bf21e4c1c987b50d96116c65593b31e4d1e4e2fc82210836071c2ea85dd0c2214c47ab8f5b0f263d62441d57703bd1b2e23a87b4892f16cc89f83cd115a22e434285dd038e072c03a86cb0726125c3dad273206a1aea365c41b007a00cc44186cb18ea2bcc63846cb8442106c03a803d0d961ed2441c03d1b8d1b2e3658c270f4a37023dac41b007a37b4703853128f23792110c1cb038e1ed40fe81cb083620043fe81df054217542ee931d04420e4c81a47b5890a16522b3cf8308e61d349e845318022003c3428687172611c42b344e989de060447b41cb8396106e0e3803d007217a42ee83ed8b6634ec787918324010ade03a86850d860ada1d0d09112950e4e00886850d0e2fa4569874f27a10ade23f86ba8557161447b421b8ffe30ba0e5c1c703fe00f42f485dd0d0a1a1c38884cd03961cecabb89b905a61e2c3bb93d104360aac77482b72a623c0215bcbaf17aa0cfc5f842ab802e0044009849b1f0610d423884e9095d086e34285dd0d0e072cabb878b0f8e1c4439d82dd00ea26e45aa803d0bd2071c26681ff006600e400b875f0b66086c1e688b7116220d446982ab1bde1a1c3428017007200cc01e81ff00ea17a40e384cd039626e438885dd0e760b74abb87c70ebe2d543c5821b0b660f3445b88351162234c15582b7158605c40458d36856f071c2f4803d099a07f45bd8c070c4a0e4a155c2ab0972301c6028c0b17e21b342c1837707410aae2988baf17aa301c6028c0b17e2160c1bb833f0555086e7858dd9099a327468b81812b02245c77d8f0d25c2068c20d41cb807a17a40e384cd03fa177434381df0bf2086c15b81cb07da37643da8f0a8d87005c00885d50bba1a1434386c3088a1d34429c50727a11ed60198039002e004400785d50bd2177434286870ebe327468b81812b02245c77d8f0d0d8611142b3c6dd07e50fb60e3803d0072005c34286870b660f3445b88b1106a234c1f685311bdd14f628493d08a63334c99092e519b64f4c6fb8fc31be10fb625c8393806616cc1e688b111a622dc41a88ad1172071c01c86850d0e34dc65692e52836022c9b88f651e6205c47098eeb17d211ec86993d0856f13347808f4b1bce12e40e5cb7b180e18bc60441c78baa07f41c981c70a62077c2ee80110d0a005c3438711056e086c7ae84450d861df43c48795007a0fb4501806f0396159c6d4853d1de605fc6fc45679dda05fc6f841cb8efa1e543c481fd0726071c29881df0baa1c442f480390d0e177415b821b1eba)) (q (ReplayFast.packedGroup 6 0x1d8417e8e9305520d341c5843d08760f0c21983c10a3e1cf49c287390c761b9c7c787bf0af61afc08b94e28a3f1d8417e917b1d260aa41a6838b076600ac00b80290a3e1b1c81c835f0c8e190407e820517291b1e50d87e3143d147e151876105fa3a4c154834d07160ecc24b843b0856005c01485430202147c539896f151603743e487650d8e280c62c8dcf03d22a123e4cdfd0ce61b4454286411bf5147e1518017005204043f18a750a3e25ca3b0c0df1d261d8463880df0f9228543818a4b14762f5483c86410c3618ec4e48a45148e0b840f382110ce631b23e5c1ab1c211f268f98c708ec3290c3f18a4a8a3f147c06e8dee8e030efc1e1870d09a51b1e4f887e313f10d3655987e315290cf61a68981067a27921a6c34d0676261a1a2c2f3070a0d4c1d942a985523a4c3d183450f91015621e843b070a0152310c3bf078624ba1a2c7d10f962ada154ce930056005c31086c7068a1d848f9870114461c1c39e8c030c360aa453647019d261b1c1a287610e021f2c310802b002e1cf4601861b14ce0aa683c863b040e0aa23b0ca790f9629d2154c7a3086610f435d8e9305522a745578a2313b62a940f3869b1d990aa63e58741143e2a644eb8aa105c2079c2d0876127ee29f424e882110fe240c15487670b951d8650f84b1002e00a4080897301ba3732363c6c70f961f3454546c7955e1f5c548462181be3a4c52987cb1495037e1cb8e931586037c74986210fce29b43208bd48c43037c7498a9d0fce2abc1a28a790e0a29b45ea90790c3618ec4ed91f3154a0b9c1088a230b42079c11888eb0d8e21a21a2c3bf002e0f0c01483830e1a45ec62e82f917d1037e74987e7068a037c50c87e111163a4c3f283c507821f3c53a8a990bea314c3808a6714fa2a8483c849d0c4216844eb91f3143e079c4ad887f110a208448287610b95222e74987e5072e0f141e183c1151a1c2c81d94150f9e29d44eb8973154217d480d870105ce084453e8a33021a0dc4198888b10fe41bc50f8b0f20710d1650c8e93068a32743e78e930fca4d6465b8a66997b40ec35f4cb788662f5431d935a993b1f9c74943459d260d143f347e1877e0f0c3868c5d0fc2132a636c5a111d50d1650c8e930fca0f141e187cf141a26ec2fa837314fa044c6368a99151a1c2c4eb941520360b9c107897314660cc41a2902098db3a4c3f28a6720f2275c8f982e7041e287c0f38c6c98bb0efc1e1853b18b9037e749839701be2b0c0b88017005232741c191f3020532760b8801700524f2a5cbc395172d037e749839701be2b0a5eac3bf0782126420740df81be05c464e8bd51d261f9465b852514e932de0b88c9d1bdd037e06f91f314333a4c1cb8ac281bf05c4749839701be327456140df9d261f945ea80de92db49e450c80d912d9037e53a80df143d2f561df84cc8fb71f6c5ea4cab8fb6290a651c7091785327621d842b077e0f0c2a5870d09a11f9e3f38aaf0fde2a423f3c7e50fce2a2a63ac43b005205b45f8816898e71c4c1df83c309950d6e38a875106b61e62638cac31d252e4e1e283bf28511f6e3ed87ef0fb22a52501c02b002e2e4c10447ed8fda280c54547ed8fde1fb455547db95661f6c5454bd594ae1f5c52545f587860f045ea41e3878a0efc0f181e514462a7438c85f48d8f242c36390a298bb1c342654c59878a0efc38585f498af0f141df85ed0bea190ca3347e19d2610ec21583bf002e0f0c01489a50a961f844d0838323e61c345f4456785da159a3e4caab15661f2455747d38fa62aaa62ac9f10fd227f2616c3611fad30ae21e8433184f0e1cab14c1f946a1f7451b4c1b853a1b0260bc29d0d7d302e17e838b1fde1efa604c67313e9301e2158017012530165008bf793fa1f744fc4bf18ade40c25c8c6d113f219e654c8679155d1b765c886dc97d303ec2684bdba3ea078c0f28a1c961f2c3c5614ae58e262b925eac56909c51e4e5518629152d189e3c986271555188630e862113ad2f0e3a590c692b70b7c4ad4bbf84b228d25d7c3bf078201f42094b93951a0802313c62713ad2dee5068a0f0fba2842579caf315662aac3ea8a4a96ab275c0f38a1e81e703cc7354b51887a10ac3474b33887a10ec17e913d07652b0e5618aaf15561f845254b2f8fbe2a3c54887dd15152c9e4d2899d0fba26823efc7df155e1fa455b47df8fc61f7c5554b1794ba29b43f18a6695e72bcc3ec87eb15751f3e3e787d90fca2afa3e7cab30f9e2aba587c64114cd2bce52b87d1149d2b0e5618a530fba293a561c7eb0fca2ada501c7eb151d220e1df8e68909f117493d848c800f0c2c00347ff9f5222e490647b9816254fa3c9c6230c4a27623a7ca15066e289a36eca9913a618bc54d46cba39e0812361c6c3065a0cc450046c393d20cec52946858d0a27a41998a148d0b0cb419589e08b4f169c4f08a230676284a2d3c5a713ca0d2c51b45a786660cdc5004567841e14c61d38869046113a623491130115125e21e842b22cd1256177823489270f041df840e88b7294c511832b146d04fe227813e883704ec8c3412f821204ba1d1c10d05e241943934393885e169a15bc17f26dd0aae04385051c5d0a16071921a84bb150c07b85488443177469d41cba20223420e3c7b924d1038e06693d080eb088434285e9038e072c03a8011002e1a1c1c98495088a) (q (ReplayFast.packedGroup 6 0x3a4c3f58357853e28ea177c2ef14e21fdc0a58ca314d90bbe085830105de29b43fe8fbe85df10cc21e810b042a1e8c35d8a6714c61a6c215875f0c86297c34486731ee9042e5338581078227341778a6b06ae29b40a587c710061fdc51d8a7105ce1d041bb810b0c2225bc531869b0c4a084436d93031e8e074c4ab895911a221b449488af04623f4436c410b85de29ac1ab8a6d0296200c51d87f714e20ddc3a089cd14ce0b9c3e385370216228c4aa90970f4e282434d882114c514de1ab8a6d05de29ac0a5880314760d1c4f5435785de29ac53387fd1d26328c53887d914760bf414e8357141228ac12c89ea85df2734533802b002e1c7c31782ef0ca6297c29b8a6d0c5a3a4c3f587d1147629c41c58c2d133b285c1038ef08c5b299c3e387f313e629c4308893b133a298a29bca5f14ce18bc21e842b0ebe052c3ee86730d1214dc3fd8a3b0c5a27aa29bca6714e218444b78a630d363dea177c2ef14ce3a4c0a587d114da29c41a1c71117850bbe53389cd05de28ec40087fb14da29c429b893b12aa425c14e8a0885df1f1c4e682ef14ce18bc1e283c3068629b438887f314e20ddc37d894720820e6c8ab86f30ef20ca43888b6713d60cb45154863867e27aa37dc7250df6271452c4343872e1f1c38f8a670ebe14dc40389472082218c515875703a2285c1a192d313d5271e1df83c30e2e2b9a313c9a10682288230fc61b078a0f04388861f0c4d1d1e38a86f286fb1d1c1be83c5078236ac3d389c7140d275619f89e4913b1d2c384918e873f3ba41cf8eef11461b2444e49c994720cb4502437186ee0dc451c44d381ee134a3f6c7ed1486293c3f48a4a8fb71f6c65549c78d2a1a6c5cd8a468faf005c014899101fa2a1a3e9c7d30fae1f4454747d38fa62a2a4e2c3bf07862b92269c3bf078615042694627878a0f0c31386dd0c221c4481249bb8fa21fa454a4611878a0f044b78610934f00ac00b820717b63b22275c54f0aae154c4df84eb1501145e28b888c933b242c34d90a28e9f0efc1e1871b09951a9637e86a48c4f189c4ea8aa10c5e2a8a22dc74f08b525be21e8017004a007c2198029078249cc87986ba8c3f415c30f492f8056005c00f80291c4e19cc4ce41d1878a0f0c0e8490392d228545278a3f120628f2434c9e9068627823a7c8690e9d1e4e5558a7d12e6287c4818a748cf319e4555861f8cf22a8430f8a988cf31e4c30e86231535190e3218678920b10ec1e184330782138c27381230af9240e06e83a28d4b0b949c089a689d70f0c1e0812309d50e06352838081bf037c0a58a528553052c1548abe8cf310f421583c5077e1c2c33c484d81ba213233cc68f0bd919d633a8a01181227e233ac6790cee19d454e488b8dce1efa1c4c117071122162aa8a8290ff0bbc43f486986860cc450942c985ce21a44538863059228d443fc233209a14da431c2e710c50b2617382c90422042c1988a2e90d324fc436853704660844551486386e20cc408548218c36052c3e383c507822e6c31a869514be33543d347e786e20cc41cd41e383ba078a3c0c8bf0f011f8621f909a8fbf09e485a4055871601523edc5810fb51f3e3858c568837030c20d47cd8c5e33123e4c2e320dd174602b85d08ec30d1c5e542c78bc60b1a39cc47525d91b7e2248e088d8f00dca52463d9002555210dc709043510262048eb88ae712a42b9406188f601820a5c75f029517ee1948af88a3f11a4a5c430984ce0c2227bc4790bf5125e23d8fde886f10bc21b43d7885a498a1a6c27310c50cee169954284c709c4131433787723ef2191c71707ad0b860a580df14a60a74749814b15221f7c557843d0056005c21983c10d7e40ec54e821513b618ac500820503ca3b2431d8a6c842b0f141e0863c82973a4c10a814b165d0a2603d8410829708543b082a91d260b841c585f5066e1f7453e8323143e0d149828a33164e31d4603814b12e60bc40868c3913764d642b786952aae0254149829f16f6275c1078288829710ec2158621172e152c4dd94110296338a191c323077e0f0419d849908210cee74983370fba0cec4b9807b06450cee19b82e506463a4c154821505c21f743b0838b06760ecc194834d110224f4983861b087a10ec21583bf004a0f0407280b1081d0d361df89ed0dbe034406c8a752a0a2c9a19dc3371d2608543ee876105e60eac50f8e5b0696301219bce93042a0cec5bd8aab05520b843b0843d08560cda19dc29d0ec10c8e10a832315563a4c15482e10ec210f4215829d16f60cde5fb868f0cee0cdc5df838b0eae0c9c1aa8c74866f3e24777833b14690c8e74987dd14cd0b8655d87dd156508563b082fd05520f141e082e116660ecc16a838b070a30ac86391f3144a28e430c86f50e160cdc538907904290b861a6876105fa0aa421e843306520c8c5ea90790c7619048f987390dea1b9c10a838b182e13da0f4cbdb13a6271c0f489c4842b2acc4ee8aa7153e289433982e103ce0852191c2a914e20ca41a685810ec2220c749838b092e0a7c28f8c07031a06640c99305053a280c62c8323172238842e08a5e8a3f1d8414f8497065210f421983c1053a1cf430d8c0b197a220c8f980170056081428f432393d628244e68323142d147e28f8a6713d655d44e6867303ca342228fca0b13a627d450e832385c20c8a1a6ce93162e) (ReplayFast.packedGroup 6 0x20043e380a50e2a14fc1b2810b01da0efc1e0915716ce1e7c39f840f0822165c30d807d0152153c0328371087602b415081a1293205240dd810512ae225c3d48a3913920c52082c93f10da04141738233041a0a5c34a872b0c3d04164ec82eb0e55029608583bf07821044097853f02160a24076843d078a0efc00b843300520f0403e840f18e6167c2cb81010ffa1c040d2946702c202942ad915705b21d1c32581e90c323af40828d7a82c304bc0b0853f0b3e2004014810b0512005c63981010e02069c2cb85810782067c0dc86851b0a3ba4a918ee0825f042c14483bf002e00a41e08627046a03ec19787512ade26444c2898b12be1c1c1a082df0f920374443881d0d3a01940978b3d12f248dc4c9432f846a1dc42158017005203ec1978e930ef61de40498a86865f042c014801701f608d43a8862701da0e743e383bf2ade25b421e842b078a0094219832f15e61b543678bd50c761aec31e8e04873b1a141b38ee8865f25b401580171566287c525832f14ea1c1c1ce87c715e641e45ea86410c86081c6da42358c4e03b436d86fb0db6189c076810b087a0f141e1843307821f1c3b9927312de1aec86391570f0e186c31f93430dea1c4c34e807b04691dce3b9810b077e0f043cc82d905aa431c3c2841101da00a40548c230ab6165a3ccc3c50782186436d87990e22431a3ccc7a102151dce3b887730f323a4a3d0c3bf0782103c208807d0c951e661e283c30f0e0c923b9c6db0c4e03b45794771887600a41e283c30ee21e1c9294771887600a40b687510db6189c07686fb95e63a4a36dc709218d189e3138801085610f41e28025086618f687f859e8c4f10ac00b8093053e519c3a381e92aea33a2076c42b0056005c00f84330e960dcc249861b0db61bec07686270c7a024c1a18209053e0a740f480a300ce33a2313c6fb01da1fcc36d874b06e600a431383290d0a1e747ca853f0f41189e37d87f30e960dcc3b8877318ea189a3b9c6fb0fe626c23b8c6fb0fe63a4c36d874b0926186c1b987991dde3ba43888b870daa2a645558a1f0b8e250237dc7710e960dcc37d829f1f12396c342c685144e275450947718216124c37d8647078a0f0c14f87ed0f0e3a4a37dcca30df61c04749874b06e61b6ca33842b002e1fb43b98363012607ca380c3c507861e1a37dc74b06e61b6ca33874709260f141e08b870c96314c5e186fb0e024e2c3ce46fb8db62e1c24987711d261dcc13786fb1dd11dce62a89f88ee30f041e286db170e124c3a5837328ce1d1c3258c530e011d1e1e283bf23691bee3a583730c360f141e083430c96314c37d8ef30e031fd415046fb8daa1bea313cf9706cd08d603280170052040c72d862716e208d44b69575241d08d64cc823512f90d061a0832b130d189e3138a4e8df72aac50f864312810cbe1978a4a8db710f421583430d191a761e083bf08210a261df83c10511190e5aa8a988927124c085462d8e06256c40f877083cb18b452981e5142918b63168a23067e2802316c34710d1188621e842b086601dc8698182828f051c5c994668c3f2aec52789fd146a0dc419687a721023ee22adc43b078610cc1e094f4842b085455b45578cbe4b522a9c7d3157626ec55945378a6e2a5444289c08a6f14dc4db8553136914de2ab855b14f50e7e14c86c086ef10cc21e8c1a86e70f141e18746869710f4215868d0f390cc6819930085df0efc1e194ee842b2aac33b89fc83cb0a8c1a5886882631fec0a583c507861d5c80d903117e24c6438b854f137e2a0446f8a788217042c52e82ef1476299c3f78e9302622024405870914e20ddc219842b09360f141e191570f0e1bcc39f875114561f641cf413185de042c52e8a3b14ce1fbc749843d08560f1401580170786007c014853714da20340f2866d0d12190c38589cd20361bcc1738a2b0e7e0cc43f388a511f21dc409887730e0629642898523142e1c0407b898e83cb0bbc0858a5d1476299c3f78e930a6e203453683c5077e0f0c0f286430e1617b462c89cd2036186c31a81dd05ce28ac53187e704224ff445341e58a6e0bbc0858a5d1476299c3f78e93101a29b41e2802b002e0f0c1e08a5f0ce61bfc10a89cd05ce18ac0f28a6318a628241b988a91456406c387872d1339079652f8a67139a18ac2d0821111d607944f542158a6e29b4533867305de042c52e8a3b0fde3a4c406821514c6187414d8a09149a1a7448589250db114de1778a3b0216297453387ef1d261fc453583c507862f0c3c387150c3e285c29b8951128e410448342ef85de0a7450489eb2a1a096451542ef94da0bbc14e8a0902960ebc4f582590a6f3e24515435784ce396a177c10b087610cc482857914b60bbc5318a7114ba154c21e843314ce1aec34d8f6c85df29c452e890514b6154c21d84330af229b421e842b05de299c308863514be1a243398f6a85df29b4402814a8217299c08582ef14d614dc53887d11d260d5c17582f105ca28ec4b58a17100218840178a6d14b2046c08b8a5b027226ca1abc35714d6299c53887d11d2618b41e283c3072e201c37d894720821b6c3ec8a2b0ea2218c3a38a168fb30cb44f546db86ee1f441cd453794ce042c1778a6b0c5a14dc3e387f30ff629b451d86f705d61c944a39041053627ac504834725f918b61e283c10c36188c82b8a628a6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2abc085917b268a1a4c3fc873b01b22a944ed8905157e15e435d86411446081c275869b153a079c76b40db814a1c7c0128b2f155e028c1df80d914461bf417280db099a0bbc0688a9d2ada24f444082ad03ce039206dc0a30e3e042c01280a50a262a445978e93100a036451180db090a0b9437e84430e4d039614f89da81b70b9437e8aaf0e3e0f141df83c30782103c14484110c3625dc032807d12a2276c4a1894510de207498989bf01b62a041d180d109a21c5c3258a9d18a6079c3e68a1081b70f0c1e0857709c5036621d842b282615243a7402581462fbc08583bf07821264207861b082201f403280ed0b02029421e842b0056005c01282a901b62aac55d8ab713b225d417680d901ca04c451089c70d12081c54d81e70ce63b2a072cbef01b22adc1e183c10e9e163c2718a7f021a04d44238955212e0a7450740d9877e0f0c06884d1099a1c6c29d8a2101b2268206dc0a50146042c24c80ed077e0f04207861b004a0aa43e3841100fa01942c0843d0856005c1e1802901ca1bdc391893b128a255440e812f028e03ec09884d10e2e1a24747892f01b6036450f86731439051e05280a30216126407683bf07821044032807d081e186c01280e505521f1c37b87231276255449e8945103a04bc47c8581096210f4219871b0e9e144c2c781470c6e1aec48085b30856005c1e480931162234c8f7848b1a59051e15487c7218e1cfc33a876e8263029421e842b077e00ac00b83c300520f0407d84d11bc2379c38b81d30d12081c4688df52a023732097c2a90f8e0efca09853b138e13342cb80d10a9e04bc16282f105ca2574568412f825e07a4352412f944a259c4ae82cb0269039605280a317de042c24c80ed077e0f04207861b004a0aa43e38aaf082201f44ed89af128621bc4bb82f100ca0ddc0728637259e2a92072c9db0c360f141e0864b153a186437c820d20a100965f7843b004a10cc3fd8e930296167c2ce8aaf156e25dc29d856f05e22c9c63a89bf187239ec60f86d5249a04c490c8e8e81b725cc33989708147039406d861b0146029421d842b053e0a745a8812f02961fec2a183af028e02bcaba8d3d29ba34da0a3ce5b087a3e24052843b0856150c30d812f0296042c21985a7067a05c40a385b30c6e074490086bf0f5e0efc1da83c1082202b411a4147814a19d4747412f825e2ada076c4990511039605180a5002e00a43fc814b053a2844500829701ca47cc081835504b228da072c0a50146036c30d87f902960a5c0729399021503965008b51053e276c0f1829d142229e421d842b12ee058417689fb10d622045ce8a230e1e0d7c863854b180e18844d240db8146039414b80ed014a0a7c0a3867501b63a9a0a3c3bf028d0a5e1c582fd0ff20eca072c3bf078203940b0810b00f61052072c0a30716029421d842b002e00a407287fb029629e4557829714460d14982816d0a96024c03b89a4852f1fec0a5873d014a0efc1e0810b156e17d424c82891502104c5d78977021a01944ed80dd0c5e1ca2072c0a3075e0e2c0528e93165e30bc170888a81470efc1e080a302161264072840e829330cc6fa40e581da028c05282a91006042c24c8289053e0a74072861b05521f1c33a82150c6e04bc0a48a0d0cee277a0a4c2970cee28144f789650e8205246d54297956629d44b98aa10e820e040a4c95313cd04be4ed8a79142228040f1833881cb042c1df83c109324e5430d80e523de34f2076c0a516a1039624c869c8147042c0518289014a0aa40518805014a1a7403e80e5014a10f4215802b002e02b434780ec81cb10f421d870f218e1d741a981491775028e05180a50552201421d842b05fa10f41df802b002e009409780bd0e7603943088b510e1601f4103939d1532274c54b8625134d04be052812f02c20bf4154802b002e1904323872d152600ac00b820703d2392a0b0c01700521c72097c2a9087a10ec1df801700520f0403d8141082a1cb4863875d06a60d5408140a3814a10ec21582a9100a10f41df83c3003e10cc1e0812f00f64e1414e90e1082a15e429b80a30c36190405780670d2219d46a6412f814a10ec2158543055220140978149015e06920a4c2fd0056005c01481010e1e2d447158161053e4472097c0a50552201421e802b002e00a407e8bbb053e02bcaac80ed8f9e08240f495750cea342206dc3c5078219e482b86dc814b029406d80af0209036e05280db0932042a06dd15701b610f421583c5004a10cc1a190ff108a0d2a06dd15701b5029607680a5029204bc3ed8e92846b34f469c8d2d1a7e40ac69b4161878a0efc32085ec82930294076812f1d2626e42a9412fa2ae042c1df83c1272a0416aba8cf281b73a4c2a989b90fb50296052955d021603b4052810501b600a41448017138a03f4831842b012610ec5798e93025e0dcc3a8877902da1f5c54389a9130226844c3832d258104be0528029020a042c1448017138a03f483180ed15e61c0474940db814a00a4082810b0512005c4e280fd20c61c5407680db1d26471457940db80520a2400b89c501fa418c38a83c507860f043fe8a4f01b628fc273878705a60afa06dc969021a262c3e38a3d01b64152082c0a50e2a042c14480ed09a626c43e388010ffa041452b8a3d149e25a452589e7127625541be8a270ea20dca082c9b10ffa) (ReplayFast.packedGroup 6 0x70c72f90091d4a2d7c6bb42dfa57e0c52165c25b08ae39dc22e83b900ca12140ec803923fa0cbc053817108260b2c36686d705be39ac6b48e731cea198428f8e6d039713bc9e9858303950b7e73b845d24f60b7c2d983cd115a22dc45c882907410b7e73b845d24f6122c2c0804b02b24624961868b23163a6c7f88d7527a624ac92d8ea30d6a4a82165ce971cde35c416f8ea908ba0b2c92742dfa31216cc1e683e52ae63a7a0ecc45d1c9a39140ec86cd0dae49ec72a8e5727a61984727851f219a35920ecc45d0cda012c24281d90b6638b41e688ad116e22c47d488b91052234ca0d932500d64f4c245810d0422162447180b7241a35920ecc45d090a462472a80b703b235947d982cb844a20e416f848a84b7005c33680831cee012c032848504b64afc1648e451b7200e48fe80a727de05c46b48e1101723ec4736910f1ce60b2c18ac4110f010b2622e943f2646252c427916510b2168438288d30422209c47582ed2839096e3368e77009611741dc8065090a0c54053832f08260b244278e6b1ad24b7c97191651ce609ec2fc86610d7e2edc23f825b29d239b2164ce97059239ba197c03908ae45e412293c127750c5672682c91c890bf632c826f0cf90bc673685871ce90bbe025845d0772252c42c943f11a2089c2d992ac85d72c746da8195213d0b9e0e7826b0cb23e748b142e5a03250fa088ce550222371a170d13124110b7e45792c523a10b2e96f8e6e859311744a5927b08ba252c42c943f2646459446788d30e0a12e42d088b9104e172c992941d12120434176885080ab005c227918925e2021414984831c1e3f348d8874d206a490c16c82d105aa143402a42c5a52e4f4a15ec18522190ab636a914a8553005c3308483010a114c64091b283e319640e7908b10c221d43408fdb03e10a26023846322ea08f424692f5045208ac46888cf211621d47d4809902120dfc40881cf04d61964994867f0cfa1d1437f85b711fa0eec00684a124ad0966141858b229d08d60d381b922d63842119d16f03ca4f6a112c04708c6233c4698fa9104e446a111c4f51c21087603284851d09085624280b71ced083605482bd191d081e2418661222a0a4c12286c105421d2c8a387f5208907a6102820303ae1c6c37941e7802e031401f802c83cb086431c903483c7160422987890ba617947ae8543254e1a3a0e8cdbd1d06392a0b0d15d226d052e0d5846d02f6485a0a4d09f28264e3a0a3c663239a313209ac71721dd04c604e93e325f61024a129007299d04be32c81cf1fa222d44568879111a0894407410b8a0a501a076c7eb15a9039600b821d044600b206fc635206903669a0903503bd02960b9809080ab071402c402b88e2111c1fd83f3259a0fc2014d41b1f6e0232012c29b0d7d005e4418025014a10ac21e80170d123a3a012c017014a19d200fc45d03a64a1c1f3401780aa0efc1e180170e2e134401580e501a200a40528aaf004a037c3e383bf0782042c406801f155603b42fa84110dee25cc53e8065074500ae00b8055014a009406f843305de00ac00f86412a2900ae1e280170e2e0f0c072901b077e134406880550c36029401280df0f8e0f04085828908221914320863700ca20342fa812f01b20b244ec89d10056258206cc0a5004a037c3e380d9149d04be05289db15022a944bb82110f55039602a80a5004a037c0148806802f015400b801f00531904085401f814a009406f810b0932203200bc0a5004a037c02a810b0c82201c00f81d10f5e0f141e18719203616cc014836b02e24804052802501be203400b859726a233ca014c3c5014a009406f80550216190440383c3003e1c6480d802903a21ebc1e087ad120220342c085b302623ba2014c025014a1b0c5138a37068e279200fc0a50216009406f80550c82203440380ed0c6e191418280e5003e051c7c4401f814a009406f805502161914320880d100e03b42fa830501ca0f141e1901b0bb21bd41c88029002e040430d87c7077e007c1e0858f0ade1044093806505b61e4c10681e5026a04bc0a48a7914ee21fc4e74135821604d4774414787221d5c05285f5004a10f421987c50d7e051c5d9836e828f042c076801f0052049ca71412f86520f14052802501be01540858641100e0f0c072901b0dea0e4440680ed0c8a0c142fa861b0f8e0efc00f8029078215bc208812700ca0b6c481820d159e08543928943128e21bc820823307360dd44d540e5814a009409780e5028e0da47744147825e0294012810b06d204d6052802501be0154320880d0b02201c2d98eef2872029401280df07824e4c24581d308be40f477340e5825e0294085802501be0154320880d0b02201c2d983c30782039477490470f5e1eb44808131a872122a097c025014a116a072c0a5087a10ac01291f701bd036e317849481b31bdc51f83a312d1028e9e99567119d015608587b9092500ae37b83a2804b10ac21e80a50146036c38b8689004a0364015814b00aa201433a829f053a556c7778f890b4d036e05280a3004a0364015814b00aa2014258843b08560f141df83c32036132c2688549032e06540b894230b4e343202ac02b0296009405180a5087a10ec21583bf07861c343fc8055099613442a4819703164354863402b804a028c052843d087600ac00b84331522036c55b870d05fa)) (q (ReplayFast.packedGroup 6 0x2de15087f51f1d01fe7358e99287e115ca0640559296233c7d480a71ad6493c74840299cee00a402a8e8d13c6234441692af016e33ca02ac055005201fc03284850222448c747411180aa01fc0e58e77016e012c242806500fe00a402a81d925be044409941d99d0a3a9a088ccfd1d5a5604227811082673a5c96f8e9a816f00a405b81d90da63a3205bc05500fe010405380291cee012c22e83b900ca12140ec894b11a2422c05b821d02664fc49f792651c2216cc15393491f92196492b867d029e095a153c2fd1acd08760ec807f1cee252c468908b08ba0ee492b8e3b09ea087472d42a3a116495c71d84f5043a359a099ce770052029c09981d9016e11744a588cf11724c9426b88d100960ee42428d6d1f92196492b81a709da156474a847f22fe48842bf41d980fe015409981cba2723a3a099c0291cee04cc0e581d90da61b2475441d99cee00a402a807f014e04cc0e5804b08ba0ee44a588d1211602dc96f81d90b661964151867d1d3609bc9f88e648547422c71d92571cca13d410ec8991c210766014807f00ca121493241cb80963a9c96f8eac826700a402a821d00fd02de4a588cf1f5235c47d9813324b501560328485016e02cc73b80291d92012c05b8ce925be39548f4807f00aa07ca05bc0291d9201fc73b845d0772019424280b7014e35940e58e530da6278c7e4937711a2005c72984510106495c27685591c9e11fc222866724ca456c20b93a0839700ec22880832312414c8d881711c9e07640e58e4c83b300ec82981710bde3e8c17540b780964b7c72a402980fe019424280b71c9607640599139048a39dc1498e8f19e60a8c36a82c90bf200a413c82a72ab62d32164c2930bc6091432586bd1c320a5c15042a38bc609148b2927f0bf209e43258e191699076605b814980ca12140598141842a3a42069c58320d102de00b807f1cee012c22e80650106114401d80b71c96029c95d82450bc647ec570814123824e3c87581491dba0764150827b1d1e1b2474882911ad64da441d8fa9117a233ca0d9325091617e426b85810c960be45dd91f301a6226440481270f62070a0ecc04b054209ec97a8d6a82bb012c7d488b926d23dfca0d4133a2ca084c42c823d05da14c205bc07f0076176c82992a522e6198c72592bb048a44545da8bbb155243ea03fce770096117403284850266057420980b71c8a39bc676928523d205c496f8e7304e209b47388e590cc24fec735807f02f63d0c7088823104e528ca3988b911a64fd4a0d848d0916341c31185231cea1e2c61440b782ba04cc73b845d016e55d467d8fd919f102de0ae81331cee121433682c903b20a8c05b86cd08ed0a8e03284850546114c165918925e2179c2ea877d190602ca165c45d1d5233f436b927b1d62122c2c0821e8547012c15182cb05be17e470780670c4a18748aa806a85bf012ca0d801f1176230441688af1052022c1e683cb22a2148474b42cb8cc2117467a8cf90dae49ec67f848b210e433428f8cbe854711747548e9b19fa4a1436b927b2b0205ec9e9817129263ac46e38e111d460ebc3c582b3018a515c86b41d99cee04cc33682c902ba11746748ec9250a1b3436b927b1caa395c330811f1c9a07640c293d30852390c72793a504b71ec43da415d9cd204cc0ae8104846348bc02c4211929233ca0aec15d0c3604cc73b84850cda4eac16482110f1208c405b86cf00ce33fa118c5dd08a646249d588bf222a0a8c3af8065090a33f4732834f1c22512418a42118c36019424282111d2202dc42542118166081e88a93ab048a081c1498ec282bb186c0998e77009633a44a480671ca6085472a8e0f0bf2180ca0d801f055222ec726882d115e022c29083ca826739dc12d813302ba08447388e451cde4fc472c826f2529084622e8e8f039b3f64746415d802e04cc22a825b010639dc03284850c36392c01c93f123f64afc9f780a702e238440ae8e711cb236e46b480b91f6239b40e686c91ce64bac70694e5082209bc5d341cd844a252a0aec1331c9600e49f78e1108aa029c95f824527e2096c73b804b0772084474786c90daa3a440ae8d6b039a55cc33788cc839b39dc6b58e8b20ee0f944558785079a420c2d982bf15c10576708804b077235dc7798dc9163e09bc05c815d102e3a940e683e50d95084601c845d0772252ca1f932305de0b2446885c30b6a02e427c9256826739a473b825b02661174108823105961b343648ea6846311741dc8e8f1fb21b5474b8eab014e35c4112848b27a616041188e9f1176147cabd932485973ab47ec8ea8842339dc12d8e4b048a186c22e80a71d1e3a246b582110916012c22e83b90462209441c941d00d64da42b3925a846322bc96292568423019424288d1119e22bc45c83cd2836104488c41339c96012c22e83b912962344467908b042204cc7358e711cde4b7c7398e3b0cb2495ca748e5909ea39b4708847f249210bc05384871ad104ce42794d702650846725861b048a04cc30d894b014e08946b4413388ba252c46788b9264a234c41391650072012c1dc943f2646507442c85b305da0434108820504620734438881d296e04ca12dc0831cee0194242845704b60b2c725803927e2029c9f782df08260cbc73786cd0dae39cc08f8e74865f005c708845d1d1a1b3436b927b09163a4488792f1023e) (ReplayFast.packedGroup 6 0xf94ab9943f0daa3a92097cd6904d604bc9df818d1c2104460888141923639a2089c91b1ad1044634a92991ace396472e81b11fa24f4c70d40bb80aa00a473b804b08ba0ee40888513014e044c74886c9272602ec99f885911a2233c46981e1045208ac7d488b9104e4c94034810d1ad64bd492d8337101e0a1c24f814f0ab21d0c27e411384ea050487a93931cb64d4401d81131ad1050613a8d751cca0a249a886d500763ac405b8e72822301540148e77009611740a0826b1d2252cc364939301764cfc42c88d1119e234c37f85b7045208ac45c8827264a01a4086811125ea0cdc143849f1f750446364845d077235b41518d68816f3f442e38ed5115a089c7d4955e80d709ac025845d0772234446788d324ae07c445c882709e213cc2e2941b121a01aa02ac02903ba39dc02a817d04b205f405b8055005239dc22e821519e6044433093fb05520b0c6e9808d212620ac7d488b9090e496c992847f0aaa3a7a161c273023e398444a8ef2855335c46b3827323d104461618733022108560be80550052077473b804b042a0aa41618e0f0bf2506c45d88c1105a20a40468fcf28f50aa667c8cfd2412383c41185f92a0d05f6747861b016e05f415382a900ce4a9473442a980aa33ca153ce0f0c060aa20bec055029102de02a802903ba39dc05b817d04b333ec75381f323d105f60328485016605f401481dd1cee012c70782a70bf2506c46088291f9e51ec67c417d805239dc0be811104b24d1c3998cf884b33aa412c8cfc82fb39dc0148485042a05f4161cea904b309a48f440b79d1e015405b92a5029102de02a80291cee096405b42a788ba383c2fc941b117622f441688d3011a122c67a90870b12433467f425983ba019424280b300960a4c2418e0f24d217e4304941b1176230441688af105201ac034822702520a8415382590d150a9e1c5848305261fd43a589c30f8208c41d582a70306022c6768cf5233a3322153c74b22ee03fc0d08f8926cd02de30d805500ca121405b80b2826732fc0338d68816f01540148e770096121410a817d1d3639cc32d8cb3129616241538eb10db216cc9d2892729263994487808b04e620ac82e88b92146506a02ac05502660b2c7478017090a0194932803b08aa020c01481dd1cee17bc82993510bca029c95f8e1102e20b0c16482cd25e21984887811f016e252c16f80b91f620b9436b8ea485bf370c36b8dc8859b39dc014803b26a24afc2f78e1100960ee416693471cc20c246e142cd9d52371c11680b9202d0b2600b8d711ace04446aa92f1221e047c152853f1aee0b2436b8bde859704cc02a821da56e3a3a099c0550052077473b821d0596005c22a8083005239dc16f813325e24624330910f023e1df42d980b708ba0b342468e6f0dae39d2099c45d022604cc2468aad268e1ffc7378eab115a1e24abc42dfa57e1214032841308aa00a40ee82df25e246243ca878f0be60b0c2d28e0f1aaa38e46b342df805239dc0538110843b015410e8e8e84af234446788d3115e209c1e683cb00d60784a5b417582ea055a10ec01708aa020c73b845d043a4bc48c48661221e047c388877d0b661734641825709160b2417882cd879a3b54456822702ba121c35c8f8f05410b266b785871aed095e8c485b30cc24bc404188d1016e22bc1e68256843b00a473b804b08ba029c6b58113091a3a443ff8aad115a087412cc5b3079a39a210ecac7291e3bcc109c26704b1044e025845d0772234446788d3115e3ea445c88271f66496ca0d932500d6084c1bf811304560b3444988e712260874350888d093e156426c421d9ce6428c1e6405580aa00a473b845d059208747538e99241208b49a38823104e216475688b911a61b5ca0d932509164f4c75785f909ae16048a98ea0843b114404180a7043a4bc48c4866105be0b8405b93d305ca4824411848708fe3a2a172d1b11d3d0b866b892092362209ca2d8d6e85bf19848c492f108ba3a5c6b69209045a46c405b882317723a54a57848a843b087474842c980aa00a40ee8e7705920b2e7388ea7273a0b841e642c980aa020c01481dd1cee117422b82cb0d2a4bc48c486610e2216cc2f985a51c1e0b7c17280b7091a122c9e9858905924ed415342e59ae235a4903920885bf3a5c73593b51ad90b2e0148e77014e0444099821da68e3a32099cea9276a39ca088cd71268e35d202ac133022201520d8c04b08ba0ee446888cf11a63ea445c88271f66496ca0d932500d6084c1bf811304562104449885b122617fc2d18891266613d40d84055826639dc01480551d1e012c2ed80a70d163a443678d6b1d2609643c58356826739dc01481331d1e1a5402a861b0106117422b92f1231219842d9821d054e095c05b848b27a61624164ce6d0a3e39d205bc0170096233c469848702ba209c21a847f0d661d2c0358227016d0a9e025845d079a38b445688b7116222e441488d328364c94968806a84af029c6b4421d88ae46242d98e6b079a029c6b683e52ae63a520ecc8d1119e22bc7d488b9079a39cc9068d68826700a473b804b00fe3a4412c82831dee39a203fc0a71ad5015602591651296216446888cf11a608ac457882700d2015403f8111a54a3a3a03fc69508ba22e4992810d1f52089c2fc807f05ca39c422b8e0f25e219846b48fb302ba121c13d874b08fe))) (q (q (ReplayFast.packedGroup 6 0x36f4808818104e219647458151156209ec165410fa03a485426086f31ad63a2472d8659256242dc41c86d51f6624dc7494029802a01540be812f005202a48f88e8f0816094401a861b08ba0ee4424820d011a20cc4158865021e113452a83db0b6612f48928e4b1ad601440a78dbd0472073c708880f03220c6c05a92b4829f21240e88e5a821f2124046882d11a220ac7d4883310f211741dc8d6b00a2496c7448e4b1b7a053c0c08239039e196419482a523364ca4446810f0e920dea106d1f1109211741dc90e91c964b9c4158d6b00a23a240e78659101e2234276820c859724d474942a5922e119433893ce82a31b54166414f909202344158fa91066227c43c845d07720b2c0d2818315c61b540a7805124b6069c0e7865923363ed444680b502a213b40b48e10829f35b46aa8d6722c61db4152814e841b02d410642cb834a060c580420d87723ea47ee888d24b6099427a81a7060e0b7a089c015059600a4242820d02fa044c6b5883d1d210b7e0b78e10859b1624a3542cb80521214106812f01650b26622869080a74acc7084017802e014a090c01702410b0e00b8b58855b005c5c542a9802e3142153c0171d81045600b8114842f005c10b42a3802e3f32144c01707dd0a1e00b952a84b3005c9084227802e443a10ac01710f5081e00b889a83e3005c8ea41eb802e1d320ecc0172455074e00b8fc48363005c7c8415d802e1112016c0170059044e8f88e8e816f1ec42cb4015802a05f4027c9491cd100560be80152aea39c200ace6902fa005405b8795009d02de0be8015016e47bc05481130cc2074c72581b103d6057436b8f67274a1e2c2d99443079a121c45641b1848647bc30d848527b64fa491185b30bce51449008171027a103c0d841d3a30222dc41a91fe82ff521c74e411382fa005405b91ef0152089c0b8817f03a6044c2e0918128a651440ec88ad1d3635d49e98fa902f63a8c92d8e110a1648e20e9d1ef0c36121412180331fe204f49f485b30bce103ca2881b18e762e120bfc17f0d9a3a6c8d58dc682ff1174a2893230b6606c49d2910b1aee35b49e38d54822739548858d64816f00a4103866127f6321c8d58c6b016e3184033811309d246040b88c2518f502de33093fb190e46ac6358e0f0526120c2fc86c10f4623ec64490cd27b2523470881d3211e4c82027d02d11a2074c2c08d56803f032c9e840159cd202dc0be957503e200548f7801f08a6047c8c485b3079a514445b86d7106a50d4779401f8cc247bc054817f009e35e42a6808d04da014472e95711dda160cab9949b003d013e8f7861b048602a42749201009e359c2d9861d04da01cc4d18b6f03ae18520bfc94d02ba35e200ac1f1048647bc0548033044e005410a86cd1cca05fc6e342158c363fc424294510b66080c5dd8258802b005c0f880a923de089c10a845302e2186c0198ff10486005436686d71cca3ac40bc878923b63844a4a80c52a1d005630d803308ba1214a289323225616cc2588015017a096620792f8844f13a44a686cd1ae908566bc910b292507c601482071b9619840f88453023e45e4648927f0dae322a103c029090a08346478c612216019a0f8c02918fa1214643818509d2480463085b3041a0a4c10384830d1619843608dcb1916104c44e8bac83633a6c25c8dc6831b4b0c929413382e2440205bce69016e05f47259575026647bc8c088b7106a1704930945328a2399436b9482826704bc0148c7d04e61174930909324fe4d3c41785811162087c1e691812916147409982a7191502de0978029031a33b463f8e451ce2396473580a904e606146b4936f105a23442428e6b08ba424c96593d301e639cc73680b71ce90636014817d031a00a40f881b1191907c605491ef28a617048c09201116e35e4a4988352ae60f949308eec83631174014848518fa321c1398185212613a42c1948d18c23224866820c831b31ec7218e4d015206142748d6482fb04bc679415d8cc211744a5943f119e16cc8c58486829f40bc1a84149a6620f22088c6d3022105069f481a91f8104be056805482270f94ab98c8882231234468908b1c7504367c088ce816f198428f406b89de160c29540698842109a02ac0291909012e9e98e9e805301540148e7708ba01ac05b804b19e609dc973927d212620ac41686d51f5222e4468932500d235ac749925b029e155474540699d1235ac74993d302ba1ec4745404b9cee00a402a80b70d2a012c22e8095022209dc973905d106620ac4178229045621e445c8827264a01a408682e6822301ac67940bb84ee09d467540b7829201ae02a80291cee02ec03580a7016e00ec9a880bb00d639dc0148055014e02dc95f803b009611741dc8d6b1cb609d4088811327de3842089c659047223346e04111810611748d3814f0caa3a4c36a87672806252a05bc04b08ba0ee408880b7025d044608881410225053e02584ff1156163c0a7916c8227396481f8fd08223044c6b3406b817601540148e77009611741dc80a7022201ac44c909f1c22064c0c686952532012c22e83b903e206c49e9817d123e37020f8c2391b7d06366b6891f1aa901ae6b58e5b0d2a3a2403593d31d1605f623f804b08ba0ab424585811d26147c3d8843f0afa15e40a7c1a709ae02648389324822304446b580b79cd211747e885c7016e) (ReplayFast.packedGroup 6 0x113c8e684ed0aea43e48fb8eed030a09cc47b905d0ebe000c91d868880db11ec14992691f960e54707860f045a186c06a8419192a4e245be85771fc2516414f8301101a2ec43c582731dd9012611691810b8246ec45a88b72402000c0248865103220a40c281ef0c660b8c03642c59a6e1224277858308be0b1400a834d00ba11ec9e988cf119634ec30382f7209d122600a834d058a0354042847b0cc20a4c88f86c11f96352c2ba8577239a340a17bc2f707f10ed626b855c858b0d3400a80d50612021423d866105260b147e586c1076a122224accf70f6233fa244c61b08324e242bb8d38876b47342ba8d38869b0054184834d1a2e0ed466184890cc2125402384631a76350442b858904f64bcc245449588f634e469d87b10c0e413a244d3b519850ed6184834d1a2e330c060c1ad01810d361848015069a0ed4a1d8d3a876b330c1168463008e22249a686d710463ea404d827b1a820bac69c434d802a50ec18493d311a6209c67c822d269a330a171c2e312590c2606a8c5a858b13bc2c1845f05260b1402293d31f260c2446741e1869a3cca0d6c1ab0b064a72060c3b7008e160c9e9929d11a2234c12b81ad035e22bc41383cb079a4d34259822b0452078406042c5858a3f3a1a6c2eb1e75097e2088d2481ab02a473d80ad09b203541da834d04be4c341558d651ae238448c088b7106a49546ff8d66876b136406a930d069a097c1da8e8d044e3d346ff8463064a412472b86d724f90ed612f834d09b20354155930d1c223a346ff83251c9e390c0bc939f01150c9608f849484bf0d3426c80d505564c341da8227078e38446748cf90b8246040e786e3116a517c6ff8879064a33ac133830b04be28c413d86d705d633fa1dac34d09b203549868ce919f233dc8c088b111a6122408f8cfe869b0354679845309b2392c7349421247e13c40e785b31b7a0d3472d40d581aa35aa018c03107691176011953681ab118c26c930d09d613a422e80d51c9a3a5c2e09181287e22c436b88d31d3a122c1d7878b0f62160440440d59c96118c06a8cf288bb11747268e9709f2397222ece4b08ba396a274c4fd09d113c627984d889d313ac26c8cf31cd21984227803507fe4b8430b8e0b09d113ae7448e4b09d6136498684f108c64c3406ac0d51d1913ae27584fd89b239a4279c057089e45a4a1083ff0ba642bc089813489d713ac7268ce91c9e390c0c282f1011513ae23184d909d613cc6758eed1cba09a4a9044f3a61a13cc74b84f999ea4604839926089e74c3422e44f199ee33e4a25918088bb33cc7468273030a1172275c4d908f619842758ab509ce39ac72c818519d913ae26c8e6908f6015c01a83ff217642bc920828909d30ffc23d866109ce06844c644e7889e0e74a1044e38b664ef226cc411002a3c92269c3e50a2212a45ae44cb8b8250e4244449589a6132a0c0c1810929035613485c101a9134e23185c104e62394a1f44d1a7a63c32265c8152301131e30d8d2523de3bea250d0350d79127e2c184ef21ca4f3a24cc4111e4912562c284ef265d0d2e46888ef06950f5e330847f07ae0572090c6610d7e49a491187b302423e62249c6bf0d7a10e43d9847782420b6a232d117019600b2052c0a5106621e46b181cf088911762e091ea88b71a2c961928c888b0c2c6ad8ba488870254033443da3fe3922219c507086510ee23f850b24d23e2488144338472411c8c4430991960c22215c23900a90c2624181a701420c242b04427a642384220ad5291c21104616f8e7a8813113c8c44233a44608ca1f7c2b322110f9ea2f83c487cb1444a9b84ad00590f16a9c85110dd617ca1e1d29123b90f06a9c815c877f021c0d08abc876b021c062802c87471fcc97743a196fe2e021cec087248a0572170c03d02024dec170439b95de2bac3148af0872312e40a4438185aa40d4524437f8bd24654227839886e7021c1b9437da3ce45ca1b9c0c500820acc1b995090bae4c3a1bdd34f0a42424a1bbc6e512fd0dce2f0914928e50b268ca84c90982479c22785e905910dc65ad8b2486bf131c9184357898a1b8449c435188fe13fc2c7878d21bd0136011804d04010d3e3b585bb0cf5074622981d08697160c2934345897a4652165c66505950d0e07290f2865f0cbc6cb4341889e078c0e8433d84e60ce6330811f27f63bca19bc5890daa1812197c0a919590c560ad8d5e86131e8c93442fda66651b217bc4d727610bc684793d285df196428b901285db0c1c05a955285d7198449a410d821a4f4a0c9c193213d0b9e133901485cb13b40ae42e1a9ee499a12dc47f04b50b7e1f18014859b160c6cc423988fe08e2165c50902b90a961ca92688283064c0a042398a1219a40ae4141848a0502106c68b0f0647920e8c6612341064643c955082fb1e54abc415f9132396a0aac0c524960762097c47f03d60152000c00127b9043e301815e80ab11fc7e3815c80a3490401640298d8e43b417b89bc802b39dc0148015025e0154054805119e63a34087913902a9023e136808e82ab3a3c28c89e2829f1b4c138927c821f3a346b5910b1d21014602a80a9025e00a46798e8d1ad601440878e4a82271dfc978410f88ba073c1349107011900a6089801500aa102c12891f1015205f401485e302aa4ee49e68653085210bc258870d1d1e043c6b5845d1d12)) (q (ReplayFast.packedGroup 6 0x20c22b91f909da026c8c492f102e216cc1f3875f11e60c267268e45072236d2014c029002904be22b8661010611fc0ae92f10f2204bc306957d26b900a61848315000600a422b8661010611fc219815c862b000c02ac4570cc2020c23f815d0a0e04fc8c440298006115c3308083061211fc0ae823900520354978879100aa183435d857108320fc2184c015000608ac01442f788f6198430394368457020c22b91f908f652d4330811323124bc4a1b87910c0e18342f991b70de600ec252822b07d64e820a4c4570cc2020c23f815d04720522173c34b27a500a6014801485c7029c00142cd9f120e3419042c58106115c8fc850d0a1e411c961414987ae052212fc419215d08ae23d84d284533a2c2c18e8883db11ec303904f07f21d547fd41498d1a4164a4a410fa8de50fc2c1858908c6369a014c00301aa00a404d8171010611ec330845723f252540f5868d0e221e6c1eb80a7021e05240f68ca118ca327c0868c7683db020c22b91f908f61984a4a81eb0d1a1c443cd83d70a2212a45ae84a5013605c43af80a709da00ec9d083e5008a0fac35f827b18c24da441c88ef1d12534c29541498a2212a42d9847b078e0f148e3860704f60fe402283cd115a3ea49b48c66821f05c422b868d09da0e7463f8c8729a62172014c003013605c4014409b810611ec330845723f252540f5868d0e221e6c1eb80a720a6427c853800f013614441e284a929a1026e388847b236e16949ae8a4921922e6409181668053000c041847b0cc2115c8fc949503d61a34388879b07ae1d7c05384ed0052026c28884a9021e471ca1d860704f60fe4022814926d23ea478588cf09a105260a48d8c821f000c041845723f211ec330949503d61a34388879b07ae029c3af8029013614442548b5d094a16cc27683e700764e841f2804507d61afc13d810f26d220ec4138fcf1d19043e0a4810f1ac2361c42f82672a210526166852b11e23f4c41388d51f9e4f4c274409b8cc20e7428691b7208e169435f827b0292118c023809b107220ec47788271f9e3c740358f18829336346c7907f00d500a6041847b0cc2115c8fc949503d61a34388879b07ae16cc05383c7079a22b47d48029078a14448e38607095209ec1fc804526d235aa014c4570cc21a342d983cd115a3ea445a8865010611ec8fc949503d61c443cd83d7014e13b428691b7208e169435f827b00523fb4087cd9f05ce361a014c3cd11663f4c3af814900d612c425c80291c024ed46ae404988f60a4c1a68fcb24d20e54977400380923afc00180490931000e0248d2d021e000c02480d5238e09eca1d861b0966326c4098d8883a346dc8fc410fa23e000e0248d2d00920354654826900050296023814a800702940248f4f1e02113c046882f104e08b47e78003058902960248cf100923d3c8c088b7106a10f2024c4110092074475e404981aa10440528ca7009202941844049814a012406a810f238e09eca1d861b055637fc259822a821f043c02482ab014a03546ff81ed04be324c1148dff055602344158c7918ce3e040bc8e5a84bf1984155822709fe13ac2788021003209ec4c4822b0bca174c222877d299908ae17b8c76845337fc6348cb91942324c231927d21261b5c1a08cba83db37fc03383252302317c63188b7106a4952052c0a504be0746171810f8092035415140a5802a012415580d51bfe0a8c27180a5021e471ca1d827b1d6602344158fa91fda0c546c0410f9bfe1a54087822d03a2011c444905d0dae0cf20e8c22d08be09a493e84f30dae16cc0e88d9c821f117c3368db1011a49f4849882b105e161c7d488270db224946cd8fed269a480c835822b04520e9a052c0d50546029411380190046043c27585b3014a089c00c8023021e37fc0f6822d04d213ce8de905c89e313ac1138019004213fc23d866108a649a435f87b70c1a11143c785e50e2e10642a18569215d13ae11380230032008433084530d121e3c3be9463088b13fc37984dd215e12bc25e8418821f11ec8e386070522413c19d83f90f6e08fca7184dd208e192c087872e83db13fc23d82270556114c3308db1011a20ac4168fa911a2366c231804726aa4dd47f680990b0209ec0d3857d05d61afc2bd8f892aee0fa45348a290fd23902052c4e31bfe3bb4930882f104e20cc4328273055611141168fcf269a000c6c780a503da49b46ae4445a4c220ac7d4883310f209cc2748fed04f6471c71e81cf088a13ea274cd8f2876368a271d29300cd0a8e23d86610556114c0428e0f0526447c1a682a30c1a3f2c934850103e246cc1ca85e509b307140918d0280930124725434d88f60d32259d11f00cd01260248e8889133de41268f16869b0a4c1518fcb0aea49a2180c5771a050bde0ad8c9680930124171c0d501650b16a068f9e80db118ca0240498092160c22f9405058901260248015058a447c03685891d3e4334755406d88f60a4c9348fcb223e02143308f690aea06e48e68daf084e20c44168fd311a239bc271920080930b1400a80d5009232241498fcb08f649a40428661219a15d40dc91cd084e20bc41688b111a246046838ca480930054162806d0b1201220f7c17b09ea1cc2024c08508f619841498e0f24d23f2c2fc80491d1643342ba91cd1ce901b61628015045a021423d8661052649a47e5839500da) (q (ReplayFast.packedGroup 6 0x30c9e4813b28ea049a18acd351eb637b489f8f08806300c473d42a588f60a440da82a51f950c061548f0085ef0a8414980b285c301ec2e842c5a36e05a2154d2011a590826a488126838f008c100418d86922c1457a8af6822f1bcc26f812e821b30047ff8c430faa2fea06ec29124d21ecc82140cf8736033c3178b48819f2d4c3158b4a806300c40868003227251fc23d8661156a06840da831f022e06342f380dd05c200cc02b8243099a071c8ee820121062eecaa3904b243e0a840dd842b040e10b406794c903d9071e3308027004610ac2168687299a536206ec003031a179c08b803108f604340da831f03422ad489c80b3038e090c06e41c7a09608a42cb8b2516322bfc1968e5a8377267c4cd897b0c5e2d3a06ec1c3063e068455a80dd00f63fa40378b4e81bb01940ee8229099a165c59a8ac516222b7c06e87072995063608b810d0062000c0dd81c7031a000c8c4843125861a2c33090eb0406418c38a8a51054202cc90f81ed0f620aa20f6c47b0d760fa42bf41c780061a2c23d81b52272420c0e0906105b2080c0f68243083106ee0e181a1156a08a42cb813d861e2b7a08bc031000611ec08681b5063e068455a9139007a071c1158209022e02cc02b8243027a106c0dd816329c6008c8994117800611ec0da822b007a44e48418c23243a0b6419d811728ea07b457e81fb040e4d144cf899b12f618bc81382208413070c104422b807a006c01380c31086080415882db29c644ca104c0b3027a06ec11485971329071e001803d08f604340da803103422ad489c9189293a1a2c9618431038e402c0dd82db034e070ca2c811715fa12c47fb917705d645b413d85811cb6082469b90a9107e4d5c65f4209a846082446c90a926ea3632104c835011d071e0618c6e837700f48058162836b000c14b818d848602ca0b1c2db243a4f241f989ff083104be20c83f2806300c4285825908f61984001812f034a06342f38687050a1edc3ae81b500d6058c5dd904b186a201c2cf41b5800611ec09781a5031a021c08681b5040e015c05941b5800600c40dd847b0cc204bc0d2850b031a0a143db86c104b251fc37783230d0e043489c80b3053a06940c18e5b038e17ec03d826d1a6e345c66984b915820d1c59c418d81ce0634035412f800600c40dd8087007a031480582090456000c23d8661010e00c40dd80c5007a402c10480c928fe44e4285812f02e2096434385e70b66043410080b306123fdc25882cd2a4e06d4162829d122a325472d82f70442345c1e488b111a634dc6838cfe85ef48047858e7501e61da45e28bed06662f82162ce5b057f0c045d1876117a60ccc5f1412f818a00f409782851fee040a104c0c5293a08220ddc291037610ea104d47108b507260e492011e3e3c6c6ef80d388be034a0e4cd4f1a4651346a441c796622bec1a38b208193090490e81b080d7004c01380c9019a080410493d10482210ca7181c680630434001947f0062060c0d2806b031a179c8db82bf050a0b4c90286ef02d613947c4859715ba3a2a0c6c68b01ce418412091c081cf0634345406b806206940c1810d08f6000ca3f81dd01660194019824327ae080414b8203004e179c8db8169240a07b40e480e7020e045c11485970e76385459a8ac51622037481b4031810e11ec330800328fe00f4062900b058a0b8402b824304520a5c01882b9056204bc10391b705b605c407b868b08b61d7c0d3812323861bcc3a586c104f63a2c22f848b11a2233c4778fa900d64d5c197403188f6000c121829700ae00c4043803d018a402c17b8308852f0a4414b42f7800644e4121947f0406179c8db82e302e216cc17b4309a25a4f5486142f7845212c417b845f1596122c46888af079239aa180c3971a022e8a17bccf7240239b2171c0c5007a530c08142e1821a02ca162c10d1ca10a5e934838b054108aea9e820683db11ec0d58291054906aea2c921d215d04be062808705720ac48db924b24a64874103868a821b000c89c847b01520a4c7e59269072a043426c800308f60a4c9348fcb015244e4180410d800611ec14992691f123f2c1ca900d037223740d9824105420ec49c38297189e166c977810d0356060c0d2812f02fe2caa0d5c003201a11ec1498fcb11ba090415083b124d20e549c381b3189e06e43e091391fee0b82086c2931f9611ec934839503724bbc8068eed1de6397c097845f0916423c086412f8306069403c410d807a031407d82e102e212c4565808b1a1d035602a82cf070a408c1b7405586da0dac17990228007000c73d402996da2ddc19f8b72800700540018029008b020c22b91f908f6089c33092f1023e43fc3069436805300540148003008a020c22b91f909da54b48c492f10456015409785b30ebe003c829817106110116022801481371d6c19040458006052406a8045005231ea022c0030106115c8fc84ed08f600a408691c70c0e0bdc13d81ab01364bc4aa781710ebe12a41fc80451d120c9429588ed1fa63ea446a93691afd06ae041845723f2017416281ec821b000c041845723f213b423d80290cc20c54204909f02e2043475a8ed1073a387c0538d7d26e606ac8568838821b0c541718003213e11ec2048457005219841ce810d033d0c962c18e4e862b00a418a8002821b2f3c4798d651c9e05c40868e10862b) (ReplayFast.packedGroup 6 0x15c22b842d086216cc8cf8329075e0a7435f92690c1e1edc16d93d109c2032c10384af09621334061817100be39d4900849480bf0344001824308ae16cc03281dd00be041c18086d701f1041e5c68bdf1792083c11740f988ae0884583911126e903ce22b842d010311ec001824305420a94a7184e10cba0cea00ec0030062006400b868708ae179c8cf947f05a20b3c9f982af0756007202fc33f055203ca00ec36906de0074184818929f900761b78369099a41d40ce8c352752406a00bc59701f2198423d8017184e000c00c80570bce467c01880a904860074159822b27b64f5c16d830902760824a5181c2803b000c018801901f2005c1d78c1d0152179c39d80330d0e115c2168431233e51fc266801d07120a9c0a1802703ee046c02f836d02d240c403b8b0d16762d1c59a8adf02722d1200ec0030032467c01880f9099a005c1d78c1d0486179c39d866108f6309c01980570d0e115c2088081053a1afc93483ed0c1e0fa481882db020e39ec749801d0dae310c5c68c3b17d62f24390849d09b60de410788e881f3005c1d58030803b238461b40178b2e000c00c8243000600c400c80f90d0e179c39d880d183a00cc22b843105420a94a71801702360b8408a401785420a3405480330d0e467c00b82b3295a528c11594fd0201005e01980570d0e115c218810903ee007400b819d00ee04f2084c34d06d20dbc83a819d024e0c6c9e840f98b2e00c400180190152481412382a10d0e0abc1b7817106d20b7416782d105a6015c22b85e70b6611ec8cf832901f21f1c404834b0eae1adc19383f92922528c1f6810d022e2fec5b58b8d15b230fc1ba810916250436086811784520c02086c10d022e18945c78b7515922e24381884c822f2b5c6188bdd18822da419882e8821b2de43128bf881f300c400180190d0e0abc1b493f3048e0ca423d86610cda40c435d80f90ba201ec7f1830481f3015c0ee83e9243e3fac60e81ab01f21d0460a40c98d161e44663406b8a0e14f2024d4570381007e81c8ff90405007615781f703fe11da00cc01d0062000ca3f847b0cc244e400f811323124f442f384dd08560064097401f80060074024801f006201ac9d2859e80d710c4001801d0092007c018868700d60ebc2cf406b854a11ec00182f7019207ec115836f00d60672024c08308ae47e411c88532311007e018801d0cc2000c89c947f003e044c8c493d10bce1374215801904bd007e0018031003a0a9489c947f003e1a2ca3b87910efe487437984dd04bd007e0018031003a007c1d5829d0166449c7e5401f80060a94216843108f60bdc06481fd03ea210c08e82ad0af5007600f8031003a4a4423d866102263e3c60d401f80620074948859500060074978875f00624a44024801f010647f48fc817109da04340bf8e871d3a14ac7e988d526ea35da086c003003a4624018811327a2007c04191f909da4bc48fe81712a5a51fc2f381d10ebe16cc948804922721cd408b84ad0cc211eca1b81c3021a4bbc14b81b107d60c3c5b14117822e0c942c28e7c822f521c2c38e94803f000ca3f847b0cc200748c485e703a24bc401881132522045c0e4817106aa1b04148832702ee0d9c159801e82ef000c0bb918886ab4bbc818906d052d0726001801d231216cc018811327a24a4489c83550392031c0019139054a0bdc06488430032137c12f4355822e000c00e9189006205de08993d1148247e425680c980060a9406482f6822f000c00e91890bce00c49488734803b00c400e878b022e4bbc22b82a4822f198400e847b0d8249cc01886870efe1e44227800328fe51dc148921d022e0b6a00fc17719ce05cc6d9401d889e10b42188003006211ec330868b003a0abc0fb81ff06aa0d4c613921d005a007c23d8c27243a0ebc7c786ef213204ba00fc66124e61d7400f82da86ab000c018868b003a07fc0fb81fb055e113c2188355054106ae5f98c1517ae46bc316401d800600c4345847b0cc2007422b843103560a94064884300d6032c0ce93d106da0dbc3ab839e86ab106423d829129c6487415683f28357113c20c800300620d3423d82970d16179c00e845728fe0bdc2cb83ab075e06ac60e805f058a01dc594405f833a0d54a93401d8062000c159844f28fe00743c8877f0d0e4fa498786f304be128c7fa83ee803b113c20c8031000610b4227805f0d16018400185e708f600f4227845708620a9411580c927b600741f982f7075606ac16d811b04122bf202fd4a303125584a39924b0832401c0d59389240900c601880ad00bd0c966f48f5707223c120acc45f008e05649b941eb864a2fd202fc003070a179c01891fd08ae020ca3f847b25e207ac0e886f320b2067c063805f0562081c06e921c80bf000c04185e708ae11ec97881eb28fe1bcc8fc84a90bd204bc23d8039003a017c100884305361ecc9344385a3b200c2195cbab17420cac5d3417f82fe3a1a1b5c2291dd10c5602b8033010242bc0fa82ad297502de40680b7100d049e26f81268393072418a434d802652c20e8c08703a106ae03081aa8697202440687b321b10d267c4838d063d0d1e3308597192a1ec405081ec8683140c1a08c490fd62ffa1a0c7e50fc61f745fe433f8b1234dca118f0a867b1424a66432f818a0b12192c33f065a2f32191c80d0f5a4692061c057007a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b41968be4808b004401780030486104c0148411003e407c0108595183a30446098629181900c622b868c805f00a4008801f000619848c482a123164704875843108ae0a4497786bb05ee00cc1a140298822004400f80030cc217542f485e70d0e00a421580cb010a00bc80f81e50486104c534802111fe2992017c0030822004400f86610d0e17542f380290856021406585e905420a3420780c88053104400880030bd200a412182a1051a103c12180a9015a17a406440298822004400f80030bd2104c017901f03ca00c470780290a7e47f405940298822004400f80030bd2104c017901f03ca00c43be8e0f046e198401482d707020a4403184390d7a06c41ca80e3061e3cec5b18b610fde2d92018c59b183a2fcc6078c111826188c3f58f48805f000c2f480110826104400f866105ee0a840538291051a4bbc81a87b5086a00bc8648e7901b240e4814834d004a48140b78eed19323ba46c18edb02b2388a017c4110022007c0538687000637fc924859b183a070c937811916c500a600881e525de0a6c35e4025865600a40f5862517ce0ccc5ec401f8022198400f847f01024bc434580030862007c008802f0f7601143db93d1006200942ea844f006611fc330829d0d7e488c34182010586103c90f4045a5e21a2c06d80030022007c23f8025005e1eec2d9845308ae105c8df873d08220a4c707859f206a0b441d98059046606e40ce804500ee01e206dc4570165009600f847f0022198401280818f621ed434540258d16004400185e9081e02040548024819719840418457085503267f180d90041020634580030bce175400f8081010a19842158457013f004470781e505ed020600884170d16009600f847f0cc2020400881e5004902063458fe325e2115c00191bf0022104401082a1051a0362026cd0b1dc63b6c8d58dd080930b541c58387094100c6019824703ea1194a5d401f8006007c33094430d160044978802f0f5a4f441c08431009a00cc121804900620ec414e91170d7e0d0c911806b818e4772018c0030022007c34592f1005e01247c486612886013412187ad27a20e0422b84310b6649c408f841105421adc00b82bf00e600c406382b100d500c60c181a515da00c2039cbbb05f2031c035d117040d0126001801f0cc20134121868b00224bc4017845724e2047caad86b700921fdc5d4840f24de08a473d404d8006007c33094430d160044978802f0f5a0e0422b8431292a047c035804d05ee0ec405982931c1e016481a809f05b2071414280e3034a00f41a1404d80220132035d2f108ae1a2c00883af05ee01360f28e0f0165011679f8d2b1dfe44fc6f240319a523cf477e913f1bc500be33084290f69007e00880030822198489c92f128861a2c22985b30baa179c3da9031006200cc121859b183a007c022829d0d7e488c30a868304020b64207802f243d01161a08f2f1e7e3bfca268f44803f40e4617801f06d2005a018c00300221a2c97884532272104420985951fc6307460a8c1118261f7479d40219a52019c77e401fa07230bc15f40179dd23b8c776944d1db500460018011002e11ec303904f0e96198452485dd28fe007c19d87b10416192c8f9870927063e2c379401f88f619843038a49209e17748e3947f25de0e8c61e87f511ea0c8c124820b09be4b2200bc0112756000a008c0170022089c001801f0f1224cc3ca847b055640243be878f0042021427f947f0de6137490585410a7212fc2bd90830976418452083351de5007e00b845325e100762a1825d026d004623d801d00ae000c01980170556114ca3f8661015a37fc054824323124bc400881b50692047c15081c30bce1df487f92ef0b3a55dc37980210046135419c801f29c6477409d8126803f008ca53819b037638440bc8cfe8023114c23d86611bfe4624613811f0bce0ecc1208010803b005c02282a3016500662299188802351fc1798f5d1c5e00440e34017800600c400c919f0066005c00e801f0486198410193e92382418c1a984cd25560cf490582b4803f4e942cf801f0006519405692c3010100760018031002e007400c824304064fa4831868a803b006400f847b052e006400e801f8486000a00ec0030032467c00b803127d200cc266807328ca0b6c8e08203003e4e9460e859b009a1a2c3bf836528aa0ad48fe92890039013600b8003006251fc26f80c8803f000c0188017274a007a00ec07706e230647b940178032000c0198017003a090c026401d800600641218031003a0e9403540c39cda01ee3e58d6880d7000c0188017252200640198c1d0bce0074617859b28fe074423d919f00ca077433080ad01520eac08992f103863e3c1b1927302c6133403b8ae9168238545a38b430fa2036a00ec0030032090c00e405f8efe0c641b4401d8062005c948801908f63f8c14b800328fe179c0e8801d08f6015c33092f10efe51549e8927305b6137c1f980cb00ae02a40e1807b024d007602b803308f60b3c9f982af00460c1400e91f90efe14442548fac809b1984035804d15a50076100836900460c9c3ad91f8802f000c2f380310d0e00742cf80170e7601261d780b6802f005c00c801d000600c4218842d0d0e167c3d8866105a60b3c15783ad016e0c0c18a81ed068e012200ec66108f600c400c8017000600740798c270a9e) (ReplayFast.packedGroup 6 0x2062f8813480f74f9c1444079a25e113c2f4834523c900a601484b708fa4b6203ac5e50d11017e2f4946080ab4afc3ca93fb291e4fc40cc805501aa1722003c26d000d004674580111cf500c6229808b02e21a2ca4a827c802300440538074802301ec02f801108a6161c3e3800300ea1d4c2a892bf015a114c2c38d751b8e00c4647407580be01e43e3800319fa1e942ce85870f8e01d203dc0030b0e004473987a500be114c3e380d880bf004403c80030d9e39cc36785870f8e000c2298cfd015a522c95f8dc70062029c6ba4031876e011c94e93750f96095c0c791fb1ca9004603c87c70006166c03d80110b0e1f1c02f80808023161c3e380110062017e3d280748063161c54487c719fa3a6c17e810f0caa16cc01840118b0e1f1c73987a5188e1f0c8c994eb0f7a419c1ca875506822dac00880c32756017c22b875280f701e4001807b0d9e02060538d3e80f71b3c73986cf0b0e1f1c1db845f19fa3a6c6ba8457015a13bca4580c109163954468813323f901e603d809b010202cc2c3800300f2117c84980c9013d02ce040809b000639cc03cc7a508be161c00a805d08fa123c46780790d5a232c13d85f91f96158c1fc408180f60204367845f0b0e000c849848b11a202cc81640c9891e51ac4688171115e032204dc07b0136032c3d284530b0e1f1c00180d98ea646a2065c0031d210326a4781a923d902ce3ca809f84da399204dc0810dae019a040c6cf000639ca03dc5870f8e000c2cd80810f4a1b3c62387c3232653ac3de906712c60e541a0801100f63f2c00a407b8c36161c36787a5188e0e545b5875501124eac02f806700f5017e37686e7059e05aca939499018a0b0402f40818006027c739845f0b0e3a6c059848b01024c8ca3588d1099612c429288ef0135027e0018f1308be161c001809f29262f42059d4930b0e3a6c73284ef0ed223da04fc6d70b0e000c040c45f1d52424c040914704d2395204dce9b1caa0604a4b8dc728e63842040cdc7266a3a6a03ec41d11ed01e623e805d0d9e161c23587a511ae233c3568923119617e435583f9084a0ed203ac075188e0e5c833931f068101d662394eb17f501ce2378fa928565532035c04705064da200bc09b063e021c0ae40118f861ef416786e70e6d000e00b80030cc200442299178805f119c017406388f20cea02cc5072415013604381e6809316f42064045832e03ba01ec43f1cc500be1dc88c280530ff41ec40259b2a4f8a010c71f16ad007e1ff84368023004400180170bba4eac88a918b06c203746168017000617749d5918b0fea0a749344011805e000c00b84110022007c9e084c6803f000c00b93c1048a0bda00cceed15963ba200bc4110022007c00c87770f16000c3309139002e020c01c8031015a104c73c802500c6086c01040258006004400b8411003e00643c4878b0cc200c401c91fd01061ddc3e3875f03ea079412082370536547486486bf0926210c9e8843529560ab40cf91c31e623c9425882e703c100862088011002e02b40019139003e00643c4878b029219840188e79082600e48fe80830eee0a840318291051a1ff43f880df27a243243da926f086a0dac0128bbb01ee0be406384af29c6049410340178006004400f80190f061e2c33080170fea0ec4010918b0d7649a491182992239008600c80170822004400f87f50436000c89c87770f16198403a87b5005210e4241806b0032004400f87f50cc21ed421c80290d0e000c03a83b107521ddc9e8829d222e1af41a19223018e0f0a00bc00322721044008801f00321ddc3c587890cc2005c8c4918b08620b34010829501520a4c70782f70432090402c812111ba00f2010c0190cc2000c00b918b231210c489c84110022007c3c5804505d61ec435d92231346104c010829b0091011600c8003002e462c2088011003e1e2c3c4875f0166090c4d19223209e22745c180451dc900f60fc803d03460cd4026404984064704875934117820d0c1d0401780320044330825b002e02a404f401780061044008801f0b6644e400c87770f161e243af80b304860a84148828d2192005c9e88045081e40d41df80d900e60092022cf2b1e8234a479e84ef0b06061447b40198822004400f80030032086c022845723fa0d8c89c80ad23120a7c2098049076639e416880d8808b000c89c804480d7104c010806381b2077c9e882d103aa01ac07240458032007c0018045090602143308293184e30b4360829f25de080c33085d50bce1a1c2154045808a11fc00c8011003e000c3308c2700c600cc121829d185a1afc911820080c701142088011003e006410d800308260084031829f2681018e33085d50bce1a1c2158a6914ca417c31189cb03ca2982022c019003e000c33080b3048601148c58203184e30b2022c003048600cc00c8011003e01249778c2d0402488c14e86bc8053079414c86bc803300a48ec8019005f44e40014019805210440088003003202a412189a30406488c81c8b830041006600c847f0006004405982931c1e0bdc10c85ab048208c200cc0190052476200cc011005e000c00c91bf008a01f48914045800600642088011003e4654258875f1e623c941738f32803300a400c8011003e00bc80f802900061984121918b08260114149859b183a2f1c3608c111762304c6068bf32062)) (q (ReplayFast.packedGroup 6 0x18e28984850452165c5a086cd1d3e33e40698dc2804301740428513007e026c0d08ab500420ff484a912127123bbc305806309c2137405a908d037e15cc2b58577245e02fc01680d701d60cd40c683b10f39035e1ed83df085e18d4892875d0c621e7205fc4e1007e0ff401392410bc60ac407d9311130502d6777912108c23f2c147829d24ea0c7c19a82b11c6e035c7654063890a08a42cb8b288043144c04d8ab5034200fc02e80850d2a040401081a701fa00b405a80631dde33ec708826d017d018e042805d007e00b4063847d00c505163668e8c81fb00fc23e805d010a009c2fb93e707f215cc07e83cf07a605742d78147004e06f4917814503aa478a0a3c2d1293a076a07ec0fd19ba253a067c44f05962cfc0a39148804300fc23e805d010a3f2c40d827b05160a3c14e831f004200b406380631dde0cd405e815b15da3f9c067415b9aa2056c71f4063889e2cfc09f830c804300fc01385f727ce0fe403184dd05b6337426483cf07a64794a4e8eef03b60cd437685af219e02f40ae8b03019e15942b8802121963df2080c513156a068401f847d00ba02142308695090a08a42cb8193132e00b489a848b07f22344416808b02020284a6d8b0905aa0e5430982bb168e54e48e6869f0d460bf46a6410188fa021434a8fcb16824c7435886cd2a7247346a840c3807e3fcc26084e4813700fc34a8513013605c40619095080633ea061cf15018a0174026803f08fa17dc9f383f91fe60f3c26084e505ae06cc143816681371a54230805d009a030c04d83fd2242490484e85e301ee2b8204dc05d009a11f434a85f727ce0fe408081b901364d9c2708fcb0dda1d6418e828b24be4b8416d83d12939040602e804d08c20314289822909162344416808b02020174026869508fa1184289822909162344416808b018a07540c3950b11ba0a3c69e85e908b5061e02685f707f2031416982cf05620904272928f0dde143495c818682031a5423e84610a2608a424588d111de0174042819919f6113c02f84b10992130429491e705c9017e01f8cef2a76017ca70810083330b4c16891ca81870174026803f1e2a064c1fe91212712182c92085ad1fe6030c15884c911ba0cba0c9c513045200fc23e805d0bee0fe42458ff311a212c44168acb011633da0c3c5f707f2122c26b88d1119e20b4465808b0abe3532049c0931ad505fe6b78d710d9a127a049ce8108a2020c00a869503321b240bf83fd10fa4e842ef85cf0962024c0c9909f02e2127c33685130be2133c745866b094a4b6a049c19907fa4e84258887d0b6611441638513030e024c84f8171033d024e1fe887d0b9e4e8433684510d2a024c92392e0830f1b2432b851304524f14468908b213e19ec0b8876d093e3bb2049c03b08a2061c049419f8d92144c70884f51cb6392ca6f82750a5906660bf94811d1d065e1098e5283030464753417f82323a320bbcec9042639820b7c4c1244d05ae364864e82c711841388fa10d92195c2308271255e42cc48c8833105620b43b587632142248c43c88d1091e4f3c177800b077a0eec13094411142231413f895712220d6430086a682bf4d94035415987fa113c25b90950bb6003c8c5933d2a89054646781499f5201aa09ec83d1b2504e68f3839c80a30144748409b83724d9c9ec92331f9501f601f8cef220a176c20b40519cd2026c09b801500a2029c679405185263f2c0d3805d049a144c09e8149084e3844415882f09ea05ec48e907b1f4e209c03e9337016a3a2c02885b91d1a3a4c36990132ab6537a028c17b00fa0a4c04280510272392a028cdc31d5600fc0288f9a829306e4745413d85e24aba09dc51301164c9c2138dc502760dcc201413b83e6023209cc22d1f9e4df40f7412d88be160c2af409b813639a206dc0db08fe0ff45de860709c213742a386bb14921edc11f91250c99036e1fe8f2901b502ce13c80b282571464248407d8b121d9403e815081373a0404d8138822346542f48398813704446b5809b08c636f40c980691cb5026e748801501363a3423184f50da64d2411e9175091a083c095812d11a2422c42a90dd0cb2495c1a783bd07760c4a088c11102733a4409bc4850267000c747412f9ae6000c6ba409b87fa21f42e793a108a2020c5de809b047204d2088ce110222118c6b5411182be044400a826f0eda22643368513090a04bc11485971d223a345e28f290f3904be22892e11d22151c74640d789ea197c06b826710f21084447400989ea118432f806b10722154448800927b901a61378068824f09cc93e41258ec625fc1de83bb0dc9048632b86c9216d047e5da8d58823b09c42318fa08233463495192e4822f55947f64115856651cc0c48115162a31348db83170f220db208ac2b305c5043e285933a81930ffc02b90bb07ee2cdc064410d88be3db2079c45f01e50426205824b0bc6427432991f3070615b2083c79d0bc21e5a081c2df1b2503e622685fd26fd0356227803523e20ffc8b4942100ae179426784a301aa10e41f940f388c63692077c8d125c903b688892e481cb454434040e38872169485d40998f96026206fc47b29a103762c18e9881b7151c24b40d9a71253ec7e540d580ae129c25185d1005903262149168818744d4a788102816706147ea82bc813f3cb4912409b87fa181c23d90051779) (ReplayFast.packedGroup 6 0x3bb4062944d0b66039a04bc461076e022ca11882b105a2344245851523a5020e23085571c2101fe8d58dbd0cbe4b547088f1527b205c403cc097007901ce0b88ab5184a24c2038c5b31fce50b49008fcb037236ba01ec1b9021e3f2c8d6868a807713bc9e98073119d00a602388251072045a00ec2110031006e3ba84190bee00749c44019990a0054014803b003239a409b84511d1200f400d818f23f6392a00dc07f1c9611448fd912f08c6036c23d80831c223a34369848d119e3ea4858809f034e469c27f8e250a6a137402c857f00361abc1fc403d81b6029c01e8e171d1900f64338d70807700a405380150052006473480711d1235ac023803b26a21144050821d1d2200ec0ca818f02e24d4401e80791d1d00f670884631d1e00f405f80bd01723ec474540bf9b6a055c72740bd9b8610546e0403d808e1144041847909fe057401e81770b021b340a884908143414c8fd8ead032e3bba04fd3731d1501c6748816b1ad501767b2816b1b2d00a67348015005204dc0148e8105263f2c126805d003233cc241808500e2027c050845f1ed21b4c20f845f1d8e44bc05e857326ba3d72050c24d029e3a3204fc229013e1b4c095409f8452122422f80d280e30a4c7e58483010a121400181b900e213fc8d38655013e1b4c05080bd84e24abc6c5882d0ebe2344a2790de81431b4c7d0848d11a220b4845808b02e2033c17d409f810a438c1498fcb0372069c126809f083a384483d92af1b8620cc41584f710f23e9c1318e60813f469c32a84ff089a09c4957927d212620cc36a858121423dcc07c8545007e0d440cd407185263f2c0dc81a7049a0214038841d1ec21b4c20f8e111c9a41ec9578dbf105a05bc46884590472027a038c14f1ec1010e2d9865904e24a0200ec45308fa017404284ff09ba0b2c0ae86630d62479c7c38fcb0f1e15ac06c801d03a603a41af813500e2080c021409388fa0174042821509ba53b49c44029805239a202fd0631ea64182014c0151d02006474480d7005203ac6798e8f00f2017c050810d012602fca4440a1810a11f403c80c708c2024c2c080bf017a051405040bd889a1e5405e4093890a021423e80c7012603342ce80c30215024e23e808501c244849b680931fca3f2c16c94bc818f113426184bd254e07c498585d30a661a22049d1211fce4db202fc47d00ba021401f84c521724cb42f285d303e2031c016809300bd03ae014844d08fa02142a784ff261633cc74782cb0cc64a9c0758b3f247a069c0df81b901b21efc9c493970b02038420e84611bee41ec25a40e1a32a424c24588d1105a022c0b881732372523c07040d989fe0362075c47d010a13fc985805d1f961ac41fc84dd027e232206cc4dd0ad607c43c78542805302140148e8e81af0c4467940d384e2424a067c44d098a42e4699854a819b1e2405f844d0d1e5254953854b018705c45e840bf8b02078c8d192a71c8d028624280a1024e308205ec5b10a8502d63e5906a8143395c2c38e4e813f3be48a084c9013e452204dc76b0249006600c8c848127477c227847d00ba04440cc40778a324f3a028c6cd00a1018e32f8a2c80a3123c026c8cf004f3ea414193f92469006673480510126029c73480510126005400c801507c6018c03b804d0126005434a8513090a3a3c0ac80270372034c70888d1105a215499082351991009e23e805d010a3f2c147802680ef00541f18063002a024c026847d010a3a3c2899519019d018e0b18cf2809b013475b8cf2809b005404984610d2a0134747851302b2026c03b819d00c5026e2898159045211f402e808508c21a5405a81a70142034c46888cf105a232c05e84ef01b204b42b084d70f4a0fe42fb80bf005a033404d40bf87aa4e9474940bd9a724c9c6e040b588fa01740428fcb0516026c378931d22420fe437886eb226a128c1629527232a0d740ed868b07aa00b204dc44f00425512026c5130452013424588d1105a04ec67d404d807e11f402e8085089e05641648697009a02d405e81c505aa1174016913501360fe205ac47d00ba02147e5828b08ba00b406391352a8a2c2c1fc404d831201348739245258501360c481b30099006605a8018809b11f402e8f15009a030c9c483f907fa17da05ace5b024233ca04dc613057654e48e64021889e179409c40198a26008400c809b017e034c74783fd2712048c890860b096e02d4251824f245e139205fc1a70a26060c230865f017d034e9728e8c817f233c89d8e10817b0b6409183f90c260aec1e0409b8032144c23e805d010a3f2c40d828f01360ff49c48e8f016b0ff425b85db1896194a04dc31f04f6144c0d281830d2a121403180271dde056c36689f71635009e2279519239a009c358859f07f2137409f820c804f113c165857b239a15f426e91e70f7e04fc3c1868a8033144c0d280191d1e42542ed801301cd00662898183034a121401381b9036e08a42cb80a11612026c747847d010a144c227801702da473400980cd0cca479c92183e109621c6c9d392510031026e4cb81b70372118434a84ed0a1e1f145a3869f0d464a7a00bc3210eb2005a013c5130306069423e805d010a11842428fcb10360a3c14e80630a16435c98b8013004e0c1c7c491ad06421d6453791cd0b02167c7778807091602f44688201105a21d40458b231a11))) (q (q (ReplayFast.packedGroup 6 0x3cc01491f1233e0144026801880a30004a8984b123e235bc0bf901102f635e46aa80531c210066000919f00320142029c5e11a0901460318e4e8053012400080a9003e03cc0028d731d42037401480511d4d00a600080a91ae65214014404d8d9a018c7644049800202b469f801f000202b484380a901e6001467d8cf7197e47c40288cf8807301b472a401f9d2200040548461003e00bc01c8d6d0077018c726402f85fe000200fc01f004d00a60318e52803f00041ff805708f20fcc26e90bb000a3a3c00f9513089e03548eb84e7226e0b2c708942502f642f4078898c804f00040568cf280370b441534005800a3a6c0028001015a00bc67a883d1ad90016000802f0036001401d9485004e3aa43698028807703cc00083ff00ae009c6ba8ea31caa160c27792e704ee02cc415860504a61b4c7548251217a00f42d992e7106621e4850882b04ee19640e789ad2652497434082810135009e00080ad19f90016017801b000a009c01d8583107a35ba01dc001290a09c402440278002006c01780ad01e6421c9e288cf19ee009c65f4005805e00ec00d802f000a19b4000804b0092160c7278d6f0322453a025c0ad03e50016364800100ae0ffc12880ad217a33dc8438cbf19d200f427793cf0b662344467900121163ea400280bb25ba4da4a8f8cfe8093000402b83ff006a40042d99137085210c485d807b07e500f602b83ff22b1006e7488eb7003500ee41e8d6a807300041ff805708f20fcc27090bb006a090c90f80370b4a178c9f3861304020b440a180f5042e10c48b4403787fe015c23c83f309ba00d49e681e9040603d42f8401b8002006c679402f81520002014c0771d45006e1ff805708f20fcc26e90bb10fa4e8438b9425099e42f4078909e803301349e7401380ce40b4077400180023212008c50503160552006c067124203ba004c0ed00cd000600480a70012000400c800d002633cc24283c700223a4c242800300361184086401b8f1236ec10f4013802a121400183c70036024ca47801319e63d3472d8e4b24c220b44688e93155a3a42009c09308a6021424084ff02ba0b2c2dc93ab158e23248e084dd00b214e43f0400d820a0062004cd6b001a3a04000801900124afc009803927e24fbc708802f1c2212140018047076e3704abf8dc680274afc0148037002605f45cf88b10b02234c9ba403780aa3844017ce8b02ea396a014c485000636d401e8dc680130034740800100120062009c4550a0a063c9f7801302d2494c0d385490b024a72004c009008e118c22a83b71d1e3a4400a8fd91d163a3432c88cd1c2214140c793ef23f6004c0078e4b02d205b406f93bf071e4324202400d9ad6121400c8001001a000c7488071023201ac41c8fa9115e233c74683cb26ea2ab42ee84b10b02391c749400d9d0200247488e8f00024afc00c802900724fbc0ee84631fb2011c708800d104a20e4901934d2162159c9b4400d88c63f6402383b7115e0f342d98dbd01723a340068245293d00a62318029115a22c47d488d3216212340d386d511563a4a014cfd11c9500260b58e8e800300040538d6b090a00240018e8f00323a24231800900023f640178e8d002a00a4114937511a222bc79c83ca8053181c2318f3907964c8c45786d500523a4c14e8f9a805f00bc23181cc805f00dc017804704524dd494e88d111a6400c187402f805e118c1db8e1109ea01a492e8e5b115a050201bc03b08c63f6402480371c9d01262e3944d1d1500ee0178463076e392c7e88053115900de11293d2805f118c95e81a7106e42c4094883924d61b1a004cd6b005e000400c804700b6002475181ad27a6384446888d3115e209c8ce80371b8d002600481510095002600c861b009200246de804708c60edc25c932300763a2a004d52d11e638440d680091dd900de01b90d08093012475093d30182089202dce9100320004017805b00f2017c02e807f233a0524456407f8232370a02ec3b700ba0f2c1e684b10b66531c0c088f31c2204640048e6080bf091403f8e8f222a4eac8fe836500bd01fe12283b700ba0f2c1e684b10b662b848e082b91d1e115c8f28059002901e600c8071807a392a02ec04708c622b44588fa911a642c49b49191034e1a6495e82231119016e748804988c60edc364939304764c8ca1f88d10a36422c024952e805f35b402d8e9b005e08a40a8848a80b70064000802f00b6365c7b2815f0d9a3d8202dc05d00b6091416f83c71ec6115c8fe91150bba4eac8bc87152382479c03880591e6101c607b84cc80b7365c7628f65007b011c02d402f88c611846d0400180321214000800302090076277802e80033a0400e801919e63a248d58e8f00fe00f46fb8015000201c40b894931d523a8c94993d31caa502c4684071811620b446893d31d4500068d58df7078e12143ba85f700024f6403c4001a35637dc213882f11620f342d9800122de3aa48c08e548003109c41788b1079a20ac7d3883310f2524c0008e111cca0c2c13690f08003109c41688d1105e209c4158fa7091a3aa47088e650002454201ec07f08c200f404b804b00e22342025d2e5009501c61db94e6807b00548d583c7090a1dd40388083007a4f646de407f80fe3a4203cd49300f101fe230801500fe020c04b837b013e047c05182691c9d027e0c281711b6e) (ReplayFast.packedGroup 6 0x42847d4882700861d7c00d803b1d16163446384ff2452437c1e988da8037111c23a80870036141486f8dbd0b2614bc74994190da21f7c72d40438cb201a201ec1cf24ba203c1769328806f00cc330802a8007000c734403199623da471a80a51ec1000e0358003006e00f40169411006100f6aba806a806f000c03580630266010c04a804b2aea014c72d940f006348042d98032800701ac03181330006013c0188e8f0cc232147458e89008e052c7088087006e016c74693b5007a392a018c06b009e018c0998043012a012c7478095061e321474580470061013e031804e80d7018c009c0130265013e05881328007013c74780031ced00c6236803b242e20e4a07882d115e396c3ca80308007000c734404b810e11d402584490a0a19840ae404f809e01b2032c0b11909013641f804c8007000c23a866100d501361db914c808739a46de8065009a01b4016817300061984021814c809b36f4036814d009a01b402380650006112c23a866100aa05cc045882b1f523e9c04a830f00764304719406d80ca33cc057800280d7121c45691cf0065010e04493fb2846066c021404d990a0134032c0651cd101a6072901280cb3a3c031c9490029003e303800e80bf4e8c7f193b680bb196413887650da242ca02dc4750c0e10041f886bb2696466202cc76d01ca42da02bd391232d0156043850502b9014e2259258809b02c4001400d894a003201fc7b507024bba010c03f089e11c41fd941f07ba1304010400da74e01d4267400980120032025c04d089211d4043850503160314855922d2496076418d94311da6012c07f94a90b260d6a026c58d089211d4043804c80a316fc1359014809b08e4025c505010e3b4c9b040358f62164440440118892004200dc44706ad002601a809d00360022024c03f25ed010e25886de808309142ee91152756112c672918b2aba126a004c3fb088e461400483dc807b143428793d1258500ee2368098800f05e4003400f87f6003a013c027022500e601392f0806f009c8fc4033a84e000a017c739000500b601382588057113c1ce40298bca132467740278896000a007c47107ea4f940079184804711c41fd90fd008200ac8c285d70946139416c86132695006e2038449159a04c2000c0011ea100660008f00802f000475f4015800a004e0578cf2801b4f8c22490bf22d25084a1285a50036533a004d4330101001673d8001800200140548d6a800b001424280cb0031001600b8027012a019c0118027002e022423180950d9a4b94004932311a212c4457800d00e63ce4002818528e6396a002c027004600640028001022a39fc72e400d8046000412180190066009c00b942d0b6608140eb809525ca23442428453001a004c3c787890b3a3d74490400d802a000427f801908a6008c1218027002e0254a168013001a16cc29c91c100b22322011c0271c96121400c8003003f2ae47484019803e55d400080ad003234f200fc019000a3c4200cc0271292005e7348005800a04dc00b8029000202a40028019261a35c200cc0010152040c00bc029002e009c0008485000a000c00c85130046090c00a83ff00ae4c3423d90af299e42ec01b85b30bd63fa4138801f0b3e144c0448eab25fe16248a18bc52306041c6d7401f8c1a12141d7801f2ab5008e00c802705be00a40008485000a000c01a8065002a0ffc02b930d08f642bc76490bb04ee4b9c3069241066e20cc0b08879086200b415684ab22c609ec65a83ff261a0e4c02b802f215d006601480170002001400c824300724c34a6780231d2d007e35b880b003e02da01cc0010032090c01382df08c600a400b865904e200e479e81092a96556a01cc00105be00a47338f34803300a40008485000a000c00a930d003100be49a84e48053000401483ff00ae1b4c013802f0486487c01c8513008600de01b803c80730004002801700520ffc02b802f243e3a24011c05707fe42bc08d847b21761834226923f225e45a40a1921300464fca017c0270da619649848e4a805300a400080a9020500a608e8026802f005c00a8001000a4c3474640178da6005c01385a91cb5005e0148005002a000402b83ff261a00bc90f80171ec100be0008485000a000c00a930d0052006600c8e968053000400a805707fe0014014921f1d12005e02b83ff215e046c23d90bb0c1a113491f844114aa44bc8b48143026a484c80382cf210a19a43db80170afa14e43ae4029804e0004002930d090a000c00c86d31eaa393200fc78709ba165a002ce9105be007c00a8001000a11348b492a7097a47243be868e80370ffc01a802900363b3c08d82d10c26032200dc05707ee0fcc7f284390035007e00f8f37003e00040568d25000202a409e401f80020014226803507fe015c91f9169284202b401780190486487c014801f2a8e0802017c00101521184733802f1ae6394c0318cfa805f00042268e67284216cc054802f0d8a20f46b2402f8d92195c0008e67089a50842d980a9197e33a432880011cce012a014d3e724ee174200fc01f087211e480385d127e60a9a00fc05707e64f9c9f98ece80331134a10907d01c64a0a002c015000202a400f80f3000a00640148e991ada3a6c8cf803a805300bc00cc01f000202a40028485009200640978ead1d46467c2c180388033012400080a9003e)) (q (ReplayFast.packedGroup 5 0x11bc004801507f600847648ebd004f51e421188c1105220fc7d740218e66001a00ac007001e429400f8017002a00840038e4b1d1a4d1c73b4015800e1ccc02380151d89007e1bf800e801b0034003801f004e00ac32487331cfe3da4763811f1dd900ae7af846f0aae38ca013c00d076e011c003802b004e55fc718402b803e00340038025004f11bc32f804d2319009632487331cfe3d84762811f1dd5007e01e8006802705947b5400f801236f2006c0091b7a003472d80452ae9003673f80079d22002c747802b000611d401b80950056000c00392a50cc211d4223830f038644e4725800d23ee00e40198599007e0fec017400da822022472d81a104e62b6a004c00900363214007800b001a3a3c002801300060fec8df8e4a801f004c00180570006002c06d8f70801b0774023800b004a3a3c0018013000a111c1fd800d2516186c02f80890036007c03080d1005a05cc0ce806f1cb63ff412a829f004e0bd4a2e400d800a006c009800307f6007c223800b01a2003c74791bf005e19847258c850b32011c8fb800d1cb600c4012c03b056d007e46380068013002400f8e4a801300247468e91004a00f60b28e8e804b0014009840100810026009800500123a4472581651d1e3b64734864900c9002630d8013000a03440ee804f007a3214012800901a900f67488e69050600f2027c7331d21004e0278e911cee010c02880050016000c7479139165a004a028c04f0886014402a800b1d1e015e9528e8c80ab013c7484051800639ca027c04f1d1a010c3548e76809f010c02787331c95013e30d8005271a02540338e688097101c73440438036321201ec26910e500ee41788271f9d00060b280008057002c09940178e66005a006c44b010e11d4001866102ba00ac0069144806b0594788401388ea198468f4007802600d40058133000602c42238475012a00ec3308dff00aa396c187940f007a09b40488833105621e47d48fa7016a001c719403d995e31e464980568077002c74740138016004a01ac00b0396000a00acec702963872005c00b002a19b4424801b011a20cc432803b006a321201dc0150016006c3368849011a20ac41988790006036c642803b1cee19640e78265008e3ea41dc846924b6203c92e81a702a600f4708403b8016392a01ace4b00a23a3200dc0b10009002e00280150036000c058938d04e219647468c851d12011c046805d106620ac4178e93214221e4413804300b21d7ca6f87630ed60ebc00580351d15002e7d4804721b6052c835800b077a0eec0d7837704c9006e00a8005000602c49c6847504e219647468c85008e0234419882b105e) (q (ReplayFast.packedGroup 3 0x39a43248e8c8003002c00380430002112c0018e310e66009476281111e15002e005804300063eac990400b9d12000600d8c85001620e4416801b0002001c0048dbd08e6014c72d8011281e023a005d18d0005001e01e80039d22002c7478e9100064a9474691390036321443b8e4a800332140009533000d000600a80070026001c00680150002003c023846f0012005c01a9417285e05947b880271e6d005e00a8007001a00d4003801500021a54424938d004605947b18f71003a3cda00ac007001a003c00a8017005201248ef807d09820df200bc0190e663aec0258040802b00540068e68802b001c00f8017008e) (ReplayFast.packedGroup 1 0x140558d6b000202bc002400199e600140048dbd0002001c021800308de0a0c399918d0dd220e4136882d1cb6109c7258373228e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31512 : (runProg 6 (evenMask 217) (s31512,get4 s31512 0) p31512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h2 h8 h16 h21 h24 h36 h38 h44 h72 h80 h85 h86 h88 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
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
  have u25 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u89 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u59 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u123 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31512 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3306,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z930 u86 86),(R Z4364 u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1850,Z5737,Z1850,Z1850⟩,⟨(R Z2618 u59 59),Z7283,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨Z191,Z3564,Z191,Z191⟩,⟨(R u21 Z1162 21),Z4644,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1999 101),(R (R Z6784 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2778 u38 38),(R (R Z7464 u16 16) u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z509,Z3763,Z509,Z509⟩,⟨(R u91 Z1429 91),(R (R Z5098 u86 86) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2307 101),Z6948,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),(R (R Z7741 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z689,(R Z4132 u86 86),Z689,Z689⟩,⟨(R u27 Z1571 27),(R Z5377 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,Z7118,Z2435,Z2435⟩,Z3194⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3341,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1882 37),(R (R Z5779 u36 36) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2651,Z7317,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z334 72),Z3613,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),(R Z4696 u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R u57 Z2083 57),Z6843,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2819,(R (R Z7480 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z555 91),Z3823,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z5138 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2342,Z6999,Z2342,Z2342⟩,⟨Z3070,Z7764,Z3070,Z3070⟩⟩,⟨⟨(R Z721 u80 80),Z4180,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R Z5433 u36 36) u86 86),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u57 Z2490 57),Z7161,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3403,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1026 88),Z4526,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1902 101),Z5845,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2687,Z7394,Z2687,Z2687⟩⟩,⟨⟨(R Z429 u25 25),Z3651,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1357 u89 89),Z4910,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2152,Z6891,Z2152,Z2152⟩,⟨(R Z2856 u120 120),Z7540,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3861,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1512,(R Z5174 u120 120),Z1512,Z1512⟩,⟨Z2374,(R (R Z7021 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u57 Z3106 57),Z7787,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4252,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5474 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2557,(R (R Z7197 u16 16) u80 80),Z2557,Z2557⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4570 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1961 37),(R (R Z6733 u16 16) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2729 101),(R (R Z7440 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z480 u2 2),Z3718,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u27 Z1396 27),Z5072,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2214,Z6922,Z2214,Z2214⟩,⟨(R u57 Z2924 57),(R (R Z7698 u44 44) u108 108),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z647,Z4060,Z647,Z647⟩,⟨Z1539,(R Z5258 u36 36),Z1539,Z1539⟩,⟨Z2406,Z7062,Z2406,Z2406⟩,⟨Z3160,(R (R Z7819 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨Z887,(R Z4320 u86 86),Z887,Z887⟩,⟨Z1763,Z5636,Z1763,Z1763⟩,⟨Z2582,(R (R Z7258 u44 44) u108 108),Z2582,Z2582⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3314 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z934 u86 86),(R Z4384 u36 36),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1857,(R Z5758 u36 36),Z1857,Z1857⟩,⟨Z2627,(R (R Z7293 u16 16) u80 80),Z2627,Z2627⟩⟩,⟨⟨Z247,Z3570,Z247,Z247⟩,⟨(R Z1173 u24 24),(R Z4659 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z6788 u16 16) u80 80),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R Z2800 u120 120),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3783,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1449 21),Z5108,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z2316 101),Z6956,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),Z7747,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z703,Z4146,Z703,Z703⟩,⟨(R u91 Z1585 91),Z5383,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2449,Z7129,Z2449,Z2449⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R Z4474 u36 36),Z992,Z992⟩,⟨(R u101 Z1889 101),(R Z5786 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2658,Z7356,Z2658,Z2658⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3619,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1329 u25 25),(R Z4710 u120 120),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u121 Z2102 121),(R (R Z6856 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2829,(R (R Z7484 u16 16) u80 80),Z2829,Z2829⟩⟩,⟨⟨Z565,Z3829,Z565,Z565⟩,⟨Z1500,(R Z5150 u36 36),Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z7005,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3076 u44 44) u59 59),Z7771,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z738,Z4188,Z738,Z738⟩,⟨(R u88 Z1641 88),(R Z5452 u86 86),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u121 Z2523 121),(R (R Z7173 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1030,(R Z4538 u120 120),Z1030,Z1030⟩,⟨(R u101 Z1933 101),Z5850,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R Z2694 u120 120),(R (R Z7403 u16 16) u80 80),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3666,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1371 27),Z4945,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2163,(R (R Z6902 u16 16) u80 80),Z2163,Z2163⟩,⟨Z2862,(R (R Z7548 u44 44) u108 108),Z2862,Z2862⟩⟩,⟨⟨Z618,Z3866,Z618,Z618⟩,⟨Z1517,(R Z5179 u120 120),Z1517,Z1517⟩,⟨Z2379,Z7026,Z2379,Z2379⟩,⟨(R u57 Z3124 57),Z7793,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4272,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5568 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2561,(R (R Z7201 u16 16) u80 80),Z2561,Z2561⟩,Z3265⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3508,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1101 21),(R Z4578 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1971 37),Z6743,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2740 101),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z492,Z3724,Z492,Z492⟩,⟨(R u27 Z1400 27),Z5081,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6932 u16 16) u80 80),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2932 121),(R (R Z7705 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z4080,Z666,Z666⟩,⟨(R Z1548 u86 86),Z5293,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2414,(R (R Z7072 u16 16) u80 80),Z2414,Z2414⟩,⟨Z3174,(R (R Z7823 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z901,(R Z4328 u86 86),Z901,Z901⟩,⟨Z1799,(R Z5671 u36 36),Z1799,Z1799⟩,⟨Z2586,Z7267,Z2586,Z2586⟩,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),Z4416,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1866 u108 108),(R (R Z5770 u36 36) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2641 u123 123),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3578,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u88 Z1183 88),Z4668,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6792 u16 16) u80 80),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2804 u86 86),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u27 Z528 27),Z3789,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 Z1462 21),Z5120,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2325,Z6988,Z2325,Z2325⟩,⟨(R u121 Z2977 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,Z4156,Z707,Z707⟩,⟨(R u91 Z1592 91),Z5403,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2469,Z7133,Z2469,Z2469⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1011 u24 24),(R Z4498 u120 120),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1893 101),Z5797,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2670 u36 36),(R (R Z7377 u44 44) u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3635,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1347,(R Z4718 u120 120),Z1347,Z1347⟩,⟨Z2117,(R (R Z6865 u44 44) u108 108),Z2117,Z2117⟩,⟨Z2845,(R (R Z7488 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3837,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1504,(R Z5155 u36 36),Z1504,Z1504⟩,⟨Z2358,Z7011,Z2358,Z2358⟩,⟨Z3093,(R (R Z7776 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z747 u16 16),Z4210,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u88 Z1650 88),(R (R Z5466 u36 36) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2537,Z7182,Z2537,Z2537⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3439,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1034 88),Z4546,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u101 Z1938 101),(R Z5857 u120 120),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2698 u120 120),(R (R Z7407 u16 16) u80 80),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,⟨(R u91 Z1380 91),Z4990,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2167 u108 108),Z6909,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2870,Z7552,Z2870,Z2870⟩⟩,⟨⟨Z634,Z3879,Z634,Z634⟩,⟨Z1526,Z5184,Z1526,Z1526⟩,⟨Z2383,Z7031,Z2383,Z2383⟩,⟨(R u121 Z3138 121),(R (R Z7800 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4284,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1750,Z5599,Z1750,Z1750⟩,⟨Z2571,Z7239,Z2571,Z2571⟩,Z3269⟩⟩,⟨⟨⟨Z175,Z3514,Z175,Z175⟩,⟨(R u21 Z1105 21),(R Z4588 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1985 101),Z6759,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2755,(R (R Z7450 u16 16) u80 80),Z2755,Z2755⟩⟩,⟨⟨Z498,Z3745,Z498,Z498⟩,⟨(R u27 Z1404 27),Z5085,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2281 37),(R (R Z6938 u16 16) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2942 121),(R (R Z7716 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,⟨(R u27 Z1554 27),Z5341,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2420,(R (R Z7078 u16 16) u80 80),Z2420,Z2420⟩,⟨Z3180,(R (R Z7827 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R Z908 u2 2),(R Z4344 u86 86),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1812,(R Z5708 u36 36),Z1812,Z1812⟩,⟨Z2590,(R (R Z7273 u44 44) u108 108),Z2590,Z2590⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4436,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1870 u108 108),(R Z5774 u36 36),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2646 u123 123),(R (R Z7305 u16 16) u80 80),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3595,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u88 Z1232 88),(R Z4680 u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u72 Z2055 72),Z6830,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2810,(R (R Z7476 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u91 Z546 91),Z3811,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1477,Z5131,Z1477,Z1477⟩,⟨Z2333,Z6995,Z2333,Z2333⟩,⟨(R u121 Z2981 121),Z7755,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z717,Z4168,Z717,Z717⟩,⟨(R (R Z1627 u16 16) u24 24),Z5409,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7153 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3384,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z4512,Z1018,Z1018⟩,⟨(R u101 Z1897 101),Z5805,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2677,(R (R Z7381 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z411 1),Z3642,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1353,Z4726,Z1353,Z1353⟩,⟨Z2135,Z6874,Z2135,Z2135⟩,⟨Z2852,Z7519,Z2852,Z2852⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3854,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1508,Z5163,Z1508,Z1508⟩,⟨Z2367,(R (R Z7017 u44 44) u108 108),Z2367,Z2367⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7780 u44 44) u108 108),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z765,(R Z4238 u120 120),Z765,Z765⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5470 u36 36) u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2551,(R (R Z7192 u16 16) u80 80),Z2551,Z2551⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3447,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1044 21),(R Z4556 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,Z6721,Z1957,Z1957⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7434 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z471,Z3696,Z471,Z471⟩,⟨(R u91 Z1390 91),(R Z5038 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2193 u44 44) u59 59),Z6915,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R Z2881 u24 24),Z7561,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z642 u5 5),Z3884,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1532,Z5190,Z1532,Z1532⟩,⟨Z2395,Z7042,Z2395,Z2395⟩,⟨(R u121 Z3149 121),Z7806,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4304,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1759,(R Z5612 u36 36),Z1759,Z1759⟩,⟨Z2578,(R (R Z7250 u44 44) u108 108),Z2578,Z2578⟩,Z3273⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3524,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1115,Z4616,Z1115,Z1115⟩,⟨(R u101 Z1995 101),(R (R Z6772 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2771,(R (R Z7457 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨Z505,Z3750,Z505,Z505⟩,⟨(R u91 Z1424 91),(R Z5091 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2294 37),(R (R Z6942 u16 16) u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2948 57),Z7727,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z679,Z4124,Z679,Z679⟩,⟨(R u27 Z1564 27),Z5366,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,Z7084,Z2429,Z2429⟩,⟨Z3187,Z7833,Z3187,Z3187⟩⟩,⟨⟨Z923,(R (R Z4356 u86 86) u120 120),Z923,Z923⟩,⟨Z1817,Z5733,Z1817,Z1817⟩,⟨Z2594,(R (R Z7277 u44 44) u108 108),Z2594,Z2594⟩,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3309,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z931 u86 86),(R Z4366 u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1851,Z5751,Z1851,Z1851⟩,⟨Z2621,Z7289,Z2621,Z2621⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3566,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1164 21),Z4648,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2000 101),(R (R Z6785 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2779 u38 38),(R (R Z7465 u16 16) u80 80),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z510,Z3775,Z510,Z510⟩,⟨(R u91 Z1430 91),(R Z5099 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2310 101),Z6949,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),Z7742,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z690,Z4136,Z690,Z690⟩,⟨(R u27 Z1572 27),(R (R Z5378 u36 36) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,Z7119,Z2437,Z2437⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4464,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1883 37),(R Z5780 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2652,Z7344,Z2652,Z2652⟩⟩,⟨⟨Z352,Z3614,Z352,Z352⟩,⟨Z1307,Z4700,Z1307,Z1307⟩,⟨(R u121 Z2093 121),Z6844,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2821,(R (R Z7481 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z557 91),Z3824,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1496 u89 89),Z5139,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2345,Z7000,Z2345,Z2345⟩,⟨(R (R Z3073 u44 44) u59 59),Z7765,(R (R Z3073 u44 44) u59 59),(R (R Z3073 u44 44) u59 59)⟩⟩,⟨⟨Z722,Z4182,Z722,Z722⟩,⟨(R (R Z1632 u16 16) u24 24),(R Z5441 u86 86),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u57 Z2499 57),Z7163,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3211⟩⟩,⟨⟨⟨Z87,Z3415,Z87,Z87⟩,⟨(R u88 Z1027 88),Z4528,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z1903 101),(R Z5847 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2688,(R (R Z7400 u16 16) u80 80),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z434 65),Z3661,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1358 u89 89),(R Z4911 u36 36),(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2160,(R (R Z6894 u44 44) u108 108),Z2160,Z2160⟩,⟨(R Z2857 u120 120),Z7543,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3862,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1513,Z5175,Z1513,Z1513⟩,⟨Z2376,Z7022,Z2376,Z2376⟩,⟨(R u57 Z3111 57),Z7789,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4254 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5479 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2558,(R (R Z7198 u16 16) u80 80),Z2558,Z2558⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z139,Z3491,Z139,Z139⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4572 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1962 37),Z6737,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2732 101),(R (R Z7441 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z484 u2 2),Z3719,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u27 Z1397 27),(R Z5073 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6925 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2926 57),Z7699,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z656,(R Z4062 u86 86),Z656,Z656⟩,⟨Z1542,(R Z5270 u36 36),Z1542,Z1542⟩,⟨Z2407,Z7063,Z2407,Z2407⟩,⟨Z3166,(R (R Z7820 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z894,(R Z4322 u86 86),Z894,Z894⟩,⟨Z1765,Z5661,Z1765,Z1765⟩,⟨Z2583,Z7261,Z2583,Z2583⟩,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3315 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z935 u86 86),Z4400,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1860,(R Z5760 u36 36),Z1860,Z1860⟩,⟨Z2630,(R (R Z7296 u16 16) u80 80),Z2630,Z2630⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3572,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1180 88),(R Z4660 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6789 u16 16) u80 80),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u27 Z520 27),Z3784,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u21 Z1455 21),Z5115,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2317 101),Z6983,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),(R (R Z7748 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z704,Z4148,Z704,Z704⟩,⟨(R u91 Z1586 91),Z5388,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7130 u44 44) u108 108),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,(R Z4476 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1890 101),(R Z5787 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2660,(R (R Z7363 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3620,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R Z1330 u25 25),(R Z4712 u120 120),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u121 Z2106 121),Z6857,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2830,(R (R Z7485 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z567,Z3830,Z567,Z567⟩,⟨Z1501,(R Z5151 u36 36),Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z7008,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R (R Z3077 u44 44) u59 59),Z7772,(R (R Z3077 u44 44) u59 59),(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨Z739,Z4192,Z739,Z739⟩,⟨(R u88 Z1643 88),(R (R Z5454 u36 36) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2525 121),Z7177,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,(R Z4540 u120 120),Z1031,Z1031⟩,⟨(R u101 Z1934 101),Z5851,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R Z2695 u120 120),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3668,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1372 27),Z4980,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2164 u108 108),Z6906,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2864,(R (R Z7549 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z621,Z3868,Z621,Z621⟩,⟨Z1518,Z5180,Z1518,Z1518⟩,⟨Z2380,Z7027,Z2380,Z2380⟩,⟨(R u121 Z3132 121),(R (R Z7797 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z776,(R Z4274 u36 36),Z776,Z776⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5587,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2563,Z7204,Z2563,Z2563⟩,Z3266⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3509,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1102 21),(R Z4580 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1972 37),(R (R Z6749 u16 16) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2748 u85 85),(R (R Z7447 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z495,Z3741,Z495,Z495⟩,⟨(R u27 Z1401 27),Z5082,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2222 u123 123),(R (R Z6935 u16 16) u80 80),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2933 121),(R (R Z7712 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,(R Z4084 u36 36),Z668,Z668⟩,⟨(R Z1550 u86 86),(R Z5294 u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2415,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z2415,Z2415⟩,⟨Z3175,(R (R Z7824 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z904 u2 2),(R (R Z4332 u36 36) u86 86),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1801,(R Z5689 u120 120),Z1801,Z1801⟩,⟨Z2587,Z7268,Z2587,Z2587⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4424,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1867,(R Z5771 u36 36),Z1867,Z1867⟩,⟨(R Z2642 u123 123),(R (R Z7301 u16 16) u80 80),(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R Z298 u86 86),Z3579,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 Z1184 88),Z4670,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2042,Z6795,Z2042,Z2042⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3792,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 Z1467 21),Z5125,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2329,Z6992,Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z714,Z4160,Z714,Z714⟩,⟨(R u91 Z1597 91),(R Z5404 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2475,(R (R Z7138 u44 44) u108 108),Z2475,Z2475⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1014 u24 24),(R Z4500 u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1894 101),(R Z5798 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2671 u36 36),(R (R Z7378 u44 44) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3637,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1350,(R Z4720 u120 120),Z1350,Z1350⟩,⟨Z2122,(R (R Z6867 u44 44) u108 108),Z2122,Z2122⟩,⟨Z2847,Z7512,Z2847,Z2847⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3839,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1505,(R Z5156 u36 36),Z1505,Z1505⟩,⟨Z2361,Z7013,Z2361,Z2361⟩,⟨Z3096,(R (R Z7777 u44 44) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z761,(R Z4216 u36 36),Z761,Z761⟩,⟨(R Z1655 u80 80),(R (R Z5467 u36 36) u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2541,Z7187,Z2541,Z2541⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3441,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,Z4548,Z1035,Z1035⟩,⟨(R u101 Z1939 101),(R Z5863 u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2699 u120 120),(R (R Z7408 u16 16) u80 80),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z460,Z3691,Z460,Z460⟩,⟨(R u91 Z1381 91),Z5003,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2168,(R (R Z6910 u44 44) u108 108),Z2168,Z2168⟩,⟨Z2871,Z7554,Z2871,Z2871⟩⟩,⟨⟨Z637,Z3880,Z637,Z637⟩,⟨Z1527,(R Z5187 u120 120),Z1527,Z1527⟩,⟨Z2388,Z7033,Z2388,Z2388⟩,⟨(R u121 Z3142 121),(R (R Z7801 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4292,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1752,Z5606,Z1752,Z1752⟩,⟨Z2573,Z7242,Z2573,Z2573⟩,Z3270⟩⟩,⟨⟨⟨Z176,Z3517,Z176,Z176⟩,⟨Z1112,Z4596,Z1112,Z1112⟩,⟨(R u101 Z1986 101),Z6760,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2764,(R (R Z7451 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z499,Z3746,Z499,Z499⟩,⟨(R u91 Z1421 91),Z5086,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2284 37),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7717 u44 44) u108 108),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z676,(R Z4108 u120 120),Z676,Z676⟩,⟨(R u27 Z1558 27),(R Z5342 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2421,(R (R Z7079 u16 16) u80 80),Z2421,Z2421⟩,⟨Z3182,(R (R Z7829 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z911,(R Z4346 u86 86),Z911,Z911⟩,⟨Z1813,(R Z5710 u36 36),Z1813,Z1813⟩,⟨Z2591,(R (R Z7274 u44 44) u108 108),Z2591,Z2591⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4444,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1878 37),(R (R Z5775 u36 36) u120 120),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2647,(R (R Z7306 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3596,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4684,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R Z2058 u120 120),Z6840,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2811,(R (R Z7477 u16 16) u80 80),Z2811,Z2811⟩⟩,⟨⟨(R u91 Z548 91),Z3813,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1483,(R Z5134 u120 120),Z1483,Z1483⟩,⟨Z2335,Z6996,Z2335,Z2335⟩,⟨(R u121 Z2982 121),Z7758,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4174 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1628 u24 24),(R Z5412 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2485 u80 80),(R (R Z7154 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3385,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,(R Z4516 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1898 101),(R Z5819 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2681,(R (R Z7382 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z415 1),Z3644,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1354 u89 89),Z4728,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2140 u44 44),Z6877,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2853 u120 120),(R (R Z7524 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z593,Z3858,Z593,Z593⟩,⟨Z1509,Z5165,Z1509,Z1509⟩,⟨Z2368,(R (R Z7018 u44 44) u108 108),Z2368,Z2368⟩,⟨(R (R Z3102 u108 108) u123 123),(R (R Z7781 u44 44) u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z766,(R Z4240 u120 120),Z766,Z766⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5471 u36 36) u86 86),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2552,(R (R Z7194 u16 16) u80 80),Z2552,Z2552⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1046 21),(R Z4560 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1958,(R (R Z6724 u44 44) u108 108),Z1958,Z1958⟩,⟨(R u37 Z2712 37),(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5058 u86 86),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2194 u44 44) u59 59),Z6916,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R Z2884 u24 24),Z7688,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z643 u5 5),Z3885,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1533,Z5191,Z1533,Z1533⟩,⟨Z2401,(R (R Z7046 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u121 Z3150 121),Z7807,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4308,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1760,(R Z5616 u36 36),Z1760,Z1760⟩,⟨Z2579,Z7251,Z2579,Z2579⟩,Z3274⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3525,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1148,Z4624,Z1148,Z1148⟩,⟨(R u101 Z1996 101),(R (R Z6779 u16 16) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2774 u38 38),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z506,Z3754,Z506,Z506⟩,⟨(R u91 Z1426 91),(R (R Z5092 u36 36) u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2296 37),(R (R Z6943 u16 16) u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2949 57),(R (R Z7734 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z680,Z4126,Z680,Z680⟩,⟨(R u27 Z1565 27),(R Z5373 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,(R (R Z7088 u44 44) u108 108),Z2430,Z2430⟩,⟨Z3188,Z7849,Z3188,Z3188⟩⟩,⟨⟨Z924,(R Z4358 u86 86),Z924,Z924⟩,⟨Z1845,(R Z5734 u120 120),Z1845,Z1845⟩,⟨Z2600,Z7279,Z2600,Z2600⟩,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3311 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z932 u86 86),(R Z4368 u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1854,(R Z5754 u36 36),Z1854,Z1854⟩,⟨Z2623,Z7290,Z2623,Z2623⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3568,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1167,Z4652,Z1167,Z1167⟩,⟨Z2011,(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),Z2011,Z2011⟩,⟨Z2784,(R (R Z7466 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨Z511,Z3776,Z511,Z511⟩,⟨Z1446,(R Z5100 u86 86),Z1446,Z1446⟩,⟨(R u101 Z2311 101),Z6953,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2954 57),Z7743,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z691,Z4140,Z691,Z691⟩,⟨(R u91 Z1580 91),(R Z5379 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,(R (R Z7121 u44 44) u108 108),Z2438,Z2438⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z4468,Z985,Z985⟩,⟨(R u37 Z1885 37),(R (R Z5783 u36 36) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2654,(R (R Z7346 u44 44) u108 108),Z2654,Z2654⟩⟩,⟨⟨(R u72 Z380 72),Z3615,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1324,Z4704,Z1324,Z1324⟩,⟨(R u121 Z2096 121),Z6847,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R (R Z7482 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z558 91),Z3826,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5141,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2348,(R (R Z7002 u44 44) u108 108),Z2348,Z2348⟩,⟨(R Z3074 u59 59),(R (R Z7769 u44 44) u108 108),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨(R Z723 u80 80),Z4184,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u88 Z1634 88),(R Z5443 u86 86),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u121 Z2516 121),Z7165,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3219⟩⟩,⟨⟨⟨Z88,Z3417,Z88,Z88⟩,⟨(R u88 Z1028 88),Z4532,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u101 Z1904 101),(R Z5848 u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2689,(R (R Z7401 u16 16) u80 80),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z437 65),Z3663,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1363 27),Z4914,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2161,Z6897,Z2161,Z2161⟩,⟨Z2860,(R (R Z7546 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3863,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1514,Z5176,Z1514,Z1514⟩,⟨Z2377,Z7023,Z2377,Z2377⟩,⟨(R u57 Z3112 57),Z7790,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4256 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5492 u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2559,(R (R Z7199 u16 16) u80 80),Z2559,Z2559⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨Z141,Z3495,Z141,Z141⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4574 u36 36) u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z6738,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2734 101),(R (R Z7442 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z486,Z3721,Z486,Z486⟩,⟨(R u27 Z1398 27),(R Z5078 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2219 u108 108) u123 123),Z6926,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7701,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z660,(R Z4064 u86 86),Z660,Z660⟩,⟨Z1545,(R (R Z5273 u36 36) u120 120),Z1545,Z1545⟩,⟨Z2409,(R (R Z7068 u16 16) u80 80),Z2409,Z2409⟩,⟨Z3172,(R (R Z7821 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z896,(R Z4324 u86 86),Z896,Z896⟩,⟨(R Z1787 u36 36),(R Z5665 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2584,Z7264,Z2584,Z2584⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z3316 u120 120),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z936,(R Z4408 u120 120),Z936,Z936⟩,⟨Z1863,(R Z5768 u36 36),Z1863,Z1863⟩,⟨Z2632,(R (R Z7297 u16 16) u80 80),Z2632,Z2632⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3574,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1181 88),Z4662,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R Z6790 u16 16) u80 80),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2802 u86 86) u120 120),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3786,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1456 21),Z5116,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z2320 101),(R (R Z6985 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),(R (R Z7749 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z705,(R Z4150 u36 36),Z705,Z705⟩,⟨(R u91 Z1590 91),(R Z5399 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2463,Z7131,Z2463,Z2463⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z4492,Z1005,Z1005⟩,⟨(R u101 Z1891 101),(R Z5788 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2662,Z7366,Z2662,Z2662⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3632,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1331 u25 25),(R Z4714 u120 120),(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u121 Z2109 121),(R (R Z6863 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2831,(R (R Z7486 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,⟨Z1502,(R (R Z5153 u36 36) u120 120),Z1502,Z1502⟩,⟨(R Z2354 u38 38),(R (R Z7009 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3089,Z7774,Z3089,Z3089⟩⟩,⟨⟨Z742,(R Z4194 u86 86),Z742,Z742⟩,⟨Z1645,(R Z5462 u86 86),Z1645,Z1645⟩,⟨(R u121 Z2529 121),Z7178,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3436,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1032 88),Z4542,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u101 Z1936 101),(R Z5853 u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2696 u120 120),(R (R Z7405 u16 16) u80 80),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3670,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z4981 u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2165 u108 108),Z6907,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z2865,(R (R Z7550 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨Z630,Z3874,Z630,Z630⟩,⟨Z1520,Z5181,Z1520,Z1520⟩,⟨Z2381,Z7028,Z2381,Z2381⟩,⟨(R u121 Z3136 121),(R (R Z7798 u44 44) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z830,(R Z4276 u36 36),Z830,Z830⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),(R Z5594 u120 120),(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2568,(R (R Z7208 u44 44) u108 108),Z2568,Z2568⟩,Z3267⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3510,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u21 Z1103 21),(R Z4584 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1973 37),Z6750,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2753,(R (R Z7448 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z496,Z3742,Z496,Z496⟩,⟨(R u27 Z1402 27),Z5083,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2276,(R (R Z6936 u16 16) u80 80),Z2276,Z2276⟩,⟨(R u121 Z2939 121),(R (R Z7713 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,Z4088,Z669,Z669⟩,⟨(R Z1551 u86 86),(R (R Z5317 u36 36) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2416,(R (R Z7076 u16 16) u80 80),Z2416,Z2416⟩,⟨Z3178,(R (R Z7825 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R Z906 u2 2),(R Z4334 u86 86),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1808,Z5691,Z1808,Z1808⟩,⟨Z2588,Z7271,Z2588,Z2588⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4428,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1868 u108 108),(R Z5772 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2644 u123 123),(R (R Z7303 u16 16) u80 80),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨Z300,Z3591,Z300,Z300⟩,⟨Z1194,Z4672,Z1194,Z1194⟩,⟨(R u72 Z2044 72),Z6800,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2806,(R (R Z7474 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3799,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1470 u25 25),Z5127,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2330,Z6993,Z2330,Z2330⟩,⟨(R u121 Z2979 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z715,Z4162,Z715,Z715⟩,⟨(R u91 Z1598 91),Z5405,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2482 u108 108),Z7141,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1015 u24 24),Z4504,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1895 101),Z5799,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2675,(R (R Z7379 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨Z406,Z3639,Z406,Z406⟩,⟨Z1351,Z4722,Z1351,Z1351⟩,⟨Z2126,(R (R Z6868 u44 44) u108 108),Z2126,Z2126⟩,⟨Z2849,Z7516,Z2849,Z2849⟩⟩,⟨⟨(R Z589 u44 44),Z3840,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1506,Z5158,Z1506,Z1506⟩,⟨Z2362,Z7015,Z2362,Z2362⟩,⟨(R (R Z3099 u108 108) u123 123),(R (R Z7778 u44 44) u108 108),(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z763,Z4224,Z763,Z763⟩,⟨Z1659,(R (R Z5468 u36 36) u86 86),Z1659,Z1659⟩,⟨Z2547,(R (R Z7188 u16 16) u80 80),Z2547,Z2547⟩,Z3247⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3443,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,Z4550,Z1039,Z1039⟩,⟨(R u101 Z1940 101),(R Z5865 u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2700,(R (R Z7409 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨Z463,Z3692,Z463,Z463⟩,⟨(R u91 Z1387 91),(R Z5020 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2169 u108 108),Z6911,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2873,Z7556,Z2873,Z2873⟩⟩,⟨⟨(R Z639 u5 5),Z3881,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1529,(R Z5188 u120 120),Z1529,Z1529⟩,⟨Z2389,(R (R Z7038 u16 16) u80 80),Z2389,Z2389⟩,⟨(R u121 Z3143 121),(R (R Z7802 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4296,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1754,(R Z5608 u36 36),Z1754,Z1754⟩,⟨Z2574,Z7244,Z2574,Z2574⟩,Z3271⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3519,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1113,(R Z4608 u120 120),Z1113,Z1113⟩,⟨(R u101 Z1987 101),Z6763,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2766,(R (R Z7452 u16 16) u80 80),Z2766,Z2766⟩⟩,⟨⟨Z501,Z3747,Z501,Z501⟩,⟨(R u91 Z1422 91),(R Z5089 u86 86),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R (R Z6940 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,Z7719,Z2946,Z2946⟩⟩,⟨⟨Z677,Z4112,Z677,Z677⟩,⟨(R u27 Z1559 27),Z5345,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2424,(R (R Z7080 u16 16) u80 80),Z2424,Z2424⟩,⟨Z3184,(R (R Z7830 u44 44) u108 108),Z3184,Z3184⟩⟩,⟨⟨Z913,(R Z4348 u86 86),Z913,Z913⟩,⟨Z1814,(R (R Z5713 u36 36) u120 120),Z1814,Z1814⟩,⟨Z2592,(R (R Z7275 u44 44) u108 108),Z2592,Z2592⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4448,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R Z5776 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2648,(R (R Z7313 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3602,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4688,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u57 Z2067 57),(R (R Z6841 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2813,(R (R Z7478 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨(R u91 Z550 91),Z3816,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1489,Z5135,Z1489,Z1489⟩,⟨Z2336,Z6997,Z2336,Z2336⟩,⟨Z2998,Z7759,Z2998,Z2998⟩⟩,⟨⟨(R Z719 u80 80),(R Z4176 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1629 u16 16),(R Z5431 u86 86),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7157 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1021 88),Z4520,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1899 101),Z5841,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2682,Z7388,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z417 1),Z3645,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1355 u89 89),Z4730,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2148,Z6880,Z2148,Z2148⟩,⟨(R Z2854 u120 120),(R (R Z7532 u44 44) u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z605,Z3859,Z605,Z605⟩,⟨Z1510,Z5171,Z1510,Z1510⟩,⟨Z2369,(R (R Z7019 u44 44) u108 108),Z2369,Z2369⟩,⟨(R (R Z3103 u108 108) u123 123),Z7783,(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z768,Z4246,Z768,Z768⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5472 u36 36) u86 86),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2553,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z2553,Z2553⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3465,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1051 21),(R Z4564 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1959 37),Z6727,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2714 37),(R (R Z7438 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z475,Z3713,Z475,Z475⟩,⟨Z1394,Z5065,Z1394,Z1394⟩,⟨Z2207,(R (R Z6917 u16 16) u80 80),Z2207,Z2207⟩,⟨(R u57 Z2915 57),(R (R Z7690 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z3915 u86 86),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1536,Z5192,Z1536,Z1536⟩,⟨Z2403,Z7048,Z2403,Z2403⟩,⟨Z3155,Z7810,Z3155,Z3155⟩⟩,⟨⟨Z883,Z4312,Z883,Z883⟩,⟨Z1761,Z5633,Z1761,Z1761⟩,⟨Z2580,Z7253,Z2580,Z2580⟩,Z3275⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3539,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u21 Z1160 21),(R Z4636 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1997 101),(R (R Z6782 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2776 u38 38),(R (R Z7462 u16 16) u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z507,Z3756,Z507,Z507⟩,⟨(R u91 Z1427 91),(R Z5093 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2299,(R (R Z6944 u16 16) u80 80),Z2299,Z2299⟩,⟨(R u57 Z2950 57),Z7737,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z681,Z4128,Z681,Z681⟩,⟨(R u27 Z1566 27),(R Z5375 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,Z7089,Z2432,Z2432⟩,⟨Z3192,Z7850,Z3192,Z3192⟩⟩,⟨⟨Z925,(R Z4360 u86 86),Z925,Z925⟩,⟨Z1847,Z5735,Z1847,Z1847⟩,⟨Z2606,Z7280,Z2606,Z2606⟩,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3312 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4380,Z933,Z933⟩,⟨Z1856,(R (R Z5757 u36 36) u120 120),Z1856,Z1856⟩,⟨Z2626,Z7292,Z2626,Z2626⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3569,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1168,(R Z4658 u120 120),Z1168,Z1168⟩,⟨Z2019,(R (R Z6787 u16 16) u80 80),Z2019,Z2019⟩,⟨Z2796,(R (R Z7467 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z512,Z3780,Z512,Z512⟩,⟨Z1447,(R Z5105 u36 36),Z1447,Z1447⟩,⟨(R u101 Z2313 101),Z6955,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),Z7744,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z702,Z4144,Z702,Z702⟩,⟨(R u91 Z1584 91),(R Z5381 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2443,Z7122,Z2443,Z2443⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4472,Z989,Z989⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5785 u36 36) u120 120),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2656,Z7347,Z2656,Z2656⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3616,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1328 u25 25),Z4708,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u121 Z2100 121),(R (R Z6849 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2827,(R (R Z7483 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z560,Z3828,Z560,Z560⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z5148 u36 36),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2350 u38 38),Z7003,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3075 u44 44) u59 59),Z7770,(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z724,Z4186,Z724,Z724⟩,⟨Z1636,(R (R Z5444 u36 36) u86 86),Z1636,Z1636⟩,⟨(R u121 Z2519 121),Z7166,(R u121 Z2519 121),(R u121 Z2519 121)⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,Z4536,Z1029,Z1029⟩,⟨(R u101 Z1932 101),(R Z5849 u120 120),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2693,(R (R Z7402 u16 16) u80 80),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z441 65),Z3665,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1365 27),Z4939,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2162,Z6901,Z2162,Z2162⟩,⟨Z2861,(R (R Z7547 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3864,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1515,Z5177,Z1515,Z1515⟩,⟨Z2378,Z7025,Z2378,Z2378⟩,⟨(R u57 Z3118 57),Z7792,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4264,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1712,(R Z5544 u36 36),Z1712,Z1712⟩,⟨Z2560,(R (R Z7200 u16 16) u80 80),Z2560,Z2560⟩,Z3264⟩⟩,⟨⟨⟨Z149,Z3496,Z149,Z149⟩,⟨(R u21 Z1100 21),(R (R Z4576 u36 36) u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1970 37),(R (R Z6741 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2738 101),(R (R Z7445 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z488,Z3722,Z488,Z488⟩,⟨(R u27 Z1399 27),Z5079,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6931,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z2931 121),Z7703,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,Z4072,Z665,Z665⟩,⟨(R Z1547 u86 86),(R Z5276 u36 36),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2411,(R (R Z7071 u16 16) u80 80),Z2411,Z2411⟩,⟨Z3173,(R (R Z7822 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z898,(R Z4326 u86 86),Z898,Z898⟩,⟨(R Z1788 u36 36),(R Z5667 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2585,(R (R Z7265 u44 44) u108 108),Z2585,Z2585⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z4412,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1865 u108 108),(R Z5769 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2639,(R (R Z7299 u16 16) u80 80),Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3575,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u88 Z1182 88),Z4664,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6791 u16 16) u80 80),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨(R u27 Z524 27),Z3787,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u21 Z1461 21),(R Z5117 u36 36),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2322 101),Z6986,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),(R (R Z7750 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z706,(R Z4152 u36 36),Z706,Z706⟩,⟨(R u91 Z1591 91),Z5401,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2464,Z7132,Z2464,Z2464⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),Z4496,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1892 101),Z5796,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2665,Z7374,Z2665,Z2665⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3633,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1344,(R Z4716 u120 120),Z1344,Z1344⟩,⟨Z2112,(R (R Z6864 u44 44) u108 108),Z2112,Z2112⟩,⟨Z2843,(R (R Z7487 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z586 u16 16),Z3835,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1503,(R Z5154 u36 36),Z1503,Z1503⟩,⟨Z2356,Z7010,Z2356,Z2356⟩,⟨Z3091,Z7775,Z3091,Z3091⟩⟩,⟨⟨Z744,Z4206,Z744,Z744⟩,⟨(R u88 Z1647 88),(R (R Z5464 u36 36) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u121 Z2532 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1033 88),Z4544,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u101 Z1937 101),Z5854,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2697,(R (R Z7406 u16 16) u80 80),Z2697,Z2697⟩⟩,⟨⟨(R Z455 u89 89),Z3689,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1379 91),Z4988,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2166 u108 108),Z6908,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2867,(R (R Z7551 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z631,Z3875,Z631,Z631⟩,⟨Z1525,(R Z5183 u120 120),Z1525,Z1525⟩,⟨Z2382,Z7030,Z2382,Z2382⟩,⟨(R u121 Z3137 121),(R (R Z7799 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4280,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1749,Z5596,Z1749,Z1749⟩,⟨Z2570,Z7212,Z2570,Z2570⟩,Z3268⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3512,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u21 Z1104 21),(R Z4586 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1974 37),(R (R Z6757 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2754,(R (R Z7449 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z497,Z3743,Z497,Z497⟩,⟨(R u27 Z1403 27),(R Z5084 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2278 37),(R (R Z6937 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2940 121),(R (R Z7715 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z670,Z4096,Z670,Z670⟩,⟨(R Z1552 u86 86),(R Z5322 u86 86),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2418,(R (R Z7077 u16 16) u80 80),Z2418,Z2418⟩,⟨Z3179,(R (R Z7826 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R Z907 u2 2),(R Z4336 u86 86),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1811,Z5696,Z1811,Z1811⟩,⟨Z2589,(R (R Z7272 u44 44) u108 108),Z2589,Z2589⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),(R Z4432 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1869 u108 108),(R Z5773 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2645 u123 123),(R (R Z7304 u16 16) u80 80),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3593,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),Z4676,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u72 Z2046 72),Z6829,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨Z2807,(R (R Z7475 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R u91 Z544 91),Z3810,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1476,(R Z5128 u36 36),Z1476,Z1476⟩,⟨Z2332,(R (R Z6994 u44 44) u108 108),Z2332,Z2332⟩,⟨(R u121 Z2980 121),Z7754,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z716,Z4163,Z716,Z716⟩,⟨Z1606,(R Z5408 u120 120),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7152 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1016 88),Z4508,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1896 101),Z5800,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2676,(R (R Z7380 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z408 1),Z3641,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,Z4724,Z1352,Z1352⟩,⟨Z2134,Z6870,Z2134,Z2134⟩,⟨Z2850,Z7518,Z2850,Z2850⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3841,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1507,Z5159,Z1507,Z1507⟩,⟨Z2366,(R (R Z7016 u44 44) u108 108),Z2366,Z2366⟩,⟨(R Z3100 u123 123),(R (R Z7779 u44 44) u108 108),(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z764,Z4228,Z764,Z764⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z5469 u36 36) u86 86) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2548,(R (R Z7191 u16 16) u80 80),Z2548,Z2548⟩,Z3251⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3446,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1043 21),Z4552,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1941 101),Z6714,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2703 37),(R (R Z7410 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z465,Z3694,Z465,Z465⟩,⟨(R u91 Z1388 91),Z5037,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2170,Z6913,Z2170,Z2170⟩,⟨Z2876,Z7559,Z2876,Z2876⟩⟩,⟨⟨(R Z640 u5 5),Z3883,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1530,(R Z5189 u120 120),Z1530,Z1530⟩,⟨Z2392,Z7039,Z2392,Z2392⟩,⟨(R u121 Z3144 121),Z7803,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4300 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1755,(R Z5610 u36 36),Z1755,Z1755⟩,⟨Z2577,Z7249,Z2577,Z2577⟩,Z3272⟩⟩,⟨⟨⟨Z181,Z3521,Z181,Z181⟩,⟨Z1114,Z4612,Z1114,Z1114⟩,⟨(R u101 Z1988 101),Z6769,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2768,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z504,Z3749,Z504,Z504⟩,⟨(R u91 Z1423 91),(R Z5090 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R (R Z6941 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2947 57),Z7721,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z678,Z4116,Z678,Z678⟩,⟨(R u27 Z1560 27),(R Z5363 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,(R (R Z7081 u16 16) u80 80),Z2427,Z2427⟩,⟨Z3186,(R (R Z7831 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨Z918,(R Z4350 u86 86),Z918,Z918⟩,⟨Z1815,(R Z5716 u36 36),Z1815,Z1815⟩,⟨Z2593,(R (R Z7276 u44 44) u108 108),Z2593,Z2593⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R Z4456 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),(R Z5778 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2649,Z7314,Z2649,Z2649⟩⟩,⟨⟨(R u72 Z331 72),Z3603,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4692,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u57 Z2076 57),Z6842,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2815,(R (R Z7479 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5136,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2341,Z6998,Z2341,Z2341⟩,⟨Z3052,Z7762,Z3052,Z3052⟩⟩,⟨⟨(R Z720 u80 80),Z4178,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5432 u86 86),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7159,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1022 88),Z4524,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1901 101),(R Z5843 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2683,Z7392,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z424 1),Z3649,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1356 u89 89),Z4732,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2150,(R (R Z6886 u16 16) u80 80),Z2150,Z2150⟩,⟨(R Z2855 u120 120),(R (R Z7539 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3860,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1511,Z5172,Z1511,Z1511⟩,⟨Z2371,(R (R Z7020 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3105,Z7786,Z3105,Z3105⟩⟩,⟨⟨Z770,Z4248,Z770,Z770⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5473 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2554,(R (R Z7196 u16 16) u80 80),Z2554,Z2554⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4568 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1960 37),Z6732,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7439 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨(R u27 Z1395 27),Z5066,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2211,Z6921,Z2211,Z2211⟩,⟨(R u57 Z2923 57),Z7693,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z645,Z4052,Z645,Z645⟩,⟨Z1538,(R Z5248 u36 36),Z1538,Z1538⟩,⟨Z2404,Z7058,Z2404,Z2404⟩,⟨Z3158,(R (R Z7818 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z884,(R Z4316 u86 86),Z884,Z884⟩,⟨Z1762,(R Z5634 u120 120),Z1762,Z1762⟩,⟨Z2581,Z7256,Z2581,Z2581⟩,Z3276⟩⟩,⟨⟨⟨Z187,Z3563,Z187,Z187⟩,⟨(R u21 Z1161 21),Z4640,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1998 101),(R (R Z6783 u16 16) u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2777 u38 38),(R (R Z7463 u16 16) u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z508,Z3760,Z508,Z508⟩,⟨(R u91 Z1428 91),(R Z5095 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2304 101),(R (R Z6945 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),Z7740,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z688,(R Z4130 u86 86),Z688,Z688⟩,⟨(R u27 Z1570 27),(R Z5376 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z7090,Z2434,Z2434⟩,Z3193⟩,⟨⟨Z929,(R Z4362 u86 86),Z929,Z929⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨(R Z2616 u59 59),Z7282,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31512 ok31512)
