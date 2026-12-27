import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s14453 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 2023534) (lf 155655) (lf 155655)) (lf 1564823) (lf 9150666052579048063176) (lf 8412426952121298173980)) (node (node (lf 10671562903) (lf 120958896275516) (lf 10671562903) (lf 10671562903)) (lf 4362592287) (lf 2040055) (lf 1080969474288910366)) (node (lf 12819095707) (lf 7852499029) (lf 141304358772929) (lf 963886880033259604)) (node (lf 1044936280432255112) (lf 8657838175) (lf 131951999713310) (lf 1144046260975550548))) (node (node (node (lf 1122439) (lf 9127706632) (lf 1122439) (lf 1122439)) (lf 16711622809) (lf 139104127590573) (lf 864785696924631068)) (node (node (lf 12416393353) (lf 770118) (lf 12416393353) (lf 12416393353)) (lf 70922862469153) (lf 16980598971) (lf 9297969753449839362088)) (node (lf 106113677861009) (lf 16510541974) (lf 3375413) (lf 138554572636284)) (node (lf 1450159) (lf 15369789603) (lf 954868683783176256) (lf 1144052859924365436))) (node (node (node (lf 6198790635083801870468) (lf 127553684439066) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 68723570860085) (lf 140753663492272) (lf 8264979100320919928860)) (node (node (lf 1286173) (lf 140753058660456) (lf 1286173) (lf 1286173)) (lf 9445602264933595480224) (lf 141304224653501) (lf 1080980470076440616)) (node (lf 6711312418) (lf 6376087579) (lf 3539315) (lf 8486457142587358347328)) (node (lf 106114751733905) (lf 134706081079493) (lf 1135030261064368224) (lf 12013928496))) (node (node (node (lf 1237139) (lf 127554087092256) (lf 1237139) (lf 1237139)) (lf 103916399599773) (lf 8121131093) (lf 1080981568782778396)) (node (lf 14832345243) (lf 47283765264390) (lf 1153061709118619838) (lf 864790096044884020)) (node (lf 3288670217) (lf 1135030266232471708) (lf 131956428505155) (lf 1008923977697722454)) (node (lf 1466515) (lf 66527500738601) (lf 8265006119719660945432) (lf 14764703795)))) (node (node (node (node (lf 1106053) (lf 140754065293406) (lf 1106053) (lf 1106053)) (lf 8120639541) (lf 9150666052578913616040) (lf 6862945485923151052828)) (node (node (lf 14429708439) (lf 12617367612) (lf 14429708439) (lf 14429708439)) (lf 12953575599) (lf 8658034793) (lf 9371954882630858309662)) (node (lf 288248520107065368) (lf 14295916741) (lf 141304224686273) (lf 1135023665873649748)) (node (lf 11678351522) (lf 6510321697) (lf 109962438246440) (lf 1080990368768245846))) (node (node (node (lf 1368199) (lf 87971265249306) (lf 1368199) (lf 1368199)) (lf 11585104751532957909018) (lf 138554573168812) (lf 1008900885000749084)) (node (node (lf 32437673631771) (lf 17180917830) (lf 32437673631771) (lf 32437673631771)) (lf 141300197744829) (lf 68727732019293) (lf 8264979106917989695528)) (node (lf 8264866511433774596240) (lf 8120967255) (lf 3424567) (lf 8486511175887282241582)) (node (lf 1564847) (lf 7315693667) (lf 1116998270368809024) (lf 792718200235491354))) (node (node (node (lf 7379454317793767399558) (lf 990876586725834778) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 68723570810909) (lf 2056437) (lf 900825489059872796)) (node (lf 4093878299) (lf 581699) (lf 139104127525053) (lf 1080987067146305576)) (node (lf 11342766243) (lf 53332555767837) (lf 3375485) (lf 1080981571198697536)) (node (lf 8855301943827497320616) (lf 61029942616135) (lf 139654084034686) (lf 12617932860))) (node (node (node (lf 12147957907) (lf 8560280130087163756576) (lf 12147957907) (lf 12147957907)) (lf 106115557073053) (lf 8389566517) (lf 9371954881531346681884)) (node (lf 121508719763613) (lf 13490487432) (lf 70927023841401) (lf 1116994973712973882)) (node (lf 57727649128457) (lf 69825498701911) (lf 94568470151196) (lf 131956697792612)) (node (lf 12685090997) (lf 128108608659657) (lf 7896161310237346398232) (lf 770099)))) (node (node (node (node (lf 1335431) (lf 96766150443016) (lf 1335431) (lf 1335431)) (lf 12416622761) (lf 1941613) (lf 8264898035527627112476)) (node (node (lf 3825475609) (lf 120959433146436) (lf 3825475609) (lf 3825475609)) (lf 12819325087) (lf 1153058410315284664) (lf 1026915284315570216)) (node (lf 432380750814478360) (lf 1761367) (lf 141303956119745) (lf 1035951071141085280)) (node (lf 12685025453) (lf 17181712604) (lf 123156846215264) (lf 1135039062526099552))) (node (node (node (lf 2684428294) (lf 103364428267546) (lf 2684428294) (lf 2684428294)) (lf 138001394393243) (lf 69826438324271) (lf 1135001674567352348)) (node (node (lf 405355854179819538) (lf 14764851292) (lf 405355854179819538) (lf 405355854179819538)) (lf 106115557105825) (lf 68727329366109) (lf 7822284270745919422504)) (node (lf 1335331) (lf 6510256153) (lf 3440955) (lf 8486457139288823463994)) (node (lf 3288711208) (lf 7852630117) (lf 1135023663994601556) (lf 135800021565466))) (node (node (node (lf 1433759) (lf 8117414157129253093408) (lf 1433759) (lf 1433759)) (lf 558479892791328796) (lf 2023651) (lf 1026930676673052700)) (node (lf 6241394717) (lf 5637709890) (lf 9335178535360133824700) (lf 1080990365681238056)) (node (lf 11745419427) (lf 558499136593936412) (lf 3359103) (lf 1080987068756918336)) (node (lf 1466419) (lf 135255501365474) (lf 6641584554839210524696) (lf 13154803780))) (node (node (node (lf 14295670937) (lf 120958090969136) (lf 14295670937) (lf 14295670937)) (lf 139100905971885) (lf 16712114357) (lf 1117024659453181980)) (node (lf 52229017165851) (lf 7114276930) (lf 70927023808577) (lf 1008911881190768704)) (node (lf 101716705222793) (lf 69825364418591) (lf 1008892088102420508) (lf 139654084493438)) (node (lf 1564857) (lf 132506789388457) (lf 1080981568514342936) (lf 15570108467)))) (node (node (node (node (lf 13221568645) (lf 120955406614536) (lf 13221568645) (lf 13221568645)) (lf 12953526425) (lf 8322392164) (lf 9297915703657241051164)) (node (node (lf 10268893321) (lf 13154238532) (lf 10268893321) (lf 10268893321)) (lf 1581121) (lf 8389615723) (lf 6862999535715749363752)) (node (lf 106113677910169) (lf 6376054807) (lf 9482761497348356702400) (lf 1035953270164340836)) (node (lf 129754989985965) (lf 140752589652128) (lf 1008908580776837178) (lf 1117024664419237990))) (node (node (node (lf 92919001391241) (lf 8117450182627737239578) (lf 92919001391241) (lf 92919001391241)) (lf 35738222026805) (lf 141303419347121) (lf 1080959578549895196)) (node (node (lf 86871888846994) (lf 901214) (lf 86871888846994) (lf 86871888846994)) (lf 141300197630113) (lf 139105067180253) (lf 9298023796645367906344)) (node (lf 6778429481) (lf 6241869907) (lf 3375461) (lf 1135039059975962682)) (node (lf 132504104607919) (lf 128108474425541) (lf 131955757809750) (lf 10738393120))) (node (node (node (lf 11879587985) (lf 8560172043696106668064) (lf 11879587985) (lf 11879587985)) (lf 139101174472891) (lf 1859795) (lf 9150539909450900865052)) (node (lf 10805813403) (lf 125357748953220) (lf 115457138711704186634747966) (lf 9372062974519473537064)) (node (lf 1384489) (lf 139103322218653) (lf 16107307075) (lf 1117024661869101120)) (node (lf 417811) (lf 1908841) (lf 1035922482496585752) (lf 573491))) (node (node (node (lf 954862087250788484) (lf 11812061232) (lf 954862087250788484) (lf 954862087250788484)) (lf 9298023808194401632412) (lf 16443416757) (lf 9372062967922403770396)) (node (lf 10805829787) (lf 1744981) (lf 70926620958785) (lf 126457260376166)) (node (lf 828759099802173576) (lf 1843297) (lf 1134992877669023772) (lf 9150593983432754987092)) (node (lf 1564851) (lf 136905372803273) (lf 1080990364607496216) (lf 16577822828))))) (node (node (node (node (node (lf 286727) (lf 17181335680) (lf 286727) (lf 286727)) (lf 2023615) (lf 9150666052579048063144) (lf 1080950782456741916)) (node (node (lf 14429659287) (lf 12617236540) (lf 14429659287) (lf 14429659287)) (lf 4228341791) (lf 2089207) (lf 1080980469405351966)) (node (lf 855771900802187414) (lf 7852433477) (lf 141304224751857) (lf 1008922876307046484)) (node (lf 12550791341) (lf 6510338081) (lf 1116979578671136798) (lf 1080987070233313366))) (node (node (node (lf 10134560903) (lf 140746616209416) (lf 10134560903) (lf 10134560903)) (lf 1531963) (lf 138554573168868) (lf 109962706780188)) (node (node (lf 101715631349897) (lf 15570108486) (lf 101715631349897) (lf 101715631349897)) (lf 96718788228421268288241696) (lf 17114816699) (lf 9371756729744811786280)) (node (lf 123708011454617) (lf 6510272597) (lf 3391797) (lf 139654084264062)) (node (lf 11879702695) (lf 15504007331) (lf 963875883037933632) (lf 135800423866400))) (node (node (node (lf 7379382255801213173892) (lf 129752707727386) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 68723570860061) (lf 1153054011597586608) (lf 8412553052910864777244)) (node (node (lf 2214830107) (lf 15838593132) (lf 2214830107) (lf 2214830107)) (lf 9445602264933327044768) (lf 141304224522429) (lf 9150539916047970631720)) (node (lf 6711312424) (lf 8255135771) (lf 3375481) (lf 1080980471687053376)) (node (lf 132504104607913) (lf 1099008067021611234) (lf 1144037460319125600) (lf 16577331248))) (node (node (node (lf 1269907) (lf 129753110380576) (lf 1269907) (lf 1269907)) (lf 106115557138605) (lf 8121131061) (lf 1080987066340999196)) (node (lf 121508719730843) (lf 56079858286598) (lf 140754603131070) (lf 1135006073687605300)) (node (lf 7046832169) (lf 138553499295900) (lf 139654083887171) (lf 1117010368754810966)) (node (lf 1482805) (lf 57731206381608) (lf 963880281621315608) (lf 14765416540)))) (node (node (node (node (lf 1204357) (lf 135805256188008) (lf 1204357) (lf 1204357)) (lf 4362543129) (lf 7449976939) (lf 7084306414808068325404)) (node (node (lf 7895918115861830975622) (lf 140750105870396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12953575583) (lf 113643749955258445950943288) (lf 1135039058096914462)) (node (lf 432363708182921240) (lf 14832804037) (lf 141304224555201) (lf 1035945573582946390)) (node (lf 12483674284) (lf 70925010313249) (lf 13423181968) (lf 1117024663345496150))) (node (node (node (lf 1122313) (lf 8117288053041151606810) (lf 1122313) (lf 1122313)) (lf 12819341499) (lf 138554371768492) (lf 1035922482765021212)) (node (node (lf 50031738740763) (lf 14764720220) (lf 50031738740763) (lf 50031738740763)) (lf 106115691323553) (lf 70926889492573) (lf 9150422822457658785832)) (node (lf 8265006124671624773776) (lf 6510272537) (lf 3522871) (lf 1080969475765305396)) (node (lf 1450033) (lf 6778806341) (lf 117661167124566) (lf 10335182874))) (node (node (node (lf 7379454317793767399556) (lf 8560280126788628873242) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 288263915149099036) (lf 2007267) (lf 8265006121918684200988)) (node (lf 6241361947) (lf 811075) (lf 9445872513900345131228) (lf 9150593959243499175976)) (node (lf 11745435815) (lf 68725987057693) (lf 3391869) (lf 9150548936441364922432)) (node (lf 8855234388183685070992) (lf 61029942616103) (lf 1135043455203901560) (lf 16577429564))) (node (node (node (lf 12147990681) (lf 103365904662576) (lf 12147990681) (lf 12147990681)) (lf 139101174472877) (lf 16980582645) (lf 9150611967044938924060)) (node (lf 14832607389) (lf 127556839309448) (lf 70927023841377) (lf 1135009372222488634)) (node (lf 97318121824393) (lf 53332690001951) (lf 109961632940060) (lf 131956832010342)) (node (lf 1098981675520925874) (lf 132506789404873) (lf 8265096191712208519192) (lf 1466462)))) (node (node (node (node (lf 1335443) (lf 103363220307976) (lf 1335443) (lf 1335443)) (lf 12416622745) (lf 7315734628) (lf 8412471988117571960860)) (node (node (lf 3825410057) (lf 13154107460) (lf 3825410057) (lf 3825410057)) (lf 17114325179) (lf 1121531563521933496) (lf 1035922483570327592)) (node (lf 88521357631641) (lf 6376054867) (lf 141303419248833) (lf 131956429127776)) (node (lf 15906250925) (lf 15101296800) (lf 16107536528) (lf 1144046261780856928))) (node (node (node (lf 21991843241990) (lf 8117414153830718210074) (lf 21991843241990) (lf 21991843241990)) (lf 16845856923) (lf 69826438291503) (lf 1144008873822109724)) (node (node (lf 102815008792731) (lf 140752253354076) (lf 102815008792731) (lf 102815008792731)) (lf 141300197728433) (lf 68726792364093) (lf 7896071247040891846696)) (node (lf 1368227) (lf 8120868889) (lf 3522875) (lf 1080980471284400186)) (node (lf 4295368750) (lf 7315693637) (lf 1144030863249358932) (lf 1153006175592538138))) (node (node (node (lf 95668115996806) (lf 8560136014899087638560) (lf 95668115996806) (lf 95668115996806)) (lf 558481542260097052) (lf 2056419) (lf 131954818383900)) (node (lf 51131384602653) (lf 6711451714) (lf 9445872510601273245884) (lf 1117024660258488360)) (node (lf 15503515811) (lf 558497487125119004) (lf 3383707) (lf 9150593972437638709312)) (node (lf 434227) (lf 1108013067185963174) (lf 6862945483724127797272) (lf 13154312260))) (node (node (node (lf 810733705035399300) (lf 11811930160) (lf 810733705035399300) (lf 810733705035399300)) (lf 7084401006900703232156) (lf 16980549845) (lf 1135039057962696732)) (node (lf 52229017165847) (lf 14430150867) (lf 70927023611969) (lf 1135012670757371968)) (node (lf 128105521225897) (lf 567506335982895190) (lf 1026906486611935260) (lf 8265105231896812109908)) (node (lf 1515687) (lf 136904835899593) (lf 9150548914451132366872) (lf 15570722920)))) (node (node (node (node (lf 1613957) (lf 9127575560) (lf 1613957) (lf 1613957)) (lf 16711688377) (lf 139104396091621) (lf 783720903631814684)) (node (node (lf 88520954929289) (lf 140750642741316) (lf 88520954929289) (lf 88520954929289)) (lf 35738221944865) (lf 8389615675) (lf 7084360464600666636328)) (node (lf 106113677893785) (lf 5839052823) (lf 3383707) (lf 1117018063457157220)) (node (lf 1433647) (lf 7181475939) (lf 131953878761530) (lf 1135039062928752742))) (node (node (node (lf 110511187435657) (lf 10335338522) (lf 110511187435657) (lf 110511187435657)) (lf 35738222026781) (lf 141303419314353) (lf 9150368772665060474908)) (node (node (lf 102265185861787) (lf 17180917854) (lf 102265185861787) (lf 102265185861787)) (lf 7121298999747529801888) (lf 139105067180221) (lf 131954818482216)) (node (lf 3489988642) (lf 6241869851) (lf 3359091) (lf 131954818678848)) (node (lf 106114751766697) (lf 130307497681093) (lf 1144031962760986710) (lf 16577200160))) (node (node (node (lf 97317584773257) (lf 10737991712) (lf 97317584773257) (lf 97317584773257)) (lf 103916399665325) (lf 9224480056518695862450) (lf 9298113862040845713436)) (node (lf 103914654638235) (lf 1026937276696404100) (lf 115457138711704186634616894) (lf 9372080988917983051816)) (node (lf 3288670247) (lf 139103053717661) (lf 131951864864796) (lf 1135039060378615872)) (node (lf 1482931) (lf 66527500755045) (lf 131952939302936) (lf 1466438))) (node (node (node (lf 954862087519223940) (lf 140749300564016) (lf 954862087519223940) (lf 954862087519223940)) (lf 9298023808193998979228) (lf 991351) (lf 7822176178857304195102)) (node (lf 10805829783) (lf 6241820755) (lf 581033629485629504) (lf 16107765932)) (node (lf 1044936280432255142) (lf 6510338141) (lf 954849992085504030) (lf 1080990368634028116)) (node (lf 1466535) (lf 136905372803241) (lf 1117024659184746520) (lf 901171))))) (node (node (node (node (node (lf 286739) (lf 17181892736) (lf 286739) (lf 286739)) (lf 9076653869361316282518) (lf 8855486620552901755048) (lf 774711505353768988)) (node (node (lf 10671546515) (lf 127555966140476) (lf 10671546515) (lf 10671546515)) (lf 8523341883) (lf 2023655) (lf 9150539910550412492830)) (node (lf 1318945) (lf 121510330785989) (lf 141304224751809) (lf 1035944474071318612)) (node (lf 12550774947) (lf 70925010329633) (lf 1134993977180651550) (lf 9150593984532266614870))) (node (node (node (lf 11208302727) (lf 6936696432321592819738) (lf 11208302727) (lf 11208302727)) (lf 11585104751533025091634) (lf 1135039063399366828) (lf 954857689472204828)) (node (node (lf 828750302635278472) (lf 15838576710) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115691421873) (lf 139654890217658) (lf 7084387486198430908456)) (node (lf 123708011454609) (lf 8120885333) (lf 3359031) (lf 1135043457082949752)) (node (lf 12819243183) (lf 126459139874978) (lf 1008911879311720512) (lf 12013600776))) (node (node (node (lf 7379454313395251101828) (lf 10335666202) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35738221977629) (lf 111830139851395718072385586) (lf 1080966175619760156)) (node (node (lf 33537319477275) (lf 17180917870) (lf 33537319477275) (lf 33537319477275)) (lf 9445602263833815416992) (lf 139104664527069) (lf 8265105207707556298792)) (node (lf 3154452519) (lf 1810525) (lf 3408249) (lf 8265105220901695832128)) (node (lf 132504104607889) (lf 1099005867797004484) (lf 136355549151352) (lf 1112510066051481648))) (node (node (node (lf 1728659) (lf 10738319392) (lf 1728659) (lf 1728659)) (lf 106115557138589) (lf 8389566565) (lf 9150593952646429409308)) (node (lf 12684894365) (lf 128106595131529) (lf 140204511772862) (lf 1144013272942362676)) (node (lf 7046897705) (lf 138553297895580) (lf 756688309945958424) (lf 131956429357152)) (node (lf 7852236853) (lf 65977744932904) (lf 1008916277895102488) (lf 14764925020)))) (node (node (node (node (lf 1335429) (lf 84671522357256) (lf 1335429) (lf 1335429)) (lf 8120639529) (lf 7449960547) (lf 900812294920142876)) (node (node (lf 1253401) (lf 8560280145480326545468) (lf 1253401) (lf 1253401)) (lf 17114341567) (lf 1153058410315284712) (lf 1144046257351671838)) (node (lf 3542063110672340975640) (lf 16443482325) (lf 141303956250849) (lf 131955758039126)) (node (lf 12483657890) (lf 8657838113) (lf 116559776448596) (lf 1144046261109768278))) (node (node (node (lf 21991843241990) (lf 8560009910810986151962) (lf 21991843241990) (lf 21991843241990)) (lf 105016045559963) (lf 69826438324327) (lf 131952939335708)) (node (node (lf 405340461017030674) (lf 127558113624156) (lf 405340461017030674) (lf 405340461017030674)) (lf 141300197744817) (lf 70926889492541) (lf 9297996775047603634216)) (node (lf 8265006124671624741008) (lf 8120885273) (lf 3359035) (lf 1080987067951611956)) (node (lf 35737416622121) (lf 7315726437) (lf 16107765904) (lf 10335739930))) (node (node (node (lf 1302673) (lf 96767761055776) (lf 1302673) (lf 1302673)) (lf 558481542260146228) (lf 2007251) (lf 1080969474154692636)) (node (lf 51131384569883) (lf 1613893) (lf 9445872513900345000124) (lf 9298167911833444024360)) (node (lf 11342766215) (lf 68725718556701) (lf 3416479) (lf 8412724209487914467392)) (node (lf 8855301943827497320592) (lf 57731273252903) (lf 1144050654458658936) (lf 990895278289027123))) (node (node (node (lf 14295474329) (lf 107763951239216) (lf 14295474329) (lf 14295474329)) (lf 139101174472861) (lf 16712114405) (lf 9371972895929856196636)) (node (lf 990895282853224602) (lf 15570903176) (lf 70927023841345) (lf 1144016571477246010)) (node (lf 128104984289447) (lf 69825498701855) (lf 954848892573876252) (lf 136355549610104)) (node (lf 93696104730989123072213014) (lf 132506789404841) (lf 9150539907251877609496) (lf 974942)))) (node (node (node (node (lf 89070240841860) (lf 107761266884616) (lf 89070240841860) (lf 89070240841860)) (lf 16711622837) (lf 8322392170) (lf 1080956280014962716)) (node (node (lf 10330428900450345598984) (lf 127556503011396) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 17114325167) (lf 1153058410315186360) (lf 131952939434024)) (node (lf 106113677910173) (lf 5839151175) (lf 9482770506747171700960) (lf 1135030262943416416)) (node (lf 15906349229) (lf 140752589652128) (lf 136350985748600) (lf 1080990369707769956))) (node (node (node (lf 2684551177) (lf 8560136011600552755226) (lf 2684551177) (lf 2684551177)) (lf 9224227824150620029082) (lf 141303419347177) (lf 7822203199355556839452)) (node (node (lf 102815008776339) (lf 15570108510) (lf 102815008776339) (lf 102815008776339)) (lf 141300197728417) (lf 114852675792889672658288700) (lf 8265006128515753967656)) (node (lf 15235080355) (lf 8120967193) (lf 3408193) (lf 9150539925943575281722)) (node (lf 4295368744) (lf 7852564549) (lf 1008923973939626070) (lf 10737836064))) (node (node (node (lf 10805715081) (lf 107762877497376) (lf 10805715081) (lf 10805715081)) (lf 106115557187765) (lf 2056403) (lf 1117002669220626460)) (node (lf 6241624093) (lf 125908377215173) (lf 70927023726687) (lf 1135039058768003112)) (node (lf 15503581351) (lf 558499136593887260) (lf 3539327) (lf 9371954901322555981888)) (node (lf 483379) (lf 1108013067185963174) (lf 954857689203769368) (lf 16577495108))) (node (node (node (lf 954848893111255172) (lf 127555160834096) (lf 954848893111255172) (lf 954848893111255172)) (lf 9298023808194401697964) (lf 16980549813) (lf 1144046257217454108)) (node (lf 52231030448159) (lf 14430134419) (lf 70926889590881) (lf 1144019870012129344)) (node (lf 128104984289417) (lf 432397797070389278) (lf 131951865495580) (lf 1080981572540874836)) (node (lf 1515671) (lf 136904835899561) (lf 9150593950447406153752) (lf 16577790056)))) (node (node (node (node (lf 4764803079) (lf 127552476479496) (lf 4764803079) (lf 4764803079)) (lf 12416524441) (lf 132507057823917) (lf 810742501396086812)) (node (node (lf 10805780617) (lf 8707854102468317904964) (lf 10805780617) (lf 10805780617)) (lf 70922862567473) (lf 8523833403) (lf 8264952085320225423400)) (node (lf 106113677893777) (lf 16510542034) (lf 3375385) (lf 1144040760733057126)) (node (lf 61027123601455) (lf 3911169165770642440226) (lf 1116994971833925690) (lf 1135043461646352504))) (node (node (node (lf 110512261177481) (lf 120956614574106) (lf 110512261177481) (lf 110512261177481)) (lf 68723839311931) (lf 132506990739632) (lf 1080962877084827676)) (node (node (lf 102265051635858) (lf 129757942218856) (lf 102265051635858) (lf 102265051635858)) (lf 9445602264933595545776) (lf 139105067049149) (lf 7896161319033439420456)) (node (lf 6711214114) (lf 6376087635) (lf 3391859) (lf 7896161332227578953792)) (node (lf 106114751766673) (lf 130307766132933) (lf 1035951069262037088) (lf 846773490995847216))) (node (node (node (lf 96767761850504) (lf 120957017227296) (lf 96767761850504) (lf 96767761850504)) (lf 103916399665309) (lf 2007157) (lf 9371900838335818137628)) (node (lf 121506840682651) (lf 125358554259588) (lf 141304358985919) (lf 109962841129006)) (node (lf 7046766631) (lf 138553499295956) (lf 123156845822019) (lf 1144046259633373248)) (node (lf 1532083) (lf 57731273498665) (lf 1116987275789402136) (lf 974918))) (node (node (node (lf 954862087519273092) (lf 107764756545596) (lf 954862087519273092) (lf 954862087519273092)) (lf 1564735) (lf 1040503) (lf 9297915704756752678942)) (node (lf 12819112095) (lf 5704933445) (lf 581033629217194048) (lf 136352865026168)) (node (lf 1044931881915957384) (lf 70925010329693) (lf 963857191340261406) (lf 1117024663211278420)) (node (lf 1466519) (lf 132506789159081) (lf 7822131141761518780444) (lf 1466478))))) (node (node (node (node (node (lf 548883) (lf 1112516666074136668) (lf 548883) (lf 548883)) (lf 3825639449) (lf 9150666052579047833768) (lf 6641584557038233780252)) (node (node (lf 14429642899) (lf 129754989428796) (lf 14429642899) (lf 14429642899)) (lf 12953575611) (lf 2023639) (lf 1080981568916996126)) (node (lf 35736342749209) (lf 14832804051) (lf 141304224686305) (lf 1117009267364134996)) (node (lf 102266259734690) (lf 8657838173) (lf 1144001176435408926) (lf 1080989269256601686))) (node (node (node (lf 1237127) (lf 7231844337501482516506) (lf 1237127) (lf 1237127)) (lf 94905178124558541550665754) (lf 131957302001836) (lf 963864888726962204)) (node (node (lf 1269787) (lf 901190) (lf 1269787) (lf 1269787)) (lf 106115691421857) (lf 2072701) (lf 7822257249148155150376)) (node (lf 7084274890716363292816) (lf 5839167513) (lf 3408183) (lf 1144052855360962684)) (node (lf 1433767) (lf 1876069) (lf 131954281414720) (lf 16577003528))) (node (node (node (lf 7379454317793297612932) (lf 140747824168986) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 68723839311925) (lf 2023669) (lf 9150422815860589019164)) (node (lf 51129505521691) (lf 565315) (lf 139104664395965) (lf 9150548923247225389096)) (node (lf 6912532487) (lf 68725987057749) (lf 3449251) (lf 8486466149786613104704)) (node (lf 7084346957107568115856) (lf 1099008066820260036) (lf 138554572406908) (lf 96763331895344))) (node (node (node (lf 14161240211) (lf 140748226822176) (lf 14161240211) (lf 14161240211)) (lf 139101174472885) (lf 8389566549) (lf 9298167905236374257692)) (node (lf 14832378013) (lf 15570903236) (lf 2105473) (lf 864793394579767354)) (node (lf 7046766601) (lf 1135030266232471708) (lf 756690508969213980) (lf 1117015866312949856)) (node (lf 11363716799950966136882) (lf 65977744916520) (lf 1117002668952191000) (lf 16577691740)))) (node (node (node (node (lf 1204359) (lf 87970057289736) (lf 1204359) (lf 1204359)) (lf 12953526453) (lf 8255299691) (lf 7822176177757792567324)) (node (node (lf 2214797321) (lf 13153910852) (lf 2214797321) (lf 2214797321)) (lf 12819325103) (lf 9445854497302812360888) (lf 810742502201393192)) (node (lf 432380750814494748) (lf 16443416773) (lf 141303956250817) (lf 1117010366875762774)) (node (lf 12483674274) (lf 141302345474209) (lf 117659288076374) (lf 1117024664016584800))) (node (node (node (lf 1610686470) (lf 96767358402586) (lf 1610686470) (lf 1610686470)) (lf 12685107355) (lf 61030076833839) (lf 1116987276057837596)) (node (node (lf 405355854314045467) (lf 129757136912476) (lf 405355854314045467) (lf 405355854314045467)) (lf 141300197744801) (lf 70926889361469) (lf 900825489865179176)) (node (lf 8265006124671490523280) (lf 8120967253) (lf 3391803) (lf 1080969476167958586)) (node (lf 35187660800040) (lf 7047258181) (lf 1008922874427998292) (lf 16577151002))) (node (node (node (lf 1433745) (lf 103364830920736) (lf 1433745) (lf 1433745)) (lf 558481542260146204) (lf 2007219) (lf 1008916278163537948)) (node (lf 4093911069) (lf 54981219098690) (lf 9445872513899808129212) (lf 1080989266169593896)) (node (lf 15503532199) (lf 432396697558745116) (lf 3539325) (lf 8486511185782886891584)) (node (lf 8855301943827497287824) (lf 61029808136231) (lf 774704908015468568) (lf 13153894451))) (node (node (node (lf 12147957893) (lf 11811733552) (lf 12147957893) (lf 12147957893)) (lf 103915996946589) (lf 16712114389) (lf 1080990364875931676)) (node (lf 1302559) (lf 876635) (lf 70927023808609) (lf 109964049088576)) (node (lf 128104447402121) (lf 52232909938719) (lf 963856091828633628) (lf 138554572865660)) (node (lf 1515699) (lf 132506789388489) (lf 8265105198911463276568) (lf 2023518)))) (node (node (node (node (lf 1122437) (lf 9127378952) (lf 1122437) (lf 1122437)) (lf 12953526441) (lf 68177036656740) (lf 9150341751067296202780)) (node (node (lf 10805780631) (lf 129755526299716) (lf 10805780631) (lf 10805780631)) (lf 17114325151) (lf 8523849851) (lf 1116987276863143976)) (node (lf 123705863954589) (lf 6376054855) (lf 9482770506747171700928) (lf 1144037462198173792)) (node (lf 130304812916909) (lf 17181712544) (lf 954865385248292922) (lf 1117024664285020260))) (node (node (node (lf 110511187370117) (lf 107762474844186) (lf 110511187370117) (lf 110511187370117)) (lf 1548349) (lf 132507057856689) (lf 8264925057125391384604)) (node (node (lf 837756402579759250) (lf 15838576734) (lf 837756402579759250) (lf 837756402579759250)) (lf 141300197695665) (lf 141304224768237) (lf 9150449844055423057960)) (node (lf 1859747) (lf 6376104027) (lf 3547567) (lf 1080987068354265146)) (node (lf 106114751783081) (lf 107598678076773038304280644) (lf 1035945571703898198) (lf 12013797408))) (node (node (node (lf 11879456905) (lf 8117450185926272122912) (lf 11879456905) (lf 11879456905)) (lf 106115557187741) (lf 2056371) (lf 8412670146501176623132)) (node (lf 10478164998020239958042) (lf 116561655931012) (lf 70927023726655) (lf 9298275998224501112872)) (node (lf 15503515783) (lf 139103322218709) (lf 123154966773827) (lf 1080990367291850816)) (node (lf 417827) (lf 135255501365414) (lf 963864888458526744) (lf 107764152909892))) (node (node (node (lf 954862087519273106) (lf 129754184122416) (lf 954862087519273106) (lf 954862087519273106)) (lf 9298023808194401697948) (lf 16443547829) (lf 9298275991627431346204)) (node (lf 52228882915351) (lf 117661972979858) (lf 70926889590849) (lf 125357748748388)) (node (lf 128105521160329) (lf 567506335982895134) (lf 1116978479159509020) (lf 9150548947436481200212)) (node (lf 2023609) (lf 128108474212521) (lf 1080989265095852056) (lf 15839158380)))) (node (node (node (node (lf 4765048839) (lf 129751499767816) (lf 4765048839) (lf 4765048839)) (lf 16711622825) (lf 139104396091565) (lf 837764099160358940)) (node (node (lf 12416458905) (lf 14764703814) (lf 12416458905) (lf 12416458905)) (lf 70922862567457) (lf 17114833147) (lf 9150395800859894513704)) (node (lf 123708011454621) (lf 135254360342678) (lf 3522845) (lf 136355549380728)) (node (lf 11879702695) (lf 15504023779) (lf 1135009370343440442) (lf 1144050660901109880))) (node (node (node (lf 110512261243017) (lf 10335535130) (lf 110512261243017) (lf 110512261243017)) (lf 33539064504349) (lf 140753663525040) (lf 7822257242551085383708)) (node (node (lf 102265185853586) (lf 15570157672) (lf 102265185853586) (lf 102265185853586)) (lf 9445602264933595545760) (lf 141304224653533) (lf 8265096200508301541416)) (node (lf 54979071377442) (lf 8255168603) (lf 3424627) (lf 8265096213702441074752)) (node (lf 132504104607917) (lf 134705812644037) (lf 131956428898400) (lf 11811577904))) (node (node (node (lf 1204243) (lf 10738188320) (lf 1204243) (lf 1204243)) (lf 139100906021045) (lf 8389599349) (lf 8265105201110486532124)) (node (lf 12684861595) (lf 56080864960578) (lf 140754603163894) (lf 837768498280611892)) (node (lf 3825606697) (lf 123160135106716) (lf 131953878130746) (lf 131955624050772)) (node (lf 1466531) (lf 66527500754985) (lf 7896071238244798824472) (lf 2023494))) (node (node (node (lf 2080579607) (lf 12617039932) (lf 2080579607) (lf 2080579607)) (lf 4362592315) (lf 974951) (lf 1144008873956327454)) (node (lf 10671579287) (lf 6241820741) (lf 141304358904001) (lf 139651399909502)) (node (lf 1044936279962468488) (lf 53332690051105) (lf 1008893187614048286) (lf 1135039061720793172)) (node (lf 1564839) (lf 136904835670185) (lf 8264852999531353325596) (lf 974958))))))
set_option maxRecDepth 524288 in
private def p14453 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28e170809d05c20154010893f014602ec3e487cb12de25c40bb816f07fa0fdc18f8053024e04a4144850b057925c61708055124d25be170809d127e0b84172887d0146016c0ba80170082003c03a896d85f223924b5c31712b925a600b804292cf085c0bd4965833e06224b1c2ff05a111e6039847900e925862508234927f21fc442893f1111142e285842292bf0e3c1b1495d87920b7a4adc4bf085125661de890e92af059c46c4955842a12424a9c06505ed252e0be858880fb04ec0f1807780fa002c03b494183260622409c00302790b8640982e110fd128e0c989408227064c0ba84370395028e4a580bb094600643e487cb12a6028c4aa888881470154010801905ea010c02283bd0226028c02981a702f5255643f84a305ca221449fc3c9127e0b7a4a9c05500420684029886b80aa008408980fd01f6150402044e5897e108a251c8130176128c0c9886b11b621fa251c95312950a4e14984a309c9254e409887f003a254c47c886a92a7254c09881a10311254e05d89411026006c4a183a7077a04f40b3888492a3017c058494f867602c24a5c94b10f9253619b834e8137028c04d4887866e221a4a5c0e7122622024a4c3af05a5251e1d382d2928b0a3c4924473878210ac23982dc928310dc495c3bd084d10662558418910f0dec1a7478d88ee14d610981ea8a5f0be416b42a3854614bc29a40bb910e02ec3c6888091c70ce4294478d9112102c43f88830d1b0b242f4c33705e11556184845a8a6714cc2aa455f882a0bbc1a8454d86760d9c056436f867602c41b3c00705e1027e1e482e2812f025c04f8204817702ec07c883111060d0407780e706ce0de41ba831710fd0d9e4438367081622221b3c2f1082a0b1c253836710f902ee2a6838f06f225040d580e71106222c44387cb111210fc20584d50abe20c405c80bb010e13842b1868d0f1a0dbc178455f86820bc41bb855b0ac602a4270855e8a9b039c44388890816105425383628a97018c03a4547862e24ea2a0c16b02e20812245c3350bd10b3e16382ce85a70b1c169422983aa08a223dc47b0915136e23e84da89b311f426c42df85920b7a171c2c905c514de06c892a8a6714dc299451f8a6e147a294c5470a5107b62a381ec8a7b153429e453f8a9a152a297c54d0a5d11162a084448a5314fc22241ed8a5207b2293c52703d90bd600c82d8810f0bd404348df843e238a362c4850d89088624082209193120446f45ed890217b20a7c485029d137e24184de89cb120c27244938902124a247c481091d1236240848c89c7120c2714491890212421eac48507a90f4624283d087af12141eb46bd890e232218ec48706390c86243832087eb0fd435e4941928221fa0c2c013030a02f24a0c86b12821f2c3e480e7004f016404e892702e205ac18f8027024d0efe1dc83bf08b5250e17682d89283204c170c01d05920b8449fc3171105009e18f8059055606dc102802700a524f6250818c92770b24170404b8046012a49cc2ed11cd012e01282048093037405c400980920024025493789660d4249ac08f07120442469c1ed088a234c293493381fe0812498c383121124be0bb820490a3033c06488288a5707b429b852a904b209406180d11065209642880cb104923360ee88cc925b0cc41a9484981920354424492b81f217d2494c1a90409249e0108017008108d60ee82910469247e00e891e9057033c06a80c9105524960ee82349247078c03c4921853606ca48fc08f005d0f9e1d383e68a7b14f4222491d85ca239a48dc3a7082524661c4834e922f03c448ac383011e042a096c08d0259244e17f88e49223080415d490f8616243600d82dc921700440c349098536043a1b3c30b06cd241e1c1808f0221241635682390d410436046810c9207086415d490186fa0d4247fc0a1040923f604e804291f706640c548f982c200c247bc161036923d6069835091e7058c0d848f182c206c2477c4b3082923b60f081df002923ae253841491d323a4459837b117523a61c083871155239e00d830b05ad0c7e07d80fd0409021e043831e89c3120c14984e0830312040c048d78902235a113c1d50152089a2a9c1d5044d15462a9855091cb0b1c168418187fe0602296c5530a59148e29181e68d87120410f86c291c712041fa848e91c3115426641e783a6079a363c483093e137a291c5230a8914ee42580c310d1146e28d853b08891b161cf83d48a47153429144e189461382292c51b0a4a07b2361c46b091d07ae0ed81ea89a7126c112c1d50449133e2698449099d182e305869b047e1a9235ec48108da17b2359c4810d850f4e24086bc874712140a983a307a50b1635b86b3064a1ac2160c2c503e20b02361c21f08de124a35fc0e706160d7a2fac06301710ade15b82ad040917ce0ff82bc892b12040c0c21f0929053e0a783d682fb05f40f981808bdb087c24945eb8bd617b42f983230be9088611084948d7b088424945ef8bde1b1c36583230d8517be2f786c5064a1afa2f7c329065e1af22f5c5e90bde0c942f545e986520cbc2f448df88da123246ec2c707660b4a46dc16111b3007401848d788d6124246ac1750089234e2a6853c8137026c10248d1875a104a467c485029e0812466c293094608d2465c219024202921eec79907ba1b4a464c083063d231e0b9816d0409) (ReplayFast.packedGroup 6 0x26c441d49b589860e5a2f3c0eb0bcd0cfe207833f05e126ce0618954841f083c10249af83d201da4cac92f013600221f1c3c907c5012607c8048930f0a2415e45e9881617a24bec29d10cd257e07789b0928b144c16048fd851a138a46ac3a508b51e1e49481888abf12cc069855e805f0c9c01745f78bee1e5c19687868f9b07840ed80788f8f005c04c806100e90dd61a08374848b02840f48244816b037c05e408b813201840454085802a063c029808501691efe07880c512111ed619d87b48f7b102c17847b5818e0d3a3d9c2a1070a043a05ac291016a040a3d5c0cf021d1e8e06780d510b918f619d80cb06a10ebe1d78840834b01640d280fd00a5114e04e892684b303444a6425186820bc2126c33b066e20fa057c34101e202ba0ecc1a10315075e0108057002e235207fc1d901fe075c22940ff8f7e064c07f41d9832a03fa0ebc1d903aa028c3f485370f5603241a080b083a7008402a88fc81ff251c07f82590f4618f40eb80a30a6e10ac0ea81d3094e12fc128824d01920a743d947a9831a25140c441d783b207543de81d70f52032405883410f8d075e05381d68f4718f43f089b50a6e1eaa31ec25901fe1efc229c0a3135e1ed215fc0e501f2265212cc9830fc226d42f687aa83af14dc3d441d18892114c1e241cb890a257a09fc0e5012e049a07fc9b703420624008818b03a2074c21b813f00a6072c0e6828b02e626cc21484a1133e24944be80f901fe18f415f88c7097e09643d1413f834210dc02c813f03ad096606780d10f99075e3da8987014504fe0c58427074e075c0e48159027d075e12c8428827f075c0e9813e930f033c4c349c18132249a4d9c1a10852062c12c81cc930f07540e989b304a20e9c253842484f31b1c13c497f802e261a1cec20f12fd0b2e165839c935706544d54533851614ca4c8c017132126061428980933f099c4cf4087890e021a46fc46d11bd26fe0ca89bd8992251c21549b7936e1fc24ddc4bf06c526e626489ac9307132421540b7845e260c05b49b783ae074c1d78140936b032c0ec81d5129d265603189949367075c0e98140936303842fa49af83aa074c067829b049526b60718364935708ac0c5437587060c5c1ba48fd802e23f24d4c0fd125d269e00c82e511a9269603480148a93146c2a484b4902711d429a446f88de1232016c8130059250e00d8942934700742a349a185e60c72299c1190dd51366142849d044a14cc26c44e180c602da13cc4e309c20a3413c482b893612d2412c82b104911ee106847a93370a144cd44d38a5a134a1ffc46f07fd079e23481e687f70fec24a499f841e136e23a81ea852b0a542714497892e136a1e9c46d07a5267600280b0933712741b684da842b11c410a8492933313242144627862e189a4cbc04307fa0102263c4c708b5265611780b68bdb037c2f649518446254249ac29b1269192614e8994825f142409743d18c9207142b5439f873e0f420c3c187002602f24cac4af049d264e07282b504f52646030809900f1263e00c82da931b12cc4c5c40b082921fe13584ce909f034c1bf8337126d1e1617282f485c70074171477981a20d42033c06705ed1d9e238821503d500be00e802e8ec7004c00680788de70a2c08181f5057d1bae10c82be8dcf08040f880a48dc3058401a46df8aee0cbc2b8461f802e21fc020461d80320b72122c0eb00ed08ee122823b0c3a08e4310423b848a08ec11f86e0848b187c36f82450dcd1b8e3b186f30dc608e437547638ec61b9c12086e08ec708f412386de8ec3039c185801b00f5179e26183608bcb058c36745e381ce0d82195c5e30656179419485e686570cb419587668bc71d842f183350ec51dde231884e8ee70f7c33745eb8a5a1522245c5eb09161dcc19583270ef11dce3bb83310f09122e199848b065a1dca1e3c2d7078d1da635d876907c21db210ec21d02fd262618b8970930f02844c2c1e900e5260e009818c9277007449d40818086011404085408bdb018c11780bc87ff0ffc2f64151802a23b40a88204930312742a94925850e24924bfc11f04ca0afa4bec0b30469240619b890092f70eb409e4973803a027a418c8310be91556187855492df032c19d834e92bf12042014889897e257a442c2f705c1011e007804691070bf4469488188ee07aa43fc00f00f102ee17280ba909f082423d4831852202f22b7c2e104661292170c3bb0782116a0c2c323127502e61d98412814721fc17080a3109e15bc06080c31062018c00b80b911060c5c07f83210042013400a81850b1d21f600b830b121e01d403d8477014207aa2b7c87f110221f44b7888310fe221441880e10bea03fc0268321062e15ba442c8830146213c4aa80010a8d2206444888305c2005c43f80a3109e25cc44088850a5e25324bcc05312ef03fc080854112eb0814050892681130224190497391060b84444888511cd24be0b7892e8227015c0d08112910b0b944b5888492e30d04078837492df24fc4404929834e24a24b4c327021525361bf894c92c7038403180bc8a1701ec07f850a92ab03c41a080ac92670404499493f8592258a3e5c0a10095152e0998204898b03842a544138816104a186c4c5061a0d923e4c95308b5142e10980a481470b8404e82e10146008402a8968874b04dc1d2412988e2255205dc3bd05e9)) (q (ReplayFast.packedGroup 6 0x21617c808480db01b432745b78a5a0a122a9c5eb0aa5148e10884da87db0fb40a7446388c6148c3bb40b7832a02da1b3c06310610a1614283668117008c045445380aa114a016c1610059169616487bc88b311641e1455b8542222a2a6c8c908de243229ec0e50331149e008800d008906de0db8217130d142e070835e885b006403180e1061621f412fc25f1359105e440842287470cec178437787320b042d2436f87061efa12fc0eb00c6097c4b142f385e60c821b3c49d04490d0e01381088637076c0f08760862b0ef42114311832a0b460ef81dd03190b2e04785648473006c18587cc8463006c00a40ad804202b20f2c0d10ae1059603a821300f50196017840b02ca019446888a280cb00bc45087db0fbe102c11880a300ca227c068833705e207944e8883b1152037c21d855a846322840138817019e213c44f89b712290796128800712a902d6031823101690766205891b121d06961a08367136505c6459837f117500de0d08191006d059646e888e805f0594013880f005e05944ab8860805f00bc0b280270946218c205817110ba1a3442f41718816006c164830b02e220a4128885e82e3018c4d880e10a1613120b2c02f123e009c0ec881d02e2206406881e5103e250c1cf802710320f2404f895d00020c440b280a3032e18ac06f810d0f9220320b2c0270f4a1e9c11b8193021a0dd437c816500260b540d241d9804e247c01781d910320794251881e83cb009c205868d10350766013891f005e0c2c48783a7077a207c2058417094e0d744e18379101a262440d41a584662212032c1a1032201920c3c0c3107105c6013893880cb006c07588e70616243c1f783b907ee07241b28267097a019403d416b81d613241858364810b129c1aa405788760732017c057010a00bc0b5817112920b4c1d3891f10c2064c3e54171922622ba0b5c027103e009c4a4881d03260b4c1d387ca82cb088c407881901a2203407688cd06de18ac2168632805f015c0b282c9005e0b420b2c057010a009c407881f02ca26f40514165804e033c4a4881d086e009c0868193044610a425384bf049e0a7c41140e380c602d2042c8dd00af2154013891f102900de0718186804f009c4008057004e008401b89a7090a121c3ef87f50b6e1fba01bc027006e1f52013c0370042021401380ad0fad009e0138085114d009e013808510ca22e438d896910890216042815d8042005c47640ad803223b2042c027015a0214450410d83260762042c027015a057402b8021134e1c6c00b885b1076030c0788383034202141d1810d0726227c1a0854d06ee10b42188728821b008402b81a1002e0214098885b0706030c48787f9074e028c078813d028202bc0ac8239021a249a0aec037111d009e00b802100ae069422980270a8205c4435893a815b1b7442f871b00ae008438c89a70dba22d41e48017107e030c0d08085074602b41c988ab071216f2056c02100ae068402980ef002e021409881330fd21fb448787f9074e028c1e4813d0282257404f815902ca05740f28315063600040b580ad04fa0bbc1a18527059614f236ec71b0e32015c01089a70dba25ac43046dd8042015c4d3896b0db91fe618589088e37008400b8063002a008402b81a1026625e238cc02100ae06840298017010a04cc38d80370e32224a38dc05712ed1c6601b88550def25a441b45b787920c5c2db4549881623421d8c3b10752152236ec96910811a46244878e898f0c5c3c1408381060c82228c3970f250ebe15881c686eb06844a040818e321a441ef871a806f00dc02b8453059a0dd404041c78342071a1bac17505cd075e22688e082d727044ba405180a202fa089c3ab11a500de0d0802100ae014c01b817102d605d44a481a113ae237445e88610fea22d4169819303b224cc1d78223018602ba01bc057124e237402b82cd01020b9c08987f90042068402980ef13ae00dc0428133014224cc4318843114a0dd445b4081834211440eb82cd098e053c04044c7898e11460eb88dd138902060c981d913ae020436e86f90526111c22884810dfe0f1437e84330dee0f6c40544c78042015c022800d12810d8e26483628103008402b8053032607640c48291001a020225ec4bd098d24f61c588aa860f0c1c03280748ed71db43b583df0d7509be13780788f93088c4a74187845e061a3d4c93d0f5112e6186836509721f224dec1971379278e0c9842893c30354480c4af1201277e099818e93bb01ec409807484bf097c03d47cb886e109a004c017008a1f2c00449db81be17d2107c1db041d276621d82b30399275e0ee81df031d275606a80c91079274e256898a93a312ac4c549cf8026003403d49cd936221120e3c191038d272e15881910399272606180f10f65271e4b6835c86c7038c1b149c381c20d92084c10911ba21da084c1091386237440f81610dc2239404682f905fe22bc01880e700fb000c03e49c391ba270c4e2c9491179270e46e81090ff21fdc4dac0550042114c0bb816f063e014c494893b81160bce18e844d05e61f1c4c880e503d50ece04786e0805f00bc49d410985a623941d989c305f20bfc457810901462426075890892d30e0c4c4490986be26d41b24331864625a2084c0cf021203bc4d8884301e222da084c29b02120cc448449c38766218a4dbc0ef01e2) (q (ReplayFast.packedGroup 6 0x83a0a4c1490376055c03582630382048c1cc41cb8c6208340e58714841b0d341a5870281530a340544149837601ac10982b5014a00fc0a4826303810756099818c83970d2438441c18b221654197858c83470334403414980d60ad4154851300d6098c0d1815307ba09940ab825501c605220a9c48502a5068e20181cb02a7054c10741878812233c2004151851205420abc06b04ca099c0388364829b0b0c22181ff02f61da209ac2890315012e0ed820f009604d400a41498ad202f629d80bd01a220b205ec0cb0a7502a61078481090e0aac3d88809015202f207bc18710ad035e035826704c610aa066c1a30df102a606680d7015215c427a857881af167c27a8598819b15fc27a8584817b15dc2ce80a90b0502060918513058501ae03580810292053430f40818426136c05e8213010201ac0ff82bb023604640908123057a17d40388361019a143c27080d70346166c12188330152160206bc213010201ac0ff80cd057a143c109808100d607fc15d81210b8d033606680d70426020403581ff057604842fa859d0426020403581ff0576048409185f5065e166206bc0cd0426020403581ff0576048c05e82bd09ce04640908157069a119c12180f70a9e147c06b419f8506089a06bc10501ae02a41b4857e82af084c040806b03fe0aec09081230b820334040821300d607fc15d812106d50336109808100d607fc15d812100e216c4109808100d607fc15d811b024601c41b081210b5e02f4109808100d607fc15d811b023217d4038834b019a1a1439a80a90486138441940cd817a0d2c109808100d607fc15e84e7057604642fa807108be03340ab83df033e090c051419f80e2054c39841578242139c1a5845f08f6151429f859701ef090c41540cd8cf61a9c14180a90486126c2a9882a817b02f4040806b042607fc15d81210236048c03880f70ae102f6109808100d607fc15e82bb02360484287857480d703341ec8215019a020403583d9042605ea035c0cd00d602f4040878d02ae0adc01d812100b905d60108052819b204c3b381d500d602f41468071019a0dc4106819f0cc903de1b6856c819b1d9c03885f5051a0704066827d051602f4035821307b607541568081055e02740f581990582117428a843502f60d840ba837107aa0d1c2fe865d0cb203dc30743d58bfe199430880f70cd10d1e1a388ac86e3196c333832f0ced0abe0358071017a033410980a511960abc1b842ad8c6a18dc197863b0c72143c09441d580d602f4066828b03820a3404085f502460ab416084e70a2218e4109807104fa220433981d50c86180433686570cd60f5407b86130b7a00fc32841d584fa19cc23286710c8a180c33a80f70c2a16f401c857481ef126c0ea80f687b701c405e806b010218941ed862f065e18a4156862c87c300e405243db8c5a15a4287812105810f5623084670ced0dc62b681290dbd0db61978576841b13d4275867881ef051423e820d08f6150c29685510a4a08a407b8496856f15cc2bb83e10acd0ab6091894482af055c32840c18516138205ec0cd051617d406084e1017a020409182c10a2607042fa8213104a23ec44084e4817b0304066828b0bea01c410982ad09c202f441241a38182068c36e42ad8bea0a34066828b02420abc156812900e20ada1b5c32f0b950ade06084e1056e0aac35e844d08aa13341b585990b5e15fc2e080a9069a090c419436b86d60db42e6832f0b650dae2bd8369865e160a155c3710556161c1b4857c856f212405142ad818201c410980bc85570dac1b685ba819b084c06641c184260a24066c0cd041d06fe08c828b0205067e27486688103084c0f584470bea076c04082b7033e277a040c0810376084c0f58447037e083c15580270dcd06fe29980288373054c14641758c7e191c1978640819b111c0f540bd89b60d82040c081037206fc2fa818a810302042fa8071042614d423a847108ee01ac05e89630ca60d8409180cd081205d405240c590a2028a05ec53508ee01ac0348471010217d41568121038206f42048623017a0312156c535088e0ab415581190052083a156c06b0a6a111c2fa821303b60f5415683db01490f5637583d50ad50f6e2a0800886e3170c2da83710afd03360668835019e20b2066c0c90186214a062c0c510a620d4063888c818b031441680cd10d1031606980c510950a36241828d041d0556144848502aa083a1eac28b0556138441241c3824602920ddc03b1195055e30683e10ca902062fa83db04260f6404081c3037605fc01f86fa810301ac10981eb0896267c3b3888107b20f541ee81bf0102055c05143db842601a40378767110217d42f5815307ba06fc0dc890b0266187a0abc15707b60f8434941578e4a18bc12186e882a7054c0ab43dd8c560f743cb45f5850e084c0f58449124a01ac32782bb023217d2327c287042607ac223820f033e1c6409081190c9d1c6610980270149055e0ab861e83470d341a585ae805300a40d180528df31b742b883470ad91b762bc85b106921702327c02900a518c63148631068e189230fc06f134917ae0a6864e850b17ac1424495842a1254237861e8b1f06642c746cf867624b431e448d891a232423584228c9f052400a43238e9e1d0419187468c5718ac36783db0da118ae1f083df0f2916f60ff81f102f1) (ReplayFast.packedGroup 6 0x18c00a426389ce0e5a12fc2ed00ba16b212dc3bb097109561c885be849310dc0e6c19300b204341ba81a10022073402982b1085203e44b04247896e145a0c3c23d030d090e18b85b8804700641728055004606a60d480fd03a908fe172876484630edc0a0422b8332164a113c765007a1b22112c109113908660698934842b06544c14209841221ec14f80a2842712cc47a40478016011a107c4a7086a0c52040c195010102863e38205014226ba104c29b0ab5081e2608435085102f629580bc83fb0e9c20941fb845606a40c541f9802601843c341ef8792058c36841e7886a13920eec3a7098210aa04cc0d5126d002604c800883b7018c11840d981b213820eac05502e9072e1c985be838b227c1bd88a08387106c21e41c1842222020dfc18f04b606220ddc2b50a3106e60fa8910835f09c426d41a383ee080c15d419f90ea21bc1e48878830f09fc151816f893609fc11e822482bb08640e1415788d6055a032c10500c9041e10f88d681b707cc2f94095864a239203fc07f020e025205bc0db01f202da0abc50500e1055638f872309de1c4a0a9c1a1009105461f4839e829b01fc14085248293039c438413591be1092094c129040e079a094c4d30a41048614d81b482371e3c3c884f70ea10466464846f05b9045607d89a881ef06544cc40e384de01d206bc01b0616097a022c3f10089033609981a70311012602c804901f2003c02940c1853a06ca05ec46509320e6c22240b982fa1aea054c24706a9029621a895a8103006c23983bd05b20b74213842b06120fac25d88d480e3086c24740258d8e10a2011c071004a008c4ca4071808601140b7809a80df1f040ef81dd0342063a035c3170f1501a6034806b03be0dd43fb406b80d21ff403787db005e076c0f0806b014626343b087e280d701a403587fd08761f6c01784110562064422b844f03ba076c13a827301d2132a037c7fd01721f42035c7f30fb601a401387a512e61ff2034c06902ba07ec0f7817880d31f04034816102ba1e92034c7c10ffa01bc3fb840b082a01a414c806f03ba076c253806b014609dc07287b703de07f402587a5014a0174165406980de10f4034807101020fe428786ae81030f6405480a309ce076c05e84e703ba076c27f851301021a3c34c869d0d3e1a8c134849b08be0304303408183ba11a404086970d561b2c36c82690936185c060c34b050a12d2054c4e703b602a406085090d42020436b40c18152139c0ed80bd8d361adc040c20908c501c60348071010202a628785030d710206034806f087a01c411b83d908ae113c0ee81db0102182c35c86b70a0e134435a835b065e1ac2040c23709ce07e40f781dd03b613fc284851305761b6c35686a10dae1b3411f87770c32150c08a8551133619f2038c23703f207bc038850f0a260aec0ee81db01021a6434e869f0486181c19a811b0ba1020612082490d521aac304811b066a174a038c1dd03b61a6c12086a480df0c444eb82d10146066c20f81af03ba076c482806b83ba076c11e82470d3101a621f88030f8207e40f781dd03b60c4416882bd0146107c14e869b0d4a090435c404b868602b43e840098012232c0048213014a01ac15a82a70232012c131826504aa099c27081d50151002604e802101020024109806900de00541d08071009601ac06b85e7056602f423b826304ca095413380e3018200fc0668151031503360d180cd090e1f140b185ee81c70204004806900de0054025806b01ae02f4131825504ce038c28a81d50519038e1f883ef0a4d0206004821300d201bc00a83a100e2035c23b8081007603040718435078d038e02580bd00d6099c28a81b9080d035e03582550426098c01381350585012e0258123072d012e090804b0a02144c03880bd00d60954133823701c6035c2a1852d02520d343d080f70e7104a63c08733093a26040cf80a7037e1a0a071c79d069a1df206bc1210096144c035807104ce084c0718129069a1b0406b875e8253144c36a80d70edd038e035826700e2144c094812100960aa4273847b07be038c1a681530ef5038e289806b0552139c038826701c61dfa094c46108be1dfa090c5010a2601ac15484e704ca095411b86450cea048431c84d90866054c337412180d608dc13284e70a26084c1338255017a140432286710cea19cc2db854308be0554090861501ae194a090c77308f503de0358267046e12740cf8981014e06fc34540e380d6099c230847b07be054c3cd40d7807e070a025c15700d601a403785130552048c03880bd001211dc1318213014a164c01d803902a6101c3b588070096030616b83c4817b01ac240826304aa06ec094400980e207041098009010304841f04009829201ac0e081210012055c13182650426076c04082a5038a061c3b485ed017a188a040c14900de0b6c03581c1024200240ab80d704c6099412a82670426076c311808104aa030407180f6810304840e5808107b21da4289814c8103032c0688121010203061a1805c8103216441380c101010836145828902e902060408186838301ac13181490b1500260a481c1119600220e0c471029201ac109821509220024154850f0072054c202400988e21204035821303b6085424882b505520294107816f00110526035826304aa084c0a4848108e212440ddc2a903aa)))) (q (q (ReplayFast.packedGroup 6 0x17e4193832d0ef61acc3cc407182c625ea011c0230212224a011c8b70046076445c402380e202ac43980231036058446c88a080471fbc3f58022815701c445c88b7115621cc42f898b096212a44c680a308260e9c20580d10fd21fb41d480ab1036017447b85930ab215d4130859b02de14c447182f08157217c455801905ca0b6c17c839301560e2438940ab9156217c06887e90fda0e4c1c4827f0cc60ce413482610a521d4439b853102dd01c645b88b90a9222d202dc8ef05de0e24109405183321c82026c02500a2256427388e909ce0094028804d00b613543c9405b80e2016c273802500a2013405d8879104224ac05581d7063a131c45340ab89ce09ac15b816111ae087c3644071804a0c54028405b804a128c028c0510156016c1c088bf10f2009403884c901460a743a881570d2102ae27380d306aa22fc27382ae80b7139c05986c7004a02ac02883810992028c02d8865053e03dc210890e81ef05540ab86f080b7016c0ab820b037a0552055c4e70156034e26a80d28157139c05986c711620d5419b80ab1162129c07b877910c903de02d815702a9016e45f84e7056e16fc361805b0d92059c410405189aa0e0402840d391d20142059c381016610a2055c1970696028a038c4e70f22014405584e90f1e01c41e0842280a3139c3c988fd0d8e0142055c4e7015502ce27385bf037a02ae18480518622046a026c6c70629009605980250016139c44988b910be21cc16382a101a603dc05182c1019e169c3268051036610c4178804d0d02038442f88730542139c05180cf107e02ac127839709d60472069c0250016217c0598873054222e42738171072a22ac08e836b0ea2034426b866304da099412b87910e5a1cdc094811081670094005809b917200bc450405189ce0142012c00b0136034c01280b301ee139c10484d5070a0e5c1b540b390f2272442282a1070a139c08780a312be1eaa012c19301a6002c04d813501ee028c09284e7004a135407b80a3053e0e14067895f029219fc08086f50c660e741ac80b30dca1c9c12086ec826b064c07b80a3024a00bc26a829f070a139c13180250eaa1bcc34480f11075049614f83850f5603bc07889cc821f0e5c1b140d381360e1400584e7072a043c08e809b021e028c14f80d3019e009c483881881a7034c480410f8136002c2738395021e049426a838506e21e4a092c8b110f203444e4828d108a03bc4ed410f8016139c1ca809b070a065c09284d511620cdc26a838501a2198c1a884ed01be043c0788844824b139c1b5879305321b1c14a811b026a072204dc00b09ce219426a81250136213407b80a3058209dc028c75d09c60a4c028409b8016139c43284d50702064c04d4149804a1c5a092c4e7072a05c443284d506d61e4c27182930d8e0a5439b8791047a26ac051411d858208243a8409b804a1142005c00b0136224c0e6887301ee028c14e88f710360b4c47283a705f2039c04e82a908a5026e005809b115602dc05181cd10e6094c11182a28137002c41f88ab0136028c25784e711d218f204dc8ab032a032c072862c80170d340a484e70016028c1a380a3053a13543ae85c9024a0e043c940518d8e07c420b82ce801703dc1a6814909aa139c11480a3053a0db44f0811d00160a4c151400b81f21f9c0d5875d0e46036c44f88db1032008402a81d5041a060c0db809b00a2002c020411d8452028c14e84d509ce04741a3c4e3052623f426f86c703e211240f582ce823b0af433a875d023a1722114c4d509ce06540fd84e30e45052629b81cd09ce0d3426a822901ee028c1a2882f01920d1c1be81490ce90d1e1a681cd10da139c26a82d3074e108c363838a845307344388229039a0d1c1a684d509ce06540fd84e306c10e2e174877086fb0154271829501fa05d21a6c38b11320e6405181ab09ce0d341be839b10410df640087fd00aa039c229809d12920df445f439b91b6229a1ccc0f71132244c458438b839a21e21bec177022a07544c3812686e3138c14a89aa86db27843f1436b8f2623f43a8434b895e0d2a1b4c293052a062a1a6c34d11610d861c88792856f0adc1b084f909e61e7a1b0c2b70eba13bc3ac435b8e761db4278877086ab22c41be88b8869b278445c431189c6137c0f88449091d082e2df85c509de172203fc20b00fd04a61208128829b082c0a64081862202021a5c0d506a10d2627886fe859f0a74167417182e20d2449e885e82e305c44334349870a0df442e434790e20df443943358b8a172427485c686131e4c3c884ed0ea108ee11d80a285ef124c28b42d98b4e171427885c885a3004c17b42cf8e5e1cac120875a8597176c38f832d0e190af64ea80a2856f1e4c3c784f10ea10ad63b1899111fd0ace09e800311f10a0e2578282855f122424683910f1d099e00b8266855b0a6c3d54141859e050417c892283d307a40bd42ab81aa221a154c0770a46108a12dc019013a039c183830b121e0c7412d42a7923e2042152c0cb0d9d0a8e07c80d884a70354324422993c2028a0f6c15f035a07b412582530a62126c114428d85420e2c087428585da0b5a141c3870c790a061d2855505b902e617680b884ff034448c427784fe028a13ac27504ee207213fc20912fa213213ec3170e8909de13a8163102109d60b0816710e909be065880c84cf) (q (ReplayFast.packedGroup 6 0x1060ca8206804708bc03180df09c225fc499400b8082008c005404180161104020843d09820654066845303d2264a020c0430032002c02a802100820b9402287848083010c0348055001611041c7809d01ce010402340698016008c0518537057a01a4035c89f115a22c44b588aa80d3002c21e804308a60fb407b853703a602742208019049a01ac066817b12ce07dc1088069085601c416a88a1117222d41e4870b0e0a0c9c2ec4069803201a425b81c3050101c621586e305aa088c03c805f00e202c441d896b108101c6058884480d714dc1268043001610f422981590032107416e82f9110e228445c88b507920f9405582de80a312fc1c780478616178a021c0550016005c04e8021132e0b9c02140418a0e04ba011c02100aa005c04e89968017011c00580bb00a2006401184e702320154010837d04160cd416c84c901b6048c4b3804080a3008c27380550115002e023800b0045011e08a8055008e0b942d640478046011c27388bd091217141108494808f011c08a886f0032008c273805105ca21d408c848910e601c4035405180a2239c08a4051808e21c401189d110f1011e04e811503a60b9400c8023008e014418584e702320b74069831d00e612242fd877d064e1e2a039c11d1169014627388ad091201dc0c08116808f0274011834500a2045425583450032139c07280b5008e0b94039407782c6038c46486d280e70e1c25584190c7a0eb442040478032139c37d876f10fe09c40398077008e0c3c265849f020e0d6a028c4e7014612b40284117807a171208ac1150686225a08ac02311ba14dc44988370682224c27381a909c6226426a85630f7902d60728063016a23a41c8847909961e42028c4cf00a102ae194834e80ff0b241d14023800a008c03f890f013a0c2c11c80e70782096c03b81f70902201409281ea80ff001401180bb013a03dc03f88b9114222d41e4805503a6249c0a780ab0f1101fe0028023013a03dc05d811500aa249c0a7807f115a227c1e483170f1101fe05d8055013a249c0a781590a6e00ac1bd8117114620ec3ec87dd019601fc44382f9064a0f9c486407f8f0617c43c48661079601fa08bc37b062e1e0c2f8878908fe0f3c1e487f11082032c330807f822e047c03f4115813a02ec01587fb117e1ffc458837b00aa249c29b88a7029e211418b80cb01ee1e0c3c485f10cc2045c08f83cd00ff1a1c3a4814d0a3a01fa045c8e904a9008e00280230252008402a8017013a249c073830711da0c744448805022a049c045820d125d04a601181290fa21f544da41298046008402a8017013a249c476817701ee04a408a89130fcd04a6010801711da014c04588e512520bfc3f3402385ce074a002c023000a21da011c129000a21ec01184c3021221b4185813581d60d92011c023000a21c419b886f0b4a21e2094c00500460424094886d0292213409a82a710dd04d6437813512d621e20a4c1491022268c437414980aa08aa09ac91d10e904a60518871066e02e61bd8098800b001408480b9112d043e0b088d9111d02e600281090046043c3e787d3068a223c05c823711320b242d2833f0826262c19e83b08173223c05c885501460664067812901c21bda094c85501460a6c447862103720c8431340b9911e14dc41b83410171043e002810f112e043c00289130449043e08480050046224444783370173169444c402d902a268c4474005805a008c05c810f000a2474011802d0172043c00282e50032218c457852f04b100164528863117a00144578383062e25c42168842800b058c12c82f9000a0e9c30e4005827a001409889b3108600840ed410f914a218c48f881e817300b405c80228203236c45240b9807e229418b80f700aa16e201fc8a51346207a016c02d007e09d405c407193420c74069861c807f043c038802d0046040407b803f08a504961c784c3037500fe01f803d0c3a0ffc12188a3075a17da080c10f00e200b416a809d01a60c7422983f5024a11dc10881c1078605ec1d08100824b0b2c29e8076823b228c08dc3170be21e2c1998774821f01c404e8019008601c2080c14b037d038e1d685e480e300b4038825e81a7113422c4071805a008c038838310c2216c043c96b10c901c6043802d0046034c038854910c901c606980e3085a01c441d40e381a60c5c4b8842d0a922112069c86111460c5c4b8842d108101c603880051365021e0118087134204041bd82f907261e0c12c831710b5021e00c802d0046021c1bd83930b7e15842f488bf02c6089a043c39310ba034c1c187130106021c0718198816709cc11d402d805a02cc011810f0236268c454411b82360c2c073838f06bd046e46d889f038a0cdc04c80a301ca01f417c8887019617b441d407d82c21b84018808d00f9043e40b811b1032043c487411b866e1694410410f874e104c410402d804602cc08d805d005a0dfc1a281ca805b008c059811b021e243c185802c8237203c4d1885a805b0e9c00d805d021e239c1fb811d011a020c016805d102e046c18b80d70b1d0476262811b011e05842b2411b8706205c4c4880c821f227c48f881882030e4c06940438042015402140f7864207d417940b381660b9402a85ac81a7217444f8383098d02ce48e80b310ba0b94011839307061d92059c02306f60e4c11f40ab807e) (ReplayFast.packedGroup 6 0xd2003c24d004e001c018881e800f093400380359076268c41f400780b20ac40e381a1032203940038035059202da01ac0fb01fa06ac03780270fbe231c1768622802314dc12680a3004e00d4008881f0172206a01ac8c3017222e2008c011116e20fc01a88a0802309341bd89a301322292003c0530022063c11180b7000e253a021c06b00b2015402582bd0036016401381cd0086128c21c82ed01121534474839105ae01b4195404b8096009c05a891300e7223c4d188928097012c035c1970562016401381cd06ea03340e384370026003410e812902fd012e00185371226225c44c8837111e00d6205807e800701640e68193021a010c21b80f900e50006000800310e21f9c45887e3009600d4010826700d622bc03c80a9014501e6053885d0fc21f9414d87a3024206cc0ce88ab023e104c156813901e60452035c035009622c403c80bb00d501e62f68891058e00841338131002e018c438885d0fc21f94051829b0f4622ac08f833f055a044407a80f3011a02440a0889f076a0eac18b854711ca0b7c0a388828097217441e889f12d222aa01ac85d1032023c40c86e110e1000e0008081000201e400180350096021404f8801004201f40458844815304cc011407d80fa229a04fc0350006027c04280790bda02a406883890162152442082e508260e9c17a40b1867615241a782f90b4a104c1d3898f05ca228a054c843114a25a445b409f80f200d4084800311321f540258021013e022c41b409f8676225c2d2888e810b01e401a804b0006219443187bb00420214414808b804604cc13340858676169442d403580ba000c01a8389010a037c0924085810a208448f88a6810b017403c8389072609342ab80b7103e17a440d407980f2020642680030bda21bc4398969105d01e6042800300f2229c2f6884500fb25a445c40798102000c042807d0176065406683d70bda01e4420883b12d620fa03cc39306760e24388855d05e210bc03c88f3116901f603e8913113101f600b802111da0654066809f004607ec1c4808b122620dc44a88f312de066c17c818900fa062a04fc7d5127e1f7a045c3d9032a03340fd80d1002e008447683890822008c091833b12261f3c3e9888f059225bc17882f905f60c04206840f0116146c09881070a72078c11840818006021404f805d01020bb413a894a810302041d987a6813f244c04bc8150127247c447408590ca00d404280bb10c2217c4b5885a810b244c42a4035806a203a02dc8b5108225a445140038006028c042884d00b621da042c0a3010a0e24049855f1185024e14d8389131a229445b81b3066e1a3418b80da810b21944c688628007028c0498003102221e4437893f10da02ec43a896b10e5000e0428021002e23b405187a31226000c1c4829b055a0444077808d012e02ec04f8267026e02a43f787df0fea25ac40040a980c602fc111823304961554491409f81da0e2405187a302220e4c126864b04fe06e419383210cbd025e1c48899111e224c0a583370d1a0dcc21889208007219442a885b017621840b1809f079225740da800307ca04ec19283290151021605187a30126244c407805d104220541c4829b06ee021406340938126213448f886e8127086401ac16111b2216a000c00100160472000c0970162002c000881f10420afc406833b0063169440b400181aa000443b8031057e20ba018c33b0b4a21ba000c2bf0002236c41d4001820a058406588d9006a00c44528093054a00044e8814911ed02de178840b028a22da04bc0b1012e02dc06980cb01ca1f0c00580c8816f02dc41740978162002c0728097021e040405b826e82031e9c064c1950102040204bc097027a002c05b81950f5e0584040817d0d2a03240ee8440827b025c06580e500160654080808111b61f7a080c27502fa181204bc097016e048a04bc0e50016032c48987d10faa05840ca81fb0c0a033404b8179042e08442e7827b094e0a92058c0b10146002c09e800b023a002c080898d103d0406080898d10ed04064c681008163002c058813d904203561cd8878810b0ef421a890d010a0c52064c161056502c6005811d01460324058800b018e0ef448682f90556206a063c81704ea250c40e83a707c502c605180b1018e00744d188f910e5031e29b883a8163035419d8283016221ec437801d05c6031c107819e81630cec0b088d901622282064c00b01920476438881911b6227a064c0c9021f244c08e40c99226043c43640b181920dec155863d05f224341d38143016204f20a5c893062e223a0a4c187129d05164d188a4825f002c40d412981ca261201cc5690c42186c01c81ad0c09020e18e8083060d049e0b188a2824b0e4c0f24123907624fc41b40d780360c2c070806301ae27744e1411f87060e24455410b819e042a08ec00b102901e61c18078822f04cc4b24115828a07b2083c1df056903de0f081f881c71b1c1ae40db88620dca069c91310d9031e1a9818506a1030640a8949103902d640f88dd102902c6120899c8157028c42684350182219a04ec00b1099022e0c68951002901f6050825d056901e606387b512e203c4198407791ca0be4073807c80e7258411a81d1085501c625f843913c501a6185850a80ab03e40214047826e0622022c01b121a0b5c1de82ec808706841ba801100a5))) (q (ReplayFast.packedGroup 6 0x6400080510046006400f8821103a110401084d50326045c40b836907ae0f2438e402380322074011802109120734246817d04ea1b4a011c01900a20002010c8230012219c005c0270015007e097802710350066004880e802f001400ac30b000100260008009000a0414185896d000d002608280290012041440d8817062e035c4d882e900ba02242d54009901a206c4b48816800f005400388550faa1f4400b81a70012007c44b8019004620da00cc8990816006200fc017033621b442a8007032a06c40d981630542225444d80a50001002600b819b001221b200bc00710aa005c0c58195112e277c04b889908161f543e88023106e00660d28892802f21540038017044608bc41b80af1125005e06185ed106d001e003886d002b009c40a809310a9001e051800705f2215406780151122253444940158146033c00a8043106d00564d880ef1262224a004c8f11029001e0028073102900160008015001200ec00280270016005c00c80e11052009c003401980120064002801701c220fc00f8836803300540138009000a00ec0038017804e002c1a1889710aa2264449840b01c2069441b4015803200260028015004e002c42a803d106e030c004805f12aa224a00ac0010686002401e803b000a009c00580150f7620a40038195048a03da00ac343007a007c1a1803d0012004c0028365099212fc3d4841f004a22ea004c009068600f4013800b002a1eec00f87ee802b00241a180170002008400a813302ca23b43e38929040a26ac4ee83648013005c03a800100f600240b28021007a23b43e3803b000a009c00588550faa20dc49480c3007206bc1b2403d8042005c47687c7000a099c031816500020d9c01e83430faa152a01ec9cf13720c340f5403b804e027401d801710e600f40008041138603844ee4041804e21cc002886d0686007c04e403d80be018c4d9882e80770014013886d068606540fd80cd0f8601bc050801981d60002002c00100320b5c1728005007607d4013800b04020b0c00c8119004e110400584e3072e0adc45488c1117625ac462403b89ce001400c82d705ca009c02584bf06ca07d430e80eb11022642002c01905ae0b9401380050076139c02584bf06b900ee00c82d705ca04640138441000a0114190800b01c6122c01d820d00d20adc43388a9108e25a445d4005804e002c1cb800509ce006416b82e5004e01f2002c04503e2006416b82e50c3a009c0518067009e0c84002804b0782124c01e82990082016c20e828f02ea00ec03c4041840602b430e83c103e2006416b82e50926254c029403d83e2006416b82e50c3a013c033802700960f042498203015a07fc0bd84bf0d8a00f40208289050e140425282e105a2063a020c04100fe0b1201ec01905ae0b94033804f000a07c430e802700960f0424981ff02f6144c162803d00ff049c4374005809e019c051801905ae0b9430e81f1004e0a2c14b8291000a012c02dc5071102016a002c005097e0f0417b404f804e002c1cb404580320b5c17280270016011402784e7058209dc22081190e860e5c013800b09ce0b0413b8759065e1d42033c0270016098a027c0270016013c216810280b7107428986e2809f011402780a3004e21bc005885b0536006416b82e5024e009c0da886e809f0c8403f804500320b5c17280270016013c02d80a3004e0a6c4398969085a20ba027c01905ae0b94013800b009e016e430808710bd013e00c82d705ca187405680270016020404284bf02a200f402081a31206144415d8501042e013c02d831710e607bc45c405b8f120f2408d88b8809f016c033856e8083010418b8748808322d445c83c90ead00f600c82d705ca009c289850d008205d401e803b058a013c18b887302c622d2027c74b0bbe0ccc39e4041809e0102042c2e5004e012a040c027001602140408383116a022c236849303e61b1419183c91171022e245803b0081021648182bb0436122a040c73f0e8a0c94193875307a6178203fc045004e002c160827710ce22a4190839711760e0c13e4045808a03ac1af407d82d6012a03cc07900fa0c9c19285dc80fb1754196870680f3175c38783330e010116013800b072e130c09a40418b4216a419285a2803f041400f80790189007e1c180ff058e01144228027067e20bc4a48841008203d4079807901460a6c08880910f5a20ec2a388e505a6007c17e8303022501e64df800080830ab43d980a30082211a036c845005e20ea035c3450001015603288a6808f011c22d405385c21374123404b887a0012022c38301e225c419888e4800f002c051800710aa010e1b78892800f028c00589490086217c45a829b000e0b041cb88bb071a0094378841f138d010e051836f0682252407f82c7001621943dc886104a2001c1608277072e219c0da8381004a13540ad815f0de202ac20e837309f606743a68319062602f2003c94703cd00060008007113e009c40c89a31155000e03580028063230c01788a4800f00040038031006b0044014891f114e01944524031800e00a400880d11226247c4478027008a0be4443809a8053009c410802f102d0046432802f10b5001e02c81ab00de009c02180110562001c07c80d9045a00a409f87a70fde268c3ef4007808600440138007104222e44d188a6800f009c003826f0196) (q (ReplayFast.packedGroup 5 0x140084003800e00240158939000e002400288a302d20414015800305d600342c44007800a228c42d800b05da239c4a4888e800b001c002891f0011003e18d88e70036039c00582ed0106239c48783f307721044185801b01ce002c1b286bf12a600dc25e801913ba003c009806100f2187c0ae80b2800f002c00a88db001600544d1801e800b007400288db002900160028017000d0016002801511b60072002c96d0009000e001805c803f000c439401d8006213200cc00303310046001886e801b05f4001c019000610dc0e6801f0039000e01382ed0006000400a88e7113222544b9888e8007003400c82cd003a000c008400d801a009c00a8845108225cc41d401f803e00460148010803b22e40138015005e00640008437003a224c01282d311760e9c272401d89460066018802d006a22e400087ef00b206ac0378023004e00540d088a1003a00840c880a313a622ec15c838f087600640e74021805a00d40d080311172016401180210146274c45d82b900ad00860168035034200c40008059056200841d780e913b20fec1fe88bb04f21bf41a486ee806300b445c8027002a00be45a8973114100b60138015134600b4018802910b500b6011802f114e102c016800101ce0c2c4758364805b008c46e8027005900c6006883b005f009c4d180148053030c01389170029008e45b8027007d006602c802700320052010c1a100b2272a00fc00d00d900660ac817302da00cc18f812c801b006407c802f00020384006801901f2001c2f680a30052009c175801100460a7c06783d1004900664d88000801b14dc0148027002a0044006803112ae0082006c01f0032068401481ab00de009c1ba810d032600341198473008e0c1414240298002054c014403786ae12841df82dc805300a421b8034805300440148027002a0e5c04d891f006d00be01488c5005e22a201bc011005222a4026803080530004014803906f2035c0038071006e028c4d880ef004e005446e8863011e042a018c055006100e601480e11376035c01180068053016407c82b9000203741c7812a804723740184021917a019445f401f80d622c4017889e80331f7c0178800802b208400c801f0212205440f801503fa243200ac019003e005408488148033007c40f800103420064024880d102e208440d83410b49007e011800100122084407801f007200a407488890042009426a8215032a0fbc13c86fe805300e440a8029102200244078001014600ec4448021053a2084004880f003e008426a8537101a0d041c084fd012a0dca01dc009101e039c00040398002256401140298012203c12480238182) (ReplayFast.packedGroup 1 0x1000a004442d83b3001100060008005000e223c00187df12b2003c452400780160054002801100ee0002001c0010006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14453 : (runProg 6 (evenMask 217) (s14453,get4 s14453 0) p14453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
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
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h36 h38 h44 h56 h71 h74 h82 h85 h103 h104 h108
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u134 := (R (R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u22 22) u38 38)
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u40 := (R (R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56) u168 168)
  have u132 := (R Z3352 u196 196)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s14453 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z6624 u40 40) u104 104) u119 119),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u91 Z1388 91),Z2694,Z5067⟩,⟨⟨(R u91 Z544 91),(R (R Z7706 u40 40) u104 104),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u27 Z1559 27),(R u121 (R u91 Z3029 91) 121),(R Z5264 u56 56)⟩,⟨(R u71 Z764 71),(R u44 Z2129 44),Z3300,(R Z5473 u22 22)⟩,⟨(R Z1041 u82 82),(R u44 Z2441 44),(R (R Z4780 u8 8) u56 56),(R Z5813 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z6861 u40 40) u104 104) u119 119),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 Z1430 91),Z2797,(R Z5091 u22 22)⟩,⟨⟨(R u74 Z605 74),(R (R (R (R Z7771 u40 40) u99 99) u104 104) u111 111),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1626,(R u121 Z3138 121),Z5350⟩,⟨Z820,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3563,(R (R Z5504 u22 22) u56 56)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R u121 Z2523 121),(R Z4850 u8 8),(R Z5871 u56 56)⟩⟩,⟨⟨⟨Z188,(R (R Z7373 u40 40) u104 104),Z188,Z188⟩,Z1507,(R (R Z2910 u104 104) u119 119),Z5131⟩,⟨⟨Z671,(R (R Z7814 u40 40) u104 104),Z671,Z671⟩,Z1656,Z3199,(R Z5386 u56 56)⟩,⟨(R (R (R u18 (R Z908 u2 2) 18) u22 22) u146 146),(R u37 Z2291 37),Z3841,Z5720⟩,⟨Z1244,Z2584,(R Z4887 u8 8),(R (R Z6462 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z7464 u40 40) u104 104),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1534,(R u57 Z2949 57),(R Z5168 u56 56)⟩,⟨(R u74 Z704 74),(R (R (R Z1787 u36 36) u39 39) u163 163),(R Z3260 u111 111),(R Z5432 u22 22)⟩,⟨(R u18 Z1001 18),(R Z2378 u109 109),(R Z4659 u56 56),(R Z5761 u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z2662,Z5005,(R (R Z6605 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6688 u111 111),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z1398 27),Z2699,Z5076⟩,⟨⟨(R u91 Z557 91),(R (R (R Z7710 u40 40) u104 104) u119 119),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1584 91),(R u44 Z3069 44),Z5297⟩,⟨(R (R Z798 u8 8) u144 144),(R u74 Z2152 74),Z3305,(R Z5479 u22 22)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R u44 Z2448 44),(R (R Z4789 u8 8) u36 36),(R Z5828 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z7299 u40 40) u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1473 u21 21),(R (R Z2803 u102 102) u117 117),(R Z5095 u22 22)⟩,⟨⟨Z621,(R (R (R Z7775 u40 40) u99 99) u104 104),Z621,Z621⟩,Z1636,Z3166,Z5356⟩,⟨Z825,(R u44 Z2229 44),Z3575,Z5567⟩,⟨(R u85 (R u71 Z1188 71) 85),(R u18 Z2548 18),(R Z4856 u8 8),Z6245⟩⟩,⟨⟨⟨Z192,(R Z7383 u111 111),Z192,Z192⟩,Z1519,(R u121 Z2931 121),(R Z5138 u36 36)⟩,⟨(R u6 Z679 6),(R u37 (R u1 Z1672 1) 37),Z3204,(R Z5399 u56 56)⟩,⟨(R u91 Z964 91),Z2342,Z3873,(R Z5728 u56 56)⟩,⟨Z1249,Z2600,(R (R Z4900 u8 8) u56 56),(R (R Z6502 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 Z488 74),Z7475,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1540,(R u57 Z2953 57),Z5177⟩,⟨Z713,(R (R (R Z1866 u99 99) u104 104) u108 108),Z3265,(R Z5451 u22 22)⟩,⟨Z1008,Z2388,(R (R Z4753 u8 8) u22 22),(R (R Z5775 u36 36) u56 56)⟩,⟨(R u74 Z1345 74),Z2676,Z5021,(R (R (R Z6609 u40 40) u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6821 u40 40) u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z1422 91),Z2753,Z5081⟩,⟨⟨(R u44 Z584 44),(R (R Z7742 u40 40) u104 104),(R u44 Z584 44),(R u44 Z584 44)⟩,(R u91 Z1591 91),(R Z3101 u108 108),(R Z5321 u22 22)⟩,⟨(R (R Z803 u8 8) u144 144),Z2170,Z3309,(R Z5489 u22 22)⟩,⟨(R u85 Z1123 85),(R (R (R Z2482 u104 104) u108 108) u111 111),(R (R Z4806 u8 8) u22 22),(R Z5848 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R Z7345 u40 40) u104 104),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,Z1483,Z2821,(R Z5100 u22 22)⟩,⟨⟨(R (R Z643 u5 5) u141 141),(R (R (R Z7806 u40 40) u104 104) u119 119),(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,Z1646,Z3175,Z5364⟩,⟨Z830,(R u44 Z2236 44),Z3593,Z5675⟩,⟨(R (R (R (R Z1224 u8 8) u22 22) u56 56) u152 152),(R u18 Z2559 18),(R Z4874 u8 8),(R Z6276 u111 111)⟩⟩,⟨⟨⟨(R u103 (R u71 Z346 71) 103),Z7438,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,(R (R Z1525 u22 22) u158 158),(R u121 Z2936 121),(R Z5151 u36 36)⟩,⟨(R u6 Z686 6),(R (R (R (R Z1734 u2 2) u36 36) u38 38) u162 162),Z3209,(R Z5408 u56 56)⟩,⟨(R u91 Z973 91),(R (R Z2353 u38 38) u174 174),Z3880,(R Z5734 u56 56)⟩,⟨Z1254,(R (R Z2641 u99 99) u119 119),Z4939,(R (R Z6538 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R (R Z7661 u40 40) u104 104),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1544,(R u121 Z2976 121),(R Z5187 u56 56)⟩,⟨Z728,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),Z3271,(R Z5457 u22 22)⟩,⟨Z1032,Z2401,(R Z4761 u8 8),(R (R Z5785 u36 36) u56 56)⟩,⟨(R u91 Z1379 91),Z2686,(R Z5032 u56 56),(R (R Z6613 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z6857 u40 40) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1426 91),(R (R (R (R Z2779 u22 22) u38 38) u56 56) u182 182),Z5086⟩,⟨⟨(R u74 Z593 74),(R (R (R Z7746 u40 40) u104 104) u119 119),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1606,(R u57 Z3110 57),Z5340⟩,⟨Z809,(R u44 Z2177 44),Z3316,(R Z5494 u22 22)⟩,⟨(R (R Z1147 u70 70) u82 82),(R (R Z2487 u104 104) u108 108),(R Z4842 u8 8),(R Z5863 u56 56)⟩⟩,⟨⟨⟨Z184,Z7356,Z184,Z184⟩,Z1501,Z2900,(R Z5111 u56 56)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R (R Z7810 u40 40) u104 104) u111 111) u119 119),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1652,Z3192,Z5371⟩,⟨(R u18 Z898 18),(R u37 Z2281 37),Z3775,(R Z5703 u56 56)⟩,⟨Z1236,Z2570,(R (R Z4879 u8 8) u56 56),(R (R Z6319 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z387 71),Z7449,(R u71 Z387 71),(R u71 Z387 71)⟩,Z1530,(R u121 Z2942 121),Z5162⟩,⟨(R u74 Z698 74),(R (R Z1761 u97 97) u102 102),Z3233,Z5416⟩,⟨Z989,Z2371,(R (R Z4035 u8 8) u56 56),(R Z5747 u56 56)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2647,(R Z4961 u22 22),(R (R (R Z6569 u40 40) u99 99) u104 104)⟩⟩,⟨⟨⟨(R u74 Z509 74),(R (R (R Z7665 u40 40) u104 104) u119 119),(R u74 Z509 74),(R u74 Z509 74)⟩,Z1550,(R u121 Z2982 121),Z5191⟩,⟨(R u71 Z752 71),Z2117,Z3283,(R (R Z5468 u22 22) u36 36)⟩,⟨(R Z1036 u82 82),Z2435,(R Z4766 u8 8),Z5799⟩,⟨(R u91 Z1383 91),Z2690,(R Z5047 u56 56),(R (R Z6620 u40 40) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6626 u40 40) u104 104),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z1389 91),Z2695,(R Z5069 u56 56)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7707 u40 40) u104 104) u111 111),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u27 Z1565 27),(R u121 (R u91 Z3038 91) 121),(R Z5281 u56 56)⟩,⟨(R Z773 u111 111),(R u44 Z2131 44),Z3301,(R Z5474 u22 22)⟩,⟨(R u85 Z1070 85),(R u44 Z2442 44),(R Z4781 u8 8),(R Z5819 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6862 u40 40) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1447,(R (R Z2800 u102 102) u117 117),(R (R Z5092 u22 22) u36 36)⟩,⟨⟨Z608,(R (R (R Z7772 u40 40) u99 99) u104 104),Z608,Z608⟩,Z1629,(R u121 Z3144 121),Z5351⟩,⟨Z822,(R u44 Z2224 44),Z3564,(R (R Z5505 u22 22) u56 56)⟩,⟨(R u71 Z1180 71),(R u121 Z2529 121),(R Z4851 u8 8),Z5894⟩⟩,⟨⟨⟨Z189,(R (R Z7374 u40 40) u104 104),Z189,Z189⟩,Z1510,(R Z2911 u104 104),Z5132⟩,⟨⟨(R u6 Z673 6),(R (R (R Z7815 u40 40) u104 104) u119 119),(R u6 Z673 6),(R u6 Z673 6)⟩,Z1657,Z3200,Z5387⟩,⟨(R (R (R u18 (R Z909 u2 2) 18) u22 22) u146 146),(R u37 Z2296 37),Z3858,(R Z5721 u56 56)⟩,⟨Z1245,(R Z2589 u82 82),(R Z4888 u8 8),(R (R Z6464 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z7465 u40 40) u104 104),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,Z1537,(R u57 Z2950 57),(R Z5174 u56 56)⟩,⟨Z707,(R (R (R Z1788 u36 36) u39 39) u163 163),(R (R Z3262 u111 111) u119 119),(R Z5441 u22 22)⟩,⟨(R u18 Z1002 18),(R (R Z2379 u102 102) u109 109),(R Z4719 u56 56),(R Z5765 u36 36)⟩,⟨Z1307,(R (R (R Z2670 u36 36) u56 56) u180 180),(R Z5013 u36 36),(R (R Z6606 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6696 u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z1400 27),(R u37 Z2703 37),Z5077⟩,⟨⟨Z560,(R (R Z7711 u40 40) u104 104),Z560,Z560⟩,(R u91 Z1585 91),Z3074,(R Z5308 u56 56)⟩,⟨(R (R Z799 u8 8) u144 144),(R u74 Z2161 74),Z3306,(R Z5483 u22 22)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2451,(R (R (R Z4803 u8 8) u22 22) u36 36),(R Z5832 u56 56)⟩⟩,⟨⟨⟨Z141,Z7301,Z141,Z141⟩,(R u85 Z1475 85),(R (R Z2804 u102 102) u117 117),(R Z5097 u22 22)⟩,⟨⟨Z634,(R (R (R Z7803 u40 40) u104 104) u111 111),Z634,Z634⟩,Z1640,Z3172,Z5360⟩,⟨Z827,(R u44 Z2230 44),Z3579,(R Z5604 u56 56)⟩,⟨Z1201,(R u18 Z2551 18),(R (R Z4860 u8 8) u36 36),(R (R Z6261 u40 40) u104 104)⟩⟩,⟨⟨⟨Z193,Z7384,Z193,Z193⟩,(R (R Z1521 u22 22) u158 158),(R u121 Z2932 121),Z5141⟩,⟨(R u6 Z680 6),(R u37 (R u1 Z1678 1) 37),Z3205,Z5400⟩,⟨(R u91 Z967 91),Z2345,Z3874,Z5729⟩,⟨Z1250,Z2601,(R Z4901 u8 8),(R (R Z6504 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 Z497 74),(R (R Z7635 u40 40) u104 104),(R u74 Z497 74),(R u74 Z497 74)⟩,Z1541,(R u121 Z2973 121),Z5180⟩,⟨(R u74 Z716 74),(R (R Z1867 u99 99) u104 104),Z3267,(R Z5452 u22 22)⟩,⟨Z1021,Z2389,(R (R Z4758 u8 8) u36 36),(R (R Z5779 u36 36) u56 56)⟩,⟨(R Z1355 u82 82),Z2679,Z5022,(R (R (R Z6610 u40 40) u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6831 u40 40) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z1423 91),(R (R (R (R Z2776 u22 22) u38 38) u56 56) u182 182),Z5082⟩,⟨⟨(R u44 Z585 44),(R (R (R Z7743 u40 40) u104 104) u111 111),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u91 Z1592 91),(R Z3102 u108 108),(R Z5322 u22 22)⟩,⟨Z804,(R u44 Z2171 44),Z3310,(R (R Z5490 u22 22) u56 56)⟩,⟨(R u85 Z1125 85),(R (R (R Z2483 u104 104) u108 108) u111 111),(R (R (R Z4809 u8 8) u22 22) u56 56),(R Z5849 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z7347,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,(R u85 Z1493 85),Z2824,(R Z5101 u22 22)⟩,⟨⟨Z647,(R (R Z7807 u40 40) u104 104),Z647,Z647⟩,Z1647,Z3178,Z5365⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z2239 44),Z3596,(R Z5676 u56 56)⟩,⟨(R (R (R (R Z1225 u8 8) u22 22) u56 56) u152 152),(R u18 Z2560 18),(R Z4875 u8 8),Z6289⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z7440,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,(R (R Z1526 u22 22) u158 158),(R u121 Z2939 121),(R (R Z5153 u36 36) u56 56)⟩,⟨Z687,(R (R (R (R Z1735 u2 2) u36 36) u38 38) u162 162),Z3210,(R Z5412 u56 56)⟩,⟨(R u91 Z977 91),(R (R Z2354 u38 38) u174 174),Z3881,Z5735⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z2642 u119 119),Z4940,(R (R Z6539 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 Z506 74),(R (R (R Z7662 u40 40) u104 104) u111 111),(R u74 Z506 74),(R u74 Z506 74)⟩,Z1547,(R u121 Z2978 121),(R Z5188 u56 56)⟩,⟨Z731,(R u121 Z2093 121),Z3274,(R Z5462 u22 22)⟩,⟨Z1033,(R (R Z2403 u39 39) u175 175),(R Z4762 u8 8),Z5789⟩,⟨(R u91 Z1380 91),Z2687,Z5033,(R (R Z6614 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z6858 u40 40) u104 104) u111 111),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u91 Z1427 91),Z2790,(R Z5088 u22 22)⟩,⟨⟨Z596,(R (R Z7747 u40 40) u104 104),Z596,Z596⟩,Z1620,(R u57 Z3112 57),Z5341⟩,⟨Z815,(R u44 Z2179 44),Z3341,(R Z5496 u22 22)⟩,⟨Z1148,(R u57 Z2493 57),(R (R Z4845 u8 8) u56 56),(R Z5864 u56 56)⟩⟩,⟨⟨⟨Z185,(R (R (R Z7362 u40 40) u99 99) u104 104),Z185,Z185⟩,Z1503,Z2903,Z5112⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z7811 u40 40) u104 104) u111 111),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1653,Z3193,(R (R Z5378 u36 36) u56 56)⟩,⟨(R (R (R u18 (R Z904 u2 2) 18) u22 22) u146 146),(R u37 Z2285 37),Z3833,(R (R Z5713 u36 36) u56 56)⟩,⟨Z1238,Z2573,(R Z4882 u8 8),(R (R Z6320 u40 40) u104 104)⟩⟩,⟨⟨⟨Z396,(R (R (R Z7453 u40 40) u99 99) u104 104),Z396,Z396⟩,Z1531,(R u121 Z2945 121),Z5163⟩,⟨Z700,(R Z1762 u97 97),Z3234,Z5417⟩,⟨(R u18 Z990 18),Z2374,(R Z4175 u56 56),(R Z5748 u56 56)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2649,(R (R Z4962 u22 22) u56 56),(R (R (R Z6570 u40 40) u99 99) u104 104)⟩⟩,⟨⟨⟨(R u74 Z510 74),(R (R Z7666 u40 40) u104 104),(R u74 Z510 74),(R u74 Z510 74)⟩,Z1552,(R u57 (R u27 Z3003 27) 57),Z5199⟩,⟨(R u71 Z755 71),(R u44 Z2118 44),(R (R Z3288 u56 56) u192 192),(R (R (R Z5469 u22 22) u36 36) u56 56)⟩,⟨(R Z1037 u82 82),(R u44 Z2436 44),(R Z4775 u8 8),(R Z5807 u56 56)⟩,⟨(R u91 Z1384 91),Z2691,(R Z5051 u56 56),(R (R (R Z6621 u40 40) u104 104) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6628 u40 40) u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z1393 91),Z2696,(R Z5073 u22 22)⟩,⟨⟨(R u91 Z550 91),(R (R Z7708 u40 40) u104 104),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u27 Z1566 27),(R u121 (R u91 Z3040 91) 121),Z5282⟩,⟨Z777,Z2148,Z3303,(R Z5476 u22 22)⟩,⟨(R u85 Z1073 85),Z2445,(R Z4782 u8 8),Z5820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7296,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1469 u21 21),(R Z2801 u117 117),(R Z5093 u22 22)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z7773 u40 40) u99 99) u104 104),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1634,(R (R Z3155 u109 109) u117 117),Z5352⟩,⟨Z823,(R u44 Z2226 44),Z3572,(R Z5506 u22 22)⟩,⟨(R u71 Z1182 71),(R (R Z2537 u97 97) u117 117),(R Z4852 u8 8),(R (R Z5998 u40 40) u104 104)⟩⟩,⟨⟨⟨Z190,(R (R (R Z7375 u40 40) u104 104) u119 119),Z190,Z190⟩,Z1512,(R u57 Z2929 57),(R Z5134 u56 56)⟩,⟨⟨Z674,(R (R (R Z7817 u40 40) u104 104) u119 119),Z674,Z674⟩,Z1658,Z3201,Z5390⟩,⟨(R u27 Z941 27),Z2329,Z3859,Z5725⟩,⟨Z1247,(R Z2591 u82 82),(R (R Z4898 u8 8) u56 56),Z6472⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z7466 u40 40) u104 104) u119 119),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1538,(R u57 Z2951 57),Z5175⟩,⟨(R u74 Z709 74),Z1860,(R (R Z3263 u111 111) u119 119),(R Z5442 u22 22)⟩,⟨(R u18 Z1004 18),(R (R Z2380 u102 102) u109 109),(R Z4735 u8 8),(R (R Z5770 u36 36) u56 56)⟩,⟨(R u18 Z1325 18),(R (R (R Z2672 u36 36) u56 56) u180 180),(R Z5014 u36 36),(R (R Z6607 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6771 u40 40) u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z1403 27),(R u37 Z2712 37),(R Z5078 u36 36)⟩,⟨⟨Z565,Z7719,Z565,Z565⟩,(R u91 Z1586 91),(R Z3099 u108 108),(R Z5309 u56 56)⟩,⟨(R Z800 u144 144),(R u74 Z2162 74),Z3307,(R (R Z5484 u22 22) u56 56)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u44 Z2454 44),(R (R Z4804 u8 8) u22 22),(R Z5834 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z7303,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,Z1476,Z2817,(R (R Z5098 u22 22) u56 56)⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R (R Z7804 u40 40) u104 104),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,Z1641,Z3173,Z5361⟩,⟨Z828,(R u44 Z2233 44),Z3589,(R Z5634 u56 56)⟩,⟨Z1206,(R u18 Z2554 18),(R (R (R Z4864 u8 8) u36 36) u56 56),(R (R Z6263 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),(R (R Z7426 u40 40) u104 104),(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,(R (R Z1522 u22 22) u158 158),(R u121 Z2933 121),(R Z5144 u56 56)⟩,⟨Z681,Z1712,Z3207,Z5401⟩,⟨(R u91 Z970 91),Z2348,Z3875,Z5732⟩,⟨Z1251,Z2604,(R Z4902 u8 8),Z6509⟩⟩,⟨⟨⟨(R u74 Z498 74),(R (R Z7644 u40 40) u104 104),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1542,(R u121 Z2974 121),Z5182⟩,⟨(R Z721 u70 70),(R (R (R Z1869 u99 99) u104 104) u108 108),Z3268,(R Z5453 u22 22)⟩,⟨Z1022,Z2392,(R Z4759 u8 8),(R (R Z5783 u36 36) u56 56)⟩,⟨(R u27 Z1377 27),Z2680,Z5026,(R (R (R Z6611 u40 40) u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6840 u40 40) u104 104),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u91 Z1424 91),(R (R (R (R Z2777 u22 22) u38 38) u56 56) u182 182),(R Z5084 u56 56)⟩,⟨⟨(R Z586 u10 10),(R (R Z7744 u40 40) u104 104),(R Z586 u10 10),(R Z586 u10 10)⟩,(R u91 Z1597 91),(R Z3103 u108 108),(R (R Z5323 u22 22) u56 56)⟩,⟨Z806,(R u44 Z2172 44),Z3311,(R Z5492 u22 22)⟩,⟨(R u85 Z1130 85),(R (R Z2485 u104 104) u111 111),(R (R Z4810 u8 8) u22 22),(R Z5853 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z7349,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,Z1496,Z2896,Z5106⟩,⟨⟨Z656,(R (R (R Z7808 u40 40) u104 104) u111 111),Z656,Z656⟩,Z1648,Z3181,Z5366⟩,⟨(R u65 Z872 65),(R u44 Z2242 44),Z3615,Z5677⟩,⟨(R (R (R (R Z1227 u8 8) u22 22) u56 56) u152 152),(R u18 Z2561 18),(R Z4876 u8 8),(R (R Z6317 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z384 71),(R (R Z7445 u40 40) u104 104),(R u71 Z384 71),(R u71 Z384 71)⟩,Z1527,(R u121 Z2940 121),(R Z5154 u36 36)⟩,⟨(R u6 Z691 6),Z1752,Z3219,(R Z5413 u56 56)⟩,⟨(R u91 Z980 91),(R (R Z2355 u38 38) u174 174),Z3886,Z5737⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z2644 u99 99),(R Z4957 u22 22),(R (R Z6540 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 Z507 74),(R (R Z7663 u40 40) u104 104),(R u74 Z507 74),(R u74 Z507 74)⟩,Z1548,(R u121 Z2979 121),(R Z5189 u56 56)⟩,⟨Z734,(R u121 Z2106 121),Z3276,(R Z5463 u22 22)⟩,⟨Z1034,(R (R Z2404 u39 39) u175 175),(R (R Z4764 u8 8) u56 56),(R Z5792 u56 56)⟩,⟨(R u91 Z1381 91),Z2688,Z5039,(R (R Z6616 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z6859 u40 40) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1428 91),Z2792,(R Z5089 u22 22)⟩,⟨⟨(R u74 Z602 74),Z7756,(R u74 Z602 74),(R u74 Z602 74)⟩,Z1621,(R u57 Z3118 57),Z5345⟩,⟨Z817,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3432,(R Z5502 u22 22)⟩,⟨Z1157,(R Z2511 u177 177),(R Z4846 u8 8),(R Z5869 u56 56)⟩⟩,⟨⟨⟨Z186,(R (R Z7371 u40 40) u104 104),Z186,Z186⟩,Z1504,(R (R Z2908 u104 104) u119 119),(R Z5123 u56 56)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7812 u40 40) u104 104),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1654,Z3194,Z5382⟩,⟨(R (R (R u18 (R Z906 u2 2) 18) u22 22) u146 146),(R u37 Z2287 37),Z3835,Z5717⟩,⟨Z1241,Z2579,(R Z4884 u8 8),Z6449⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u104 104),(R (R Z7462 u40 40) u104 104),(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,Z1532,Z2946,Z5164⟩,⟨Z701,(R (R Z1763 u97 97) u102 102),Z3241,(R (R Z5421 u22 22) u36 36)⟩,⟨(R u18 Z993 18),(R (R Z2376 u102 102) u109 109),(R Z4343 u22 22),(R Z5749 u56 56)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2651,(R Z4963 u22 22),(R (R (R Z6571 u40 40) u99 99) u104 104)⟩⟩,⟨⟨⟨(R u74 Z511 74),(R (R Z7689 u40 40) u104 104),(R u74 Z511 74),(R u74 Z511 74)⟩,Z1553,(R u57 (R u27 Z3012 27) 57),Z5206⟩,⟨(R u71 Z758 71),(R u44 Z2119 44),(R (R Z3289 u56 56) u192 192),(R (R Z5470 u22 22) u36 36)⟩,⟨(R Z1038 u82 82),Z2438,(R Z4776 u8 8),(R Z5811 u56 56)⟩,⟨(R u91 Z1385 91),Z2692,Z5064,(R (R (R Z6622 u40 40) u104 104) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6660,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z1397 27),Z2698,Z5075⟩,⟨⟨(R u91 Z554 91),(R (R Z7709 u40 40) u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1580 91),(R u121 (R u91 Z3041 91) 121),(R Z5288 u56 56)⟩,⟨Z783,(R u74 Z2150 74),Z3304,(R Z5478 u22 22)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R u44 Z2447 44),(R Z4783 u8 8),(R Z5824 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7297,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1470,(R (R Z2802 u102 102) u117 117),(R Z5094 u22 22)⟩,⟨⟨Z618,(R (R (R (R Z7774 u40 40) u99 99) u104 104) u119 119),Z618,Z618⟩,Z1635,Z3158,Z5354⟩,⟨Z824,(R u44 Z2227 44),Z3574,(R Z5508 u22 22)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z2541,(R (R Z4855 u8 8) u56 56),(R (R Z6000 u40 40) u104 104)⟩⟩,⟨⟨⟨Z191,(R (R Z7376 u40 40) u104 104),Z191,Z191⟩,Z1513,(R u121 Z2930 121),Z5135⟩,⟨Z675,(R u37 (R u1 Z1666 1) 37),Z3203,Z5394⟩,⟨(R u27 Z956 27),Z2341,Z3861,Z5727⟩,⟨Z1248,(R Z2592 u82 82),(R (R Z4899 u8 8) u56 56),(R Z6473 u111 111)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z7467 u40 40) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1539,(R u57 Z2952 57),Z5176⟩,⟨(R u74 Z710 74),(R (R (R Z1865 u99 99) u104 104) u108 108),Z3264,(R Z5443 u22 22)⟩,⟨(R u18 Z1005 18),(R Z2381 u102 102),(R Z4752 u8 8),(R Z5771 u36 36)⟩,⟨(R Z1330 u10 10),(R (R (R Z2673 u36 36) u56 56) u180 180),(R Z5018 u36 36),(R (R Z6608 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6785 u40 40) u104 104),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z1421 91),(R u37 Z2714 37),Z5079⟩,⟨⟨(R u44 Z583 44),(R (R (R Z7733 u40 40) u99 99) u104 104),(R u44 Z583 44),(R u44 Z583 44)⟩,(R u91 Z1590 91),Z3100,(R Z5314 u22 22)⟩,⟨(R (R Z801 u8 8) u144 144),(R u74 Z2163 74),Z3308,(R Z5485 u22 22)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z2477,(R (R Z4805 u8 8) u22 22),(R Z5847 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R Z7335 u40 40) u104 104),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,(R u85 Z1481 85),Z2819,(R Z5099 u22 22)⟩,⟨⟨(R (R Z642 u5 5) u141 141),(R (R Z7805 u40 40) u104 104),(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,Z1642,Z3174,(R Z5363 u36 36)⟩,⟨Z829,(R u44 Z2235 44),Z3591,(R Z5659 u56 56)⟩,⟨(R (R (R Z1223 u22 22) u56 56) u152 152),(R u18 Z2557 18),(R Z4869 u8 8),(R (R Z6264 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),(R (R Z7436 u40 40) u104 104),(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,(R (R Z1524 u22 22) u158 158),(R u121 Z2934 121),(R Z5150 u36 36)⟩,⟨(R u6 Z685 6),(R (R (R Z1733 u36 36) u38 38) u162 162),Z3208,(R Z5404 u56 56)⟩,⟨(R u91 Z971 91),(R (R Z2351 u38 38) u174 174),Z3879,Z5733⟩,⟨Z1252,Z2613,(R Z4906 u22 22),(R (R Z6537 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u74 Z499 74),(R (R (R Z7652 u40 40) u99 99) u104 104),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1543,(R u121 Z2975 121),(R Z5183 u56 56)⟩,⟨Z724,(R u37 Z1885 37),Z3270,(R (R Z5454 u22 22) u36 36)⟩,⟨Z1025,Z2395,(R Z4760 u8 8),(R (R Z5784 u36 36) u56 56)⟩,⟨(R u91 Z1378 91),Z2685,Z5029,(R (R (R Z6612 u40 40) u104 104) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z6848 u40 40) u99 99) u104 104),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u91 Z1425 91),(R (R (R Z2778 u22 22) u38 38) u182 182),Z5085⟩,⟨⟨(R u74 Z592 74),(R (R Z7745 u40 40) u104 104),(R u74 Z592 74),(R u74 Z592 74)⟩,(R u91 Z1598 91),(R u57 Z3106 57),(R Z5324 u22 22)⟩,⟨Z807,(R u44 Z2175 44),Z3312,(R Z5493 u22 22)⟩,⟨Z1136,(R (R (R Z2486 u104 104) u108 108) u111 111),(R Z4840 u8 8),(R Z5857 u56 56)⟩⟩,⟨⟨⟨Z182,(R (R Z7354 u40 40) u104 104),Z182,Z182⟩,Z1500,Z2898,Z5108⟩,⟨⟨(R Z665 u69 69),(R (R (R Z7809 u40 40) u104 104) u111 111),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1650,Z3186,Z5370⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z2278 37),Z3620,(R Z5689 u56 56)⟩,⟨Z1232,Z2562,(R Z4878 u8 8),(R (R Z6318 u40 40) u104 104)⟩⟩,⟨⟨⟨(R u71 Z385 71),Z7447,(R u71 Z385 71),(R u71 Z385 71)⟩,Z1529,(R u121 Z2941 121),Z5159⟩,⟨(R Z694 u10 10),(R (R Z1760 u97 97) u102 102),Z3220,Z5415⟩,⟨(R u91 Z982 91),Z2367,(R Z4023 u8 8),(R Z5743 u56 56)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z2645 u99 99) u119 119),(R Z4958 u22 22),(R Z6562 u119 119)⟩⟩,⟨⟨⟨(R u74 Z508 74),(R (R Z7664 u40 40) u104 104),(R u74 Z508 74),(R u74 Z508 74)⟩,Z1549,(R u121 Z2981 121),Z5190⟩,⟨Z737,(R (R Z2112 u97 97) u109 109),Z3277,(R (R Z5467 u22 22) u36 36)⟩,⟨Z1035,(R (R Z2406 u39 39) u175 175),(R Z4765 u8 8),Z5793⟩,⟨(R u91 Z1382 91),Z2689,(R Z5043 u56 56),(R (R Z6618 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z6860 u40 40) u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u91 Z1429 91),Z2794,(R Z5090 u22 22)⟩,⟨⟨(R u74 Z603 74),(R (R (R Z7770 u40 40) u99 99) u104 104),(R u74 Z603 74),(R u74 Z603 74)⟩,Z1622,(R u121 Z3132 121),Z5349⟩,⟨Z819,(R (R Z2219 u108 108) u111 111),Z3458,(R (R Z5503 u22 22) u56 56)⟩,⟨(R u85 Z1175 85),(R u121 Z2516 121),(R Z4847 u8 8),(R Z5870 u56 56)⟩⟩,⟨⟨⟨Z187,(R (R (R Z7372 u40 40) u104 104) u111 111),Z187,Z187⟩,Z1506,(R (R Z2909 u104 104) u119 119),Z5129⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R (R Z7813 u40 40) u104 104) u119 119),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1655,Z3198,Z5383⟩,⟨(R (R u18 (R Z907 u2 2) 18) u146 146),(R u37 Z2290 37),Z3837,Z5718⟩,⟨Z1242,Z2581,(R (R Z4885 u8 8) u56 56),(R (R Z6461 u40 40) u104 104)⟩⟩,⟨⟨⟨Z406,(R (R (R Z7463 u40 40) u104 104) u111 111),Z406,Z406⟩,Z1533,(R u57 Z2947 57),Z5165⟩,⟨(R u74 Z703 74),(R (R (R Z1786 u36 36) u39 39) u163 163),(R (R Z3258 u111 111) u119 119),(R Z5431 u22 22)⟩,⟨(R u18 Z1000 18),(R (R Z2377 u102 102) u109 109),(R Z4499 u56 56),(R (R Z5757 u36 36) u56 56)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z2656,Z5004,(R (R (R Z6572 u40 40) u99 99) u104 104)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R (R Z7697 u40 40) u99 99) u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u27 Z1554 27),(R u57 (R u27 Z3014 27) 57),(R Z5221 u22 22)⟩,⟨(R u71 Z761 71),(R u44 Z2128 44),Z3299,(R (R Z5472 u22 22) u36 36)⟩,⟨(R Z1039 u82 82),Z2439,(R Z4777 u8 8),(R Z5812 u56 56)⟩,⟨(R u91 Z1387 91),Z2693,Z5066,(R (R (R Z6623 u40 40) u104 104) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14453 ok14453)
