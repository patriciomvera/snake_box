import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s33211 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277077) (lf 155655) (lf 155655)) (node (lf 10625756967207516209176) (lf 138551552344176) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 2654292) (lf 806222408020246540) (lf 2654292) (lf 2654292)) (node (lf 1117020816129425608) (lf 8560081968405024210970) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918820095354028164) (lf 3293515) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 163834346553390) (lf 13423198254) (lf 163834346553390) (lf 163834346553390)) (node (lf 123159128408264) (lf 12013928496) (lf 123159128408264) (lf 123159128408264)) (node (lf 62129856946225) (lf 130856782774366) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268893319) (lf 10470121500) (lf 10268893319) (lf 10268893319)) (node (lf 1482931) (lf 1026904285441196056) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 7305703361494888349704) (lf 68725987057693) (lf 68725987057693)) (lf 141303956283625)) (node (node (lf 86322065875085) (lf 878296496611885096) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550774941) (lf 109964048597056) (lf 12550774941) (lf 12550774941)) (node (lf 6913040483) (lf 8191020979543525720078) (lf 6913040483) (lf 6913040483)) (lf 70927023841401))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 124256760676515) (lf 139648178307096) (lf 124256760676515) (lf 124256760676515)) (node (lf 128106595147913) (lf 806229005224329230) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 8191147090228696973344) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837191354310794) (lf 3277151) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 129754184654988) (lf 12885819456) (lf 129754184654988) (lf 129754184654988)) (node (lf 7852499029) (lf 15570231400) (lf 7852499029) (lf 7852499029)) (node (lf 2007267) (lf 9445795942803289505896) (lf 2007267) (lf 2007267))) (node (node (lf 10330428900450345598996) (lf 1638595) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023609) (lf 9371720694350722990108) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811344076) (lf 78074720927756) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 16980599003)) (node (node (lf 8117288054694580748428) (lf 107213927350316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135012671697289372) (lf 1035953272043389028) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 893029) (lf 8781442890692871716878) (lf 893029) (lf 893029)) (lf 70926621089889))) (node (node (node (lf 13355786375) (lf 3391797) (lf 13355786375) (lf 13355786375)) (node (lf 15503532199) (lf 98966650126366) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 1044916484390150164) (lf 1794243) (lf 1794243)) (node (lf 139104127639781) (lf 9445777888822361391136) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (node (lf 1071961176731410598) (lf 139653010145376) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976533143) (lf 1112518865097424988) (lf 122609976533143) (lf 122609976533143)) (lf 8121131109)) (node (node (lf 32437673631771) (lf 878287699444989976) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 9150620974244193681436) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862875) (lf 8781343810401557757964) (lf 140202833862875) (lf 140202833862875)) (lf 17249050875)) (node (node (lf 105014166282395) (lf 107214866874426) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 1135030259722092640) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777095) (lf 7305631310497920057364) (lf 131407277777095) (lf 131407277777095)) (lf 1157564759124213952))) (node (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318121824393) (lf 138549740404776) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 1071941381091909658) (lf 7449862223) (lf 7449862223)) (node (lf 69826438291503) (lf 8781695110963702595632) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191848) (lf 8486258962213521129496) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14967087323) (lf 5682236760618164142088) (lf 14967087323) (lf 14967087323)) (lf 16443547829)) (node (node (lf 8043618172539877081226) (lf 963877533110681628) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9150449853405299277976) (lf 1035920280788975656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 129751768203276) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 8191210140627843104910) (lf 1035945575126450262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197744801) (lf 2023475) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500754985) (lf 8560280123490093989908) (lf 66527500754985) (lf 66527500754985)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 123705863954585) (lf 85772107743256) (lf 123705863954585) (lf 123705863954585)) (node (lf 1468229559387799623) (lf 1112497969007476748) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1117020816129196200) (lf 120956614574106) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1171471) (lf 3359063) (lf 1171471) (lf 1171471)) (node (lf 7315267629) (lf 13423247412) (lf 7315267629) (lf 7315267629)) (node (lf 15034056904) (lf 13288128563) (lf 15034056904) (lf 15034056904)) (node (lf 70926084186217) (lf 140753058660456) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671546503) (lf 13087604776) (lf 10671546503) (lf 10671546503)) (node (lf 1482805) (lf 1134990677303492632) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861148) (lf 120955406614536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153058410315284664)) (node (node (lf 121506572230797) (lf 107213658914856) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953493661) (lf 9298113881832055013440) (lf 12953493661) (lf 12953493661)) (node (lf 15504007331) (lf 9445426598155821203470) (lf 15504007331) (lf 15504007331)) (lf 70927023808625))) (node (node (node (lf 81373256810629) (lf 3326245) (lf 81373256810629) (lf 81373256810629)) (node (lf 6778429485) (lf 98966515908636) (lf 6778429485) (lf 6778429485)) (node (lf 876623) (lf 16577052686) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 8707755003485306273824) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3539297) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 14228717652) (lf 7449485359) (lf 7449485359)) (node (lf 134705007206549) (lf 15838666860) (lf 134705007206549) (lf 134705007206549)) (lf 2023651)) (node (node (lf 84122774184073) (lf 15033524320) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564839) (lf 7822284264148849655836) (lf 1564839) (lf 1564839)) (node (lf 9298154428528259072156) (lf 81373255860236) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 17114816699)) (node (node (lf 52229017165851) (lf 1144008872681259052) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 136352864600176) (lf 4362592315) (lf 4362592315)) (node (lf 1099008067021611234) (lf 127552879132686) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002361))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 136350046027806) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 1153002877058211860) (lf 1925259) (lf 1925259)) (node (lf 1135037413930598604) (lf 108863462883376) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 16643981424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 1112516666208354398) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389566549)) (node (node (lf 10404368998033204142098) (lf 954870333587488792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120639529) (lf 900814494077648926) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862863) (lf 8117288045344570212364) (lf 140202833862863) (lf 140202833862863)) (lf 141304224719085)) (node (node (lf 105014166282383) (lf 1035935129564659776) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325167) (lf 9372081019704308629600) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 8781370836397368541204) (lf 131407143297191) (lf 131407143297191)) (lf 3195139))) (node (node (node (lf 900812293645844612) (lf 3260741) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104984289417) (lf 102266124582956) (lf 128104984289417) (lf 128104984289417)) (node (lf 1827023) (lf 10738393120) (lf 1827023) (lf 1827023)) (node (lf 131407411994799) (lf 129755660517446) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 97318524526761) (lf 9371720692151699734552) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 8559928836122088685576) (lf 14967070931) (lf 14967070931)) (lf 1040503)) (node (node (lf 51129505521691) (lf 1116978478823964700) (lf 51129505521691) (lf 51129505521691)) (node (lf 8254873627) (lf 1144006672785473576) (lf 8254873627) (lf 8254873627)) (node (lf 1585337444088922144) (lf 8707854071681992327180) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 141304358985967)) (node (node (lf 35736342749213) (lf 123158389456992) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953460897) (lf 1112470480947937288) (lf 12953460897) (lf 12953460897)) (node (lf 66528037642281) (lf 8707908119275567382548) (lf 66528037642281) (lf 66528037642281)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3244315) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 95667712540696) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023060679) (lf 16577036300) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742819) (lf 130852219371546) (lf 7315742819) (lf 7315742819))) (node (node (lf 1216014783430647814) (lf 3178845) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 3288702989) (lf 126455917625396) (lf 3288702989) (lf 3288702989)) (node (lf 14698586323) (lf 1044943972181000243) (lf 14698586323) (lf 14698586323)) (node (lf 13577380161132323242088) (lf 8707908158857985982556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319124) (lf 756690506821730332) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218715) (lf 130851011411976) (lf 139103322218715) (lf 139103322218715)) (lf 8523849851)) (node (node (lf 121506840682645) (lf 878300894926897196) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980123805) (lf 9298167925027583557696) (lf 16980123805) (lf 16980123805)) (node (lf 7315693667) (lf 8191075022739054264334) (lf 7315693667) (lf 7315693667)) (lf 70927023743041))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 1315106070263595048) (lf 125354795368476) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 1679555) (lf 1112477078823108628) (lf 1679555) (lf 1679555)) (node (lf 62129722662957) (lf 127554087092256) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 97318524477583) (lf 14227996756) (lf 97318524477583) (lf 97318524477583)) (node (lf 134154714497172) (lf 16577839214) (lf 134154714497172) (lf 134154714497172)) (lf 2056403)) (node (node (lf 101715094446217) (lf 15436636262) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023591) (lf 954848890426392604) (lf 2023591) (lf 2023591)) (node (lf 69825498701911) (lf 9445399575458545303564) (lf 69825498701911) (lf 69825498701911)) (lf 70926889558125)) (node (node (lf 52229017165839) (lf 878307492533633076) (lf 52229017165839) (lf 52229017165839)) (node (lf 4228341791) (lf 1026937270790029396) (lf 4228341791) (lf 4228341791)) (node (lf 134156258156770) (lf 8560280120191559106574) (lf 134156258156770) (lf 134156258156770)) (lf 141304358969537))) (node (node (node (lf 1188972293469052934) (lf 3522871) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 2751782921) (lf 105564391079976) (lf 2751782921) (lf 2751782921)) (node (lf 1679501) (lf 10335182874) (lf 1679501) (lf 1679501)) (node (lf 9298226494919463764140) (lf 127555160834096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645553156114) (lf 3482023) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869907) (lf 1112519965414375528) (lf 6241869907) (lf 6241869907)) (lf 16980582645)) (node (node (lf 87421711769747) (lf 878288799225069596) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622745) (lf 8412580081105698816040) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 8707655913298387664908) (lf 140202699579551) (lf 140202699579551)) (lf 17249050861)) (node (node (lf 122606218076311) (lf 1116999922857476160) (lf 122606218076311) (lf 122606218076311)) (node (lf 70922862469153) (lf 1117019159479058534) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870068535266164902) (lf 8117459186528457113620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326211))) (node (node (node (lf 1171595) (lf 3211591) (lf 1171595) (lf 1171595)) (node (lf 1044936279962468488) (lf 123156845821996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040714439) (lf 1044923081459916832) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696983758) (lf 9445723866517553774662) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 97318457409704) (lf 9371756720948718764056) (lf 97318457409704) (lf 97318457409704)) (node (lf 16846119067) (lf 5903624711100845686792) (lf 16846119067) (lf 16846119067)) (lf 2089207)) (node (node (lf 18143888187405) (lf 774706006654812190) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078618) (lf 1026930677746794540) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248821471) (lf 8707908114877520871436) (lf 17248821471) (lf 17248821471)) (lf 140204578824415)) (node (node (lf 35736342732825) (lf 125357412712548) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695665) (lf 792708304630841352) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608659657) (lf 9445795896623801139220) (lf 128108608659657) (lf 128108608659657)) (lf 3244303)))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 1335435) (lf 1335435)) (node (lf 8265006124671624773784) (lf 125354526933016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8486430125394151096454) (lf 1044933529236733964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909419) (lf 8781641055673546145818) (lf 909419) (lf 909419))) (node (node (lf 113811198828687) (lf 3293533) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686285) (lf 12483166266) (lf 11879686285) (lf 11879686285)) (node (lf 8043744303020015894674) (lf 14899634270) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007733) (lf 9445795936206219739228) (lf 1007733) (lf 1007733))) (node (node (lf 18143619751945) (lf 13087752250) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515699) (lf 7084324429206577840156) (lf 1515699) (lf 1515699)) (node (lf 123709890928797) (lf 8781695088973470040072) (lf 123709890928797) (lf 123709890928797)) (lf 8523833403)) (node (node (lf 10537312397) (lf 963864887586111532) (lf 10537312397) (lf 10537312397)) (node (lf 16979959965) (lf 1144019866925006912) (lf 16979959965) (lf 16979959965)) (node (lf 7315726437) (lf 96766553096206) (lf 7315726437) (lf 7315726437)) (lf 70926889590849))) (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 6912598055) (lf 138548935098396) (lf 6912598055) (lf 6912598055)) (node (lf 1695939) (lf 12013699092) (lf 1695939) (lf 1695939)) (node (lf 13429734148749317144620) (lf 8560280130087163756576) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14161207443) (lf 3178861) (lf 14161207443) (lf 14161207443)) (node (lf 131403519221903) (lf 14362214486) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232641372183) (lf 17181892736) (lf 52232641372183) (lf 52232641372183)) (lf 1728691)) (node (node (lf 828746454143238280) (lf 16912572540) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 9298167905236374257692) (lf 4362543157) (lf 4362543157)) (node (lf 52232909938719) (lf 84671790792716) (lf 52232909938719) (lf 52232909938719)) (lf 14020102025499227619436)) (node (node (lf 86441664369572614550798358) (lf 107214464221236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 1144030862041284692) (lf 8523341855) (lf 8523341855)) (node (lf 108203214782563847118798886) (lf 6493947549655459119124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224555201))) (node (node (node (lf 145138219417609) (lf 3375425) (lf 145138219417609) (lf 145138219417609)) (node (lf 7046766601) (lf 125355600674856) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 999897533902471194) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 8560289146082511536176) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321931657349) (lf 3252619) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695672361) (lf 7822122132363240767512) (lf 62125695672361) (lf 62125695672361)) (node (lf 8255168603) (lf 8707493781512778776584) (lf 8255168603) (lf 8255168603)) (lf 16980549861)) (node (node (lf 6862900449933387776138) (lf 878300893853155356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 1026913081534218280) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 9445624755439914237964) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980549853)) (node (node (lf 122608365592719) (lf 963886881576763476) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575585) (lf 135800021213210) (lf 12953575585) (lf 12953575585)) (node (lf 66527500755045) (lf 127553281785876) (lf 66527500755045) (lf 66527500755045)) (lf 3178761))) (node (node (node (lf 17985536013) (lf 3162443) (lf 17985536013) (lf 17985536013)) (node (lf 163831125229612) (lf 136350985551916) (lf 163831125229612) (lf 163831125229612)) (node (lf 16040714383) (lf 1153019921635999776) (lf 16040714383) (lf 16040714383)) (node (lf 1144045712428351662) (lf 130856648556636) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5838725143) (lf 3383707) (lf 5838725143) (lf 5838725143)) (node (lf 1466419) (lf 8412670144302153367576) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 8559955857719852957704) (lf 68725718605909) (lf 68725718605909)) (lf 13872528070710259515496)) (node (node (lf 88521223397525) (lf 864777999202385950) (lf 88521223397525) (lf 88521223397525)) (node (lf 16980123835) (lf 8412670155297269645356) (lf 16980123835) (lf 16980123835)) (node (lf 15101304993) (lf 5682263785514463297550) (lf 15101304993) (lf 15101304993)) (lf 9445881521099733975230)) (node (node (lf 10625612834976808796184) (lf 126456924340326) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1630403) (lf 990866690986631176) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 8781370839695903424538) (lf 136904835899593) (lf 136904835899593)) (lf 3358995))))) (node (node (node (node (node (lf 17314234374) (lf 3326229) (lf 17314234374) (lf 17314234374)) (node (lf 88521357631641) (lf 139651063988336) (lf 88521357631641) (lf 88521357631641)) (node (lf 2654308) (lf 806229005090111500) (lf 2654308) (lf 2654308)) (node (lf 1117020816129425576) (lf 8707655920994969059354) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 918828891447050372) (lf 3342667) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (node (lf 13826097352) (lf 16577331248) (lf 13826097352) (lf 13826097352)) (node (lf 70926084202601) (lf 140752387571806) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429659287) (lf 13087506460) (lf 14429659287) (lf 14429659287)) (node (lf 1532083) (lf 1035911484695953432) (lf 1532083) (lf 1532083)) (node (lf 68725718556701) (lf 96766150443016) (lf 68725718556701) (lf 68725718556701)) (lf 141303956185273)) (node (node (lf 10537361557) (lf 878300894658461736) (lf 10537361557) (lf 10537361557)) (node (lf 16980074669) (lf 1117002671636545600) (lf 16980074669) (lf 16980074669)) (node (lf 7181475939) (lf 6493947546356924235790) (lf 7181475939) (lf 7181475939)) (lf 70927023841393))) (node (node (node (lf 9463472261) (lf 3195173) (lf 9463472261) (lf 9463472261)) (node (lf 3557138473) (lf 86871887822876) (lf 3557138473) (lf 3557138473)) (node (lf 15638012041) (lf 9529876494) (lf 15638012041) (lf 15638012041)) (node (lf 16040943843) (lf 8707655924293503942688) (lf 16040943843) (lf 16040943843))) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 6241820693) (lf 16577790056) (lf 6241820693) (lf 6241820693)) (lf 2007251)) (node (node (lf 10330428896601853558792) (lf 14228217940) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564851) (lf 7822203199355556839452) (lf 1564851) (lf 1564851)) (node (lf 8265136760400524181660) (lf 5682263784414951669772) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 16980598971)) (node (node (lf 1302559) (lf 1116987274916986924) (lf 1302559) (lf 1302559)) (node (lf 1135009372759752860) (lf 125357748256868) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 958565) (lf 108861181181966) (lf 958565) (lf 958565)) (lf 70926621089857))) (node (node (node (lf 10134610055) (lf 3424565) (lf 10134610055) (lf 10134610055)) (node (lf 11745419427) (lf 105563719991326) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 1044933529773604884) (lf 1925315) (lf 1925315)) (node (lf 130307900350637) (lf 8781713116566119088160) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (node (lf 1071953480082833550) (lf 15301738596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553951430) (lf 1071977664975962163) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131093)) (node (node (lf 32437539397651) (lf 711652313336627224) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362543129) (lf 1116978477548830748) (lf 4362543129) (lf 4362543129)) (node (lf 123710025195679) (lf 9445426597056309575692) (lf 123710025195679) (lf 123710025195679)) (lf 139105067180253)) (node (node (lf 122606352326811) (lf 1144021520219095098) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 1144037459111051360) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777063) (lf 87970862596116) (lf 131407277777063) (lf 131407277777063)) (lf 1157564758855778496))) (node (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 139649252048936) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989263) (lf 891800691847618592) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332567834702) (lf 120959567364166) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 117108525670533) (lf 3473785) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795126824) (lf 756688307798474776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832853203) (lf 78074452492296) (lf 14832853203) (lf 14832853203)) (lf 16443416757)) (node (node (lf 1286173) (lf 1008892087766876188) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 9150620980841263448104) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 130851279847436) (lf 53332690051105) (lf 53332690051105)) (lf 115457138711704186634747966)) (node (node (lf 8191210140627843072142) (lf 117660831318102) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526449) (lf 135804450734131) (lf 12953526449) (lf 12953526449)) (node (lf 66528037642341) (lf 8707854076080038838292) (lf 66528037642341) (lf 66528037642341)) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 86871619387416) (lf 123708011454623) (lf 123708011454623)) (node (lf 1468220762757849094) (lf 9395658764) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1117020815994978472) (lf 122056126218266) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 43433863536647) (lf 3408215) (lf 43433863536647) (lf 43433863536647)) (node (lf 368653) (lf 116560312827956) (lf 368653) (lf 368653)) (node (lf 5839167571) (lf 13289021510) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 130857722298476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429708439) (lf 11543863340) (lf 14429708439) (lf 14429708439)) (node (lf 11363716797751741530132) (lf 6346436651858344083484) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12839492372788973043740) (lf 122054918258696) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1121531563521933496)) (node (node (lf 14832345243) (lf 1116999921246863400) (lf 14832345243) (lf 14832345243)) (node (lf 16980123829) (lf 9371900858127027437632) (lf 16980123829) (lf 16980123829)) (node (lf 15772442787) (lf 6493974567954688507918) (lf 15772442787) (lf 15772442787)) (lf 70927023808609))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 160532187676712) (lf 105563585773596) (lf 160532187676712) (lf 160532187676712)) (node (lf 876635) (lf 990869989521514510) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 9445624766435030515744) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 26941189316623) (lf 15302459492) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184283858) (lf 16577822828) (lf 134155184283858) (lf 134155184283858)) (lf 2023635)) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564823) (lf 954873082634993692) (lf 1564823) (lf 1564823)) (node (lf 9298167940976408625308) (lf 8117234002149041668108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9372081034554964132026)) (node (node (lf 18144022421519) (lf 1026927929101942830) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592303) (lf 139651399532656) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611234) (lf 129751902421006) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304359002337))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 15503515783) (lf 94569274638376) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478226382986) (lf 720660606197432346) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1135037413930598572) (lf 8117459201921619902512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 16912449648) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 1062977067421630568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566517)) (node (node (lf 10404369013426501156891) (lf 1035935126880305176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120639513) (lf 8486276979910565527582) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 8560009903114404757516) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719069)) (node (node (lf 122606352326799) (lf 105562445316160) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325151) (lf 1035953266137808996) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 96766955749396) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227907))) (node (node (node (lf 900812294652502150) (lf 3293509) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 828759099802173576) (lf 105564659515436) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1958095) (lf 16577200160) (lf 1958095) (lf 1958095)) (node (lf 140203773485231) (lf 130855172161606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 7084360455804573614104) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846151899) (lf 8781289765007005958152) (lf 16846151899) (lf 16846151899)) (lf 974951)) (node (node (lf 15944730714125) (lf 1116999920441557020) (lf 15944730714125) (lf 15944730714125)) (node (lf 11585104751532957909018) (lf 6862999537914772619308) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101321437) (lf 8781641047976964751372) (lf 15101321437) (lf 15101321437)) (lf 141304358887647)) (node (node (lf 35736342749209) (lf 1117015862219309152) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559281) (lf 693629112828510216) (lf 17248559281) (lf 17248559281)) (node (lf 13282160193960349040680) (lf 8781695095570539806740) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3277083) (lf 1335431) (lf 1335431)) (node (lf 123708011454617) (lf 98966247473176) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044231) (lf 990890333708189708) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255283307) (lf 140747824168986) (lf 8255283307) (lf 8255283307))) (node (node (lf 1216014783430770703) (lf 3195229) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 7315267629) (lf 12080513076) (lf 7315267629) (lf 7315267629)) (node (lf 14295916691) (lf 14764703795) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991999184944) (lf 8781695135152958406748) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 18143619768341) (lf 12080734260) (lf 18143619768341) (lf 18143619768341)) (node (lf 466967) (lf 9150341751067296202780) (lf 466967) (lf 466967)) (node (lf 123709890977949) (lf 140746616209416) (lf 123709890977949) (lf 123709890977949)) (lf 8389615723)) (node (node (lf 10805813389) (lf 837764098019508268) (lf 10805813389) (lf 10805813389)) (node (lf 12148121757) (lf 9371954901322555981888) (lf 12148121757) (lf 12148121757)) (node (lf 7315693667) (lf 8560009904213916385294) (lf 7315693667) (lf 7315693667)) (lf 70927023611969))) (node (node (node (lf 1543626759) (lf 3244331) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 126454307012636) (lf 1368103) (lf 1368103)) (node (lf 1794253) (lf 792714901700608020) (lf 1794253) (lf 1794253)) (node (lf 68727060930605) (lf 129753110380576) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221927) (lf 136353669906516) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364884) (lf 17180917811) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056371)) (node (node (lf 101715631349897) (lf 1597552) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 9150539909450900865052) (lf 2023575) (lf 2023575)) (node (lf 53332690001951) (lf 5903651734897633214476) (lf 53332690001951) (lf 53332690001951)) (lf 70926889558109)) (node (node (lf 52231030448159) (lf 954870335466537012) (lf 52231030448159) (lf 52231030448159)) (node (lf 8523341883) (lf 9298185950421209350228) (lf 8523341883) (lf 8523341883)) (node (lf 134156258181349) (lf 8781641049076476379150) (lf 134156258181349) (lf 134156258181349)) (lf 141304358772929))) (node (node (node (lf 145137145552902) (lf 3359035) (lf 145137145552902) (lf 145137145552902)) (node (lf 26940786663433) (lf 13423149096) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611405) (lf 12013748250) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413527748780) (lf 129754184122416) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10182981059645553180693) (lf 3359091) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (node (lf 8255152219) (lf 1153049056546455603) (lf 8255152219) (lf 8255152219)) (lf 16712114405)) (node (node (lf 102815008792731) (lf 878294296783290396) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 1026930677478359080) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 108861046964236) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17249050845)) (node (node (lf 105014032031887) (lf 1135014321366990912) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806492703664705568816) (lf 1135043453861691504) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870067985174806694) (lf 9445624759837960749076) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 1269899) (lf 3227975) (lf 1269899) (lf 1269899)) (node (lf 1044936280432255112) (lf 125355869110316) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 13893165199) (lf 1062937480237834272) (lf 13893165199) (lf 13893165199)) (node (lf 1144045712696983726) (lf 122060555403356) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910035) (lf 3441021) (lf 1677910035) (lf 1677910035)) (node (lf 105564995961004) (lf 7822284261949826400280) (lf 105564995961004) (lf 105564995961004)) (node (lf 9224371956933029675162) (lf 81372987424776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023655)) (node (node (lf 51129505521685) (lf 783713205909569566) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953542837) (lf 109962706419756) (lf 12953542837) (lf 12953542837)) (node (lf 15101321377) (lf 8781695091172493295628) (lf 15101321377) (lf 15101321377)) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 1117018065000661092) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695649) (lf 9127223304) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608659625) (lf 9445804903823055896596) (lf 128108608659625) (lf 128108608659625)) (lf 3260687)))) (node (node (node (node (lf 1597579) (lf 3178785) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079196) (lf 10201464856) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486466157489704943750) (lf 1112516660705427468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007723) (lf 9445777885523826507802) (lf 1007723) (lf 1007723))) (node (node (lf 783713206178758790) (lf 3342685) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 15906250925) (lf 13423345728) (lf 15906250925) (lf 15906250925)) (node (lf 1744981) (lf 16577708126) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 9445804943405474496604) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 31338296188949) (lf 12886040640) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564857) (lf 7822194192156302082076) (lf 1564857) (lf 1564857)) (node (lf 139103322218701) (lf 9445777875628221857800) (lf 139103322218701) (lf 139103322218701)) (lf 8255266875)) (node (node (lf 121506572181645) (lf 1008900883859898412) (lf 121506572181645) (lf 121506572181645)) (node (lf 864793395117523100) (lf 9298276011418640646208) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 7852597349) (lf 8191147080333092323342) (lf 7852597349) (lf 7852597349)) (lf 70926889525345))) (node (node (node (lf 9597689991) (lf 3211569) (lf 9597689991) (lf 9597689991)) (node (lf 11342766243) (lf 139648446742556) (lf 11342766243) (lf 11342766243)) (node (lf 1794255) (lf 9933086740) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314407980) (lf 8707854082677108604960) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161240211) (lf 3195245) (lf 14161240211) (lf 14161240211)) (node (lf 131403384938639) (lf 15033303136) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 1044956066809086003) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9224480056518695862450)) (node (node (lf 828750302635278472) (lf 16913031292) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3825639465) (lf 9371954881531346681884) (lf 3825639465) (lf 3825639465)) (node (lf 105784551419033653416149022) (lf 8117261023746805940236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 14020102025499227619420)) (node (node (lf 86441664369572614550765582) (lf 1116999922052169780) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953575599) (lf 9372081013107238862932) (lf 12953575599) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 84672327663636) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 141303956119745))) (node (node (node (lf 92919001325703) (lf 3408193) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061833) (lf 126455112319016) (lf 31339370061833) (lf 31339370061833)) (node (lf 6375989319) (lf 1044919782925033498) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 8707863098672456384560) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 9371648634557661675544) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087579) (lf 8781280757807751200776) (lf 6376087579) (lf 6376087579)) (lf 16980549845)) (node (node (lf 8043492070650799079562) (lf 864776899690758172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416524441) (lf 9150611973642008690728) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 120955675049996) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980484317)) (node (node (lf 7010483411371519295630) (lf 1035944475614822484) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17248559295) (lf 135800423866400) (lf 17248559295) (lf 17248559295)) (node (lf 57731273498665) (lf 129752305074196) (lf 57731273498665) (lf 57731273498665)) (lf 3211529))) (node (node (node (lf 147337511141389) (lf 3195211) (lf 147337511141389) (lf 147337511141389)) (node (lf 163834346455084) (lf 138550008840236) (lf 163834346455084) (lf 163834346455084)) (node (lf 15101190345) (lf 1153057305031344160) (lf 15101190345) (lf 15101190345)) (node (lf 9372022478413690945710) (lf 140752253354076) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434227) (lf 954846691403137048) (lf 434227) (lf 434227)) (node (lf 51133398294557) (lf 84671522357256) (lf 51133398294557) (lf 51133398294557)) (lf 113643749955258445950943288)) (node (node (lf 88521223397517) (lf 954870333990141982) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550840493) (lf 954857686519414828) (lf 12550840493) (lf 12550840493)) (node (lf 141302345474209) (lf 5903624714399380570126) (lf 141302345474209) (lf 141302345474209)) (lf 9445881518900173848766)) (node (node (lf 10625756950164884652056) (lf 1117019164512288870) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1728707) (lf 999873890375589896) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 7305703371390492999706) (lf 136904835899561) (lf 136904835899561)) (lf 3391763))))) (node (node (node (node (node (lf 1106053) (lf 3227927) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 1135043458626453624) (lf 123705863954589) (lf 123705863954589)) (node (lf 21744091220) (lf 1112473779751305228) (lf 21744091220) (lf 21744091220)) (node (lf 1049465172316979368) (lf 108861986488346) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828892453707914) (lf 3391829) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 401453) (lf 11677859886) (lf 401453) (lf 401453)) (node (lf 15034073292) (lf 990888681219186736) (lf 15034073292) (lf 15034073292)) (node (lf 62129856913457) (lf 129757942218856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 10604339230) (lf 10671546515) (lf 10671546515)) (node (lf 1466531) (lf 9150620972045170425880) (lf 1466531) (lf 1466531)) (node (lf 12839492374438441861204) (lf 8117360100739585015816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1153058410315284712)) (node (node (lf 121506572230805) (lf 1026927928699289640) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980074653) (lf 1144024269400817728) (lf 16980074653) (lf 16980074653)) (node (lf 15504023779) (lf 84671925010446) (lf 15504023779) (lf 15504023779)) (lf 70927023841377))) (node (node (node (lf 10000343173) (lf 3227941) (lf 10000343173) (lf 10000343173)) (node (lf 6778363945) (lf 92369446043676) (lf 6778363945) (lf 6778363945)) (node (lf 127556839325832) (lf 12013649934) (lf 127556839325832) (lf 127556839325832)) (node (lf 16846282987) (lf 108862389141536) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 138551351017536) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262509879316) (lf 15838576691) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007219)) (node (node (lf 10330428900450345582600) (lf 14228676692) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466535) (lf 6862999529118679597084) (lf 1466535) (lf 1466535)) (node (lf 9298167940976811344028) (lf 5903624713299868942348) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816747)) (node (node (lf 18144022454287) (lf 1135001673426501676) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671294636188) (lf 1117018065336205412) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 130307766132963) (lf 120955809267726) (lf 130307766132963) (lf 130307766132963)) (lf 70926620958785))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 15503515811) (lf 125354929586206) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 1112516661242298388) (lf 1925339) (lf 1925339)) (node (lf 139104127639725) (lf 9445795903220870905888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176731410574) (lf 136354743648356) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1108007568553951382) (lf 1044957166320730163) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121131061)) (node (node (lf 32437673615379) (lf 774702708119928856) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120705081) (lf 1144000075715706908) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 6493974566855176880140) (lf 140202833862871) (lf 140202833862871)) (lf 16980599021)) (node (node (lf 88521357582479) (lf 1008911878976176192) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 9298276029010826690656) (lf 17114325179) (lf 17114325179)) (node (lf 128108608413863) (lf 8117288049742616723476) (lf 128108608413863) (lf 128108608413863)) (lf 1157563659344150720))) (node (node (node (lf 756688309476966532) (lf 3195205) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716705222793) (lf 95669054717996) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449731087) (lf 10737836064) (lf 7449731087) (lf 7449731087)) (node (lf 110620845065368920025317422) (lf 122059079008326) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6641530511650192507012) (lf 3506553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11216124835161333678124) (lf 9371702677753190219800) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16846135515) (lf 8117206978352254140424) (lf 16846135515) (lf 16846135515)) (lf 9298276040562678857908)) (node (node (lf 18143888236565) (lf 85771236016156) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341787) (lf 1116985074618597416) (lf 4228341787) (lf 4228341787)) (node (lf 70925010329633) (lf 140746884644876) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711704186634616894)) (node (node (lf 8191210140077751713934) (lf 1026943873429831776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526433) (lf 135805256138803) (lf 12953526433) (lf 12953526433)) (node (lf 62129454227497) (lf 9445723839029763080212) (lf 62129454227497) (lf 62129454227497)) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 92369177608216) (lf 106113677893785) (lf 106113677893785)) (node (lf 1468229558850871302) (lf 12013633548) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1925227) (lf 127553684439066) (lf 1925227) (lf 1925227))) (node (node (lf 1215997190170861574) (lf 3473751) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 892973) (lf 123157382692916) (lf 892973) (lf 892973)) (node (lf 5704933395) (lf 16577511494) (lf 5704933395) (lf 5704933395)) (node (lf 70926084186161) (lf 140753327095916) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 12416622741) (lf 7822176177757792567324) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441811996) (lf 127552476479496) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153058410315186360)) (node (node (lf 88521223348365) (lf 1135014319756378152) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953428125) (lf 1008911877164236864) (lf 12953428125) (lf 12953428125)) (node (lf 1876069) (lf 87970459942926) (lf 1876069) (lf 1876069)) (lf 70927023808577))) (node (node (node (lf 1006706695) (lf 3457321) (lf 1006706695) (lf 1006706695)) (node (lf 160535408902184) (lf 116558702215196) (lf 160535408902184) (lf 160535408902184)) (node (lf 181426532859982) (lf 990890333842407438) (lf 181426532859982) (lf 181426532859982)) (node (lf 59930565189677) (lf 120957017227296) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (node (lf 61026184060943) (lf 15436677222) (lf 61026184060943) (lf 61026184060943)) (node (lf 120960574963860) (lf 15972810803) (lf 120960574963860) (lf 120960574963860)) (lf 2023603)) (node (node (lf 88520954912905) (lf 15301959780) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 8412670146501176623132) (lf 2023615) (lf 2023615)) (node (lf 1826911) (lf 8559955859918876213260) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 52229017165847) (lf 1035923581135798318) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592287) (lf 1144050658216755320) (lf 4362592287) (lf 4362592287)) (node (lf 129757943210210) (lf 130851414065166) (lf 129757943210210) (lf 129757943210210)) (lf 141304359002305))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 95668786282536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810637) (lf 792718200235491354) (lf 1810637) (lf 1810637)) (node (lf 1067481769849749676) (lf 120958090969136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10182836931263069331474) (lf 3441009) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 26941189365801) (lf 17046683760) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794139) (lf 1071984262045827123) (lf 1794139) (lf 1794139)) (lf 7852564565)) (node (node (lf 10404369013426366930962) (lf 107212585173016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526453) (lf 8412490009113151242280) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 96766418878476) (lf 140202699612375) (lf 140202699612375)) (lf 17249050869)) (node (node (lf 122608365609119) (lf 107215269527616) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 9150621013826612281444) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 8117360107336654782484) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619))) (node (node (node (lf 900812294652502148) (lf 3342661) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1044936280432255142) (lf 13423181868) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695887) (lf 990879885126164512) (lf 1695887) (lf 1695887)) (node (lf 140203773452463) (lf 140750776959046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 8486313005409049673752) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 9445372551661757775880) (lf 14967070875) (lf 14967070875)) (lf 974935)) (node (node (lf 51129237069845) (lf 1134992877333479452) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325083) (lf 900825490133614636) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490653) (lf 9445723834631716569100) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887615)) (node (node (lf 53328528793625) (lf 1135030264486920288) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559265) (lf 1112473779482869768) (lf 17248559265) (lf 17248559265)) (node (lf 13282196222757368004648) (lf 9445777882225291624468) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162383)))) (node (node (node (node (lf 1597575) (lf 3326235) (lf 1597575) (lf 1597575)) (node (lf 864779649745649816) (lf 105563317338136) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8486466157489772093634) (lf 999897532962947084) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893035) (lf 8560280126788628873242) (lf 893035) (lf 893035))) (node (node (lf 9961593105864873598982) (lf 3244381) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 59926672416781) (lf 136351522422836) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698602707) (lf 14765416540) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132323209264) (lf 9445777921807710224476) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13745439023113) (lf 13087703092) (lf 13745439023113) (lf 13745439023113)) (node (lf 516135) (lf 6641602571436743295004) (lf 516135) (lf 516135)) (node (lf 139103053766869) (lf 8781641045777941495816) (lf 139103053766869) (lf 139103053766869)) (lf 8389615707)) (node (node (lf 121506840682637) (lf 864785695783780396) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980025517) (lf 1116998268758130752) (lf 16980025517) (lf 16980025517)) (node (lf 827491) (lf 8707583856803861233678) (lf 827491) (lf 827491)) (lf 70926889590897))) (node (node (node (lf 2617368583) (lf 3309867) (lf 2617368583) (lf 2617368583)) (node (lf 3154452519) (lf 10469900316) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 891794094777851924) (lf 1925325) (lf 1925325)) (node (lf 68726792429613) (lf 130852622024736) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161191059) (lf 3211625) (lf 14161191059) (lf 14161191059)) (node (lf 105015240155279) (lf 138552693194836) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184283796) (lf 17181335680) (lf 134155184283796) (lf 134155184283796)) (lf 1859795)) (node (node (lf 720660063086346376) (lf 16644137080) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361316282518) (lf 8412724189696705167388) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 6493947545257412608012) (lf 69825498701855) (lf 69825498701855)) (lf 70926889492573)) (node (node (lf 34636696870927) (lf 1026927929504596020) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 1035944470044786772) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 9445777878926756741134) (lf 1892455) (lf 1892455)) (lf 141304224751841))) (node (node (node (lf 145138219294726) (lf 3391803) (lf 145138219294726) (lf 145138219294726)) (node (lf 3288670217) (lf 116559507521576) (lf 3288670217) (lf 3288670217)) (node (lf 14832738445) (lf 16577151002) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 130853695766576) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446959) (lf 5829873772398985314328) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869851) (lf 76974940848136) (lf 6241869851) (lf 6241869851)) (lf 16712114389)) (node (node (lf 120407194837147) (lf 774704907143184412) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526441) (lf 8412724196293774934056) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 8117459182130410602508) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664527069)) (node (node (lf 122606218076303) (lf 13423370352) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705568800) (lf 1144050653250650224) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 120956211920916) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 3959808045) (lf 126455380754476) (lf 3959808045) (lf 3959808045)) (node (lf 16040845519) (lf 1062937480976498720) (lf 16040845519) (lf 16040845519)) (node (lf 1076488969238724782) (lf 127558113624156) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 105564995961000) (lf 864774698855563288) (lf 105564995961000) (lf 105564995961000)) (node (lf 1810525) (lf 8117233999950018412552) (lf 1810525) (lf 1810525)) (lf 2023639)) (node (node (lf 51129505521677) (lf 878300893987373086) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953542829) (lf 1117002670294368300) (lf 12953542829) (lf 12953542829)) (node (lf 141302345490593) (lf 9445777877827245113356) (lf 141302345490593) (lf 141302345490593)) (lf 9445881521099734106334)) (node (node (lf 53330676293661) (lf 1135032463510175844) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197630113) (lf 12013600776) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835915977) (lf 87971265249306) (lf 136904835915977) (lf 136904835915977)) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (node (lf 1008911880453079192) (lf 136349643374616) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15638012103) (lf 1071955127001006092) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 96767761055776) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394254614662) (lf 3162463) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 130304007577741) (lf 116561118134336) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820755) (lf 15570108467) (lf 6241820755) (lf 6241820755)) (node (lf 2023669) (lf 8707908159957497610334) (lf 2023669) (lf 2023669))) (node (node (lf 31338296188937) (lf 13087801408) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515687) (lf 8486276978811053899804) (lf 1515687) (lf 1515687)) (node (lf 139103322218653) (lf 9445795890026731372552) (lf 139103322218653) (lf 139103322218653)) (lf 17114833147)) (node (node (lf 14832345237) (lf 1026927928967725100) (lf 14832345237) (lf 14832345237)) (node (lf 1135012671697354924) (lf 1026937276695609428) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 860261) (lf 8560081961807954444302) (lf 860261) (lf 860261)) (lf 70926889525313))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 11745435815) (lf 92369580261406) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 16577101844) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845590572) (lf 8781641058972081029152) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131404458745999) (lf 136354475212896) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609976631495) (lf 1112516666074136668) (lf 122609976631495) (lf 122609976631495)) (lf 2007157)) (node (node (lf 828750302635262088) (lf 17046790270) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825639449) (lf 9298185919634883772444) (lf 3825639449) (lf 3825639449)) (node (lf 105785658228184424664121374) (lf 8191048000041778364428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768237)) (node (node (lf 88521357615255) (lf 1135014320561684532) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575583) (lf 9298185957018279116896) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777123) (lf 8117261028144852451348) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124410592))) (node (node (node (lf 110512261111943) (lf 3440961) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 11275206696) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 1044933530176258074) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 8781650074967428808752) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446953) (lf 7822131139562495524888) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107586587) (lf 9445363544462503018504) (lf 6107586587) (lf 6107586587)) (lf 16980549813)) (node (node (lf 8043618172539944263818) (lf 954848892238331932) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711622825) (lf 9298185926231953539112) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 122055186694156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513900345131228)) (node (node (lf 8191075032088930599054) (lf 116561319690324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691323553) (lf 135801497608240) (lf 106115691323553) (lf 106115691323553)) (node (lf 66528037642343) (lf 130851816718356) (lf 66528037642343) (lf 66528037642343)) (lf 3227913))) (node (node (node (lf 147337511141389) (lf 3244363) (lf 147337511141389) (lf 147337511141389)) (node (lf 1342130966965370924) (lf 139649520484396) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15101173961) (lf 891809487940640816) (lf 15101173961) (lf 15101173961)) (node (lf 62129856946281) (lf 127558247841886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 3473791) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 9150539907251877609496) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 9445426594857286320136) (lf 68725987057749) (lf 68725987057749)) (lf 13872528070710259515448)) (node (node (lf 10805813403) (lf 86870747643934) (lf 10805813403) (lf 10805813403)) (node (lf 12550840477) (lf 954858786031042606) (lf 12550840477) (lf 12550840477)) (node (lf 17248821409) (lf 6493920524759159963662) (lf 17248821409) (lf 17248821409)) (lf 9408965512754617893054)) (node (node (lf 10625756967207516225564) (lf 136348770959472) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1859779) (lf 1112516660436992008) (lf 1859779) (lf 1859779)) (node (lf 128108474212521) (lf 96767358402586) (lf 128108474212521) (lf 128108474212521)) (lf 3178773))))) (node (node (node (node (node (lf 1138821) (lf 3375385) (lf 1138821) (lf 1138821)) (node (lf 106113677910169) (lf 1144052856904466556) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 891811141905858572) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 8191246166121964421146) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7527046286980775231620) (lf 3490133) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702989) (lf 102266661453876) (lf 3288702989) (lf 3288702989)) (node (lf 15034073288) (lf 1044931877552939056) (lf 15034073288) (lf 15034073288)) (node (lf 70926084202545) (lf 130857453863016) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429642899) (lf 13087522846) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 1116976278525575192) (lf 1466515) (lf 1466515)) (node (lf 12839366271999406669852) (lf 108860778528776) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445854497302812360888)) (node (node (lf 10537361549) (lf 1035935127954047016) (lf 10537361549) (lf 10537361549)) (node (lf 12953493677) (lf 954868681635692608) (lf 12953493677) (lf 12953493677)) (node (lf 15772475619) (lf 8191048001141289992206) (lf 15772475619) (lf 15772475619)) (lf 70927023841345))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 6778429481) (lf 94568469331996) (lf 6778429481) (lf 6778429481)) (node (lf 745551) (lf 9530433550) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 8117459193125526880288) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (node (lf 3288719375) (lf 139650862661696) (lf 3288719375) (lf 3288719375)) (node (lf 121510330785941) (lf 15839158380) (lf 121510330785941) (lf 121510330785941)) (lf 2056439)) (node (node (lf 88520954929301) (lf 14362894422) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466519) (lf 7084360458003596869660) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811278492) (lf 6493920523659648335884) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17114816731)) (node (node (lf 34636831121435) (lf 1135014320024813612) (lf 34636831121435) (lf 34636831121435)) (node (lf 1564735) (lf 1144040762612105318) (lf 1564735) (lf 1564735)) (node (lf 134706081112293) (lf 122055320911886) (lf 134706081112293) (lf 134706081112293)) (lf 70926084087873))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 11745419399) (lf 10604118046) (lf 11745419399) (lf 11745419399)) (node (lf 1794187) (lf 1071938082557026324) (lf 1794187) (lf 1794187)) (node (lf 139104127590573) (lf 9445804910420125663264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 15435956326) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 1044957171353976926) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566565)) (node (node (lf 10404224882845128286226) (lf 878300893584719896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825541145) (lf 9298275991627431346204) (lf 3825541145) (lf 3825541145)) (node (lf 123710025162911) (lf 87970325725196) (lf 123710025162911) (lf 123710025162911)) (lf 16980599005)) (node (node (lf 122606352326807) (lf 1026927930309902400) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819226783) (lf 9372063005305799114848) (lf 12819226783) (lf 12819226783)) (node (lf 131407143526599) (lf 8560009907512451268628) (lf 131407143526599) (lf 131407143526599)) (lf 3162371))) (node (node (node (lf 900803497552822404) (lf 3227973) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128105521225897) (lf 98967589650476) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695943) (lf 12013797408) (lf 1695943) (lf 1695943)) (node (lf 110621361578709332567638062) (lf 127556637229126) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822122132367603810436) (lf 3539321) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124835161333661736) (lf 7822194189957278826520) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832853147) (lf 8190993954647226564616) (lf 14832853147) (lf 14832853147)) (lf 991351)) (node (node (lf 18143888236557) (lf 107212853608476) (lf 18143888236557) (lf 18143888236557)) (node (lf 67624193450011) (lf 1134999473396514856) (lf 67624193450011) (lf 67624193450011)) (node (lf 70925010313249) (lf 8560280119092047478796) (lf 70925010313249) (lf 70925010313249)) (lf 115457138711701987074490430)) (node (node (lf 1318945) (lf 123154631360608) (lf 1318945) (lf 1318945)) (node (lf 17248559289) (lf 135805658841139) (lf 17248559289) (lf 17248559289)) (node (lf 66527500738601) (lf 8560289130689348747284) (lf 66527500738601) (lf 66527500738601)) (lf 3260685)))) (node (node (node (node (lf 1138823) (lf 3195163) (lf 1138823) (lf 1138823)) (node (lf 123705863938201) (lf 94568200896536) (lf 123705863938201) (lf 123705863938201)) (node (lf 1468229559387742214) (lf 9396215820) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449976939) (lf 129752707727386) (lf 7449976939) (lf 7449976939))) (node (node (lf 1216014782356905990) (lf 3490135) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7315234829) (lf 125356405981236) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 990900775847247923) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153393) (lf 140753461313646) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7895918115861830975622) (lf 11678081070) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443154581) (lf 8486258964412544385052) (lf 16443154581) (lf 16443154581)) (node (lf 123709890978005) (lf 129751499767816) (lf 123709890978005) (lf 123709890978005)) (lf 2056315)) (node (node (lf 10805813397) (lf 1144021519011135528) (lf 10805813397) (lf 10805813397)) (node (lf 16980123821) (lf 9150593972437638709312) (lf 16980123821) (lf 16980123821)) (node (lf 7047258211) (lf 8117288046444081840142) (lf 7047258211) (lf 7047258211)) (lf 70927023743073))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 160535408967724) (lf 123155772080156) (lf 160535408967724) (lf 160535408967724)) (node (lf 1695949) (lf 1044933529370951694) (lf 1695949) (lf 1695949)) (node (lf 68727060930661) (lf 122056528871456) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468943) (lf 123159530176596) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364884) (lf 15973376110) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056419)) (node (node (lf 101715631349909) (lf 15302418532) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 8486457122796149047324) (lf 1368215) (lf 1368215)) (node (lf 53332690034775) (lf 8781316788803793485836) (lf 53332690034775) (lf 53332690034775)) (lf 70926889607261)) (node (node (lf 34636831121423) (lf 1035935128356700206) (lf 34636831121423) (lf 34636831121423)) (node (lf 8523358271) (lf 8412724220483030745172) (lf 8523358271) (lf 8523358271)) (node (lf 134155989721314) (lf 140747018862606) (lf 134155989721314) (lf 134155989721314)) (lf 141304358969569))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 98967321215016) (lf 1384489) (lf 1384489)) (node (lf 1941709) (lf 891797393312735258) (lf 1941709) (lf 1941709)) (node (lf 1135037413930401964) (lf 122057602613296) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10182981046451145187346) (lf 3457393) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 62125695688749) (lf 138555109113976) (lf 62125695688749) (lf 62125695688749)) (node (lf 6376104027) (lf 1071984266676387944) (lf 6376104027) (lf 6376104027)) (lf 7852433461)) (node (node (lf 10404369013426501148690) (lf 711654512359882780) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12416622761) (lf 774711502401011752) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 8117360102938608271372) (lf 122610245099679) (lf 122610245099679)) (lf 141304224653533)) (node (node (lf 87421577519247) (lf 1116998270033264704) (lf 87421577519247) (lf 87421577519247)) (node (lf 35737953509409) (lf 1117018059967430756) (lf 35737953509409) (lf 35737953509409)) (node (lf 9076843046387410583718) (lf 108861583835156) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163))) (node (node (node (lf 1155211) (lf 3162439) (lf 1155211) (lf 1155211)) (node (lf 1044931881915957384) (lf 116559775957036) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972615) (lf 1112510064977739808) (lf 14966972615) (lf 14966972615)) (node (lf 140203773255855) (lf 8707854103567829532742) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 864788446912544936) (lf 810731503327019032) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 5682263782215928414216) (lf 14698569883) (lf 14698569883)) (lf 2040055)) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 51129237069837) (lf 51129237069837)) (node (lf 16845856923) (lf 9150449846254446313516) (lf 16845856923) (lf 16845856923)) (node (lf 123710025212065) (lf 9445732841830971326476) (lf 123710025212065) (lf 123710025212065)) (lf 141304358756543)) (node (node (lf 53330676293663) (lf 1035953271707844708) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288670369) (lf 720650710592782344) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835916005) (lf 8781713109969049321492) (lf 136904835916005) (lf 136904835916005)) (lf 3211535)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 1008894837821505688) (lf 116558433779736) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7896134315035445444742) (lf 1112511163147206668) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960547) (lf 8707854079378573721626) (lf 7449960547) (lf 7449960547))) (node (node (lf 96217938911367) (lf 3277149) (lf 96217938911367) (lf 96217938911367)) (node (lf 7315234829) (lf 139650057355316) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 16577691740) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132188991536) (lf 8781713149551467921500) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 18143619768329) (lf 12483387450) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730989123072213014) (lf 6862963500321660567580) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 8560289124092278980616) (lf 139103322218709) (lf 139103322218709)) (lf 8389615675)) (node (node (lf 14832378013) (lf 954857688331354156) (lf 14832378013) (lf 14832378013)) (node (lf 16980025501) (lf 1135012667536048192) (lf 16980025501) (lf 16980025501)) (node (lf 7315726437) (lf 9445453619753585475598) (lf 7315726437) (lf 7315726437)) (lf 70926889590881))) (node (node (node (lf 4764852231) (lf 3326251) (lf 4764852231) (lf 4764852231)) (node (lf 6912548903) (lf 136349911810076) (lf 6912548903) (lf 6912548903)) (node (lf 1679499) (lf 9932529684) (lf 1679499) (lf 1679499)) (node (lf 13429788193594314408036) (lf 140748226822176) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403111059) (lf 3309929) (lf 10403111059) (lf 10403111059)) (node (lf 131404458762415) (lf 139652204838996) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 17180917879) (lf 1761367) (lf 1761367)) (lf 1859763)) (node (node (lf 828750302635278484) (lf 16644595832) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 1008892085954936860) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 7305604284502109274124) (lf 69825364451415) (lf 69825364451415)) (lf 68727329366109)) (node (node (lf 52228882915343) (lf 1035935128759353396) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 1135023662652325972) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 5903651739295679725588) (lf 61029942616135) (lf 61029942616135)) (lf 141304224751809))) (node (node (node (lf 1188972293469052934) (lf 3350935) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7046832169) (lf 123156577386536) (lf 7046832169) (lf 7046832169)) (node (lf 15906480269) (lf 990876586591281178) (lf 15906480269) (lf 15906480269)) (node (lf 62129856929895) (lf 140749300564016) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190675) (lf 3506547) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 7084252369413516525592) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087635) (lf 8559919828922833928200) (lf 6376087635) (lf 6376087635)) (lf 16712114357)) (node (node (lf 120409073901723) (lf 783712106397941788) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 8486529186987256873000) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 8560181039900245147660) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 16980549869)) (node (node (lf 122606218043535) (lf 138551888470140) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575601) (lf 1144052852273938544) (lf 12953575601) (lf 12953575601)) (node (lf 62129454243941) (lf 122055723565076) (lf 62129454243941) (lf 62129454243941)) (lf 3383707))) (node (node (node (lf 17985404941) (lf 3342663) (lf 17985404941) (lf 17985404941)) (node (lf 7181033517) (lf 11543642156) (lf 7181033517) (lf 7181033517)) (node (lf 14966972559) (lf 1071944679626792992) (lf 14966972559) (lf 14966972559)) (node (lf 1144045712696787118) (lf 129757136912476) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (node (lf 105564995944616) (lf 8265096191712208519192) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725987057755) (lf 8191020976244990836744) (lf 68725987057755) (lf 68725987057755)) (lf 2039929)) (node (node (lf 51129237020685) (lf 837756401438113822) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953542813) (lf 1144024268058640428) (lf 12953542813) (lf 12953542813)) (node (lf 17248821469) (lf 9445804899425009385484) (lf 17248821469) (lf 17248821469)) (lf 9445881521099734106302)) (node (node (lf 53330676293657) (lf 1144039662764933220) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 16577003528) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608430249) (lf 8117288053041151606810) (lf 128108608430249) (lf 128108608430249)) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 1008911880453062808) (lf 138548666662936) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13490512009) (lf 1112519959240359948) (lf 13490512009) (lf 13490512009)) (node (lf 15906726115) (lf 8117360113933724549152) (lf 15906726115) (lf 15906726115))) (node (node (lf 927837190347636870) (lf 3211615) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 15906218125) (lf 123158187999296) (lf 15906218125) (lf 15906218125)) (node (lf 5704933397) (lf 15570722920) (lf 5704933397) (lf 5704933397)) (node (lf 2056437) (lf 8781713156148537688168) (lf 2056437) (lf 2056437))) (node (node (lf 10330320810210796666888) (lf 1638539) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1515671) (lf 774704905331245084) (lf 1515671) (lf 1515671)) (node (lf 139103053717661) (lf 9445804897225986129928) (lf 139103053717661) (lf 139103053717661)) (lf 16980599019)) (node (node (lf 14832345229) (lf 94567329038380) (lf 14832345229) (lf 14832345229)) (node (lf 1135012671697354908) (lf 116561655234644) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7852630117) (lf 8707655914397899292686) (lf 7852630117) (lf 7852630117)) (lf 70926889394241))) (node (node (node (lf 11208302727) (lf 3375413) (lf 11208302727) (lf 11208302727)) (node (lf 11342766215) (lf 95668115193886) (lf 11342766215) (lf 11342766215)) (node (lf 1695883) (lf 990873288056397844) (lf 1695883) (lf 1695883)) (node (lf 13429788193594314358828) (lf 8707908125872637149216) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1220629) (lf 3260781) (lf 1220629) (lf 1220629)) (node (lf 855780697969049742) (lf 138553498501216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118211661586583) (lf 1062970470351863900) (lf 118211661586583) (lf 118211661586583)) (lf 8389599349)) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 1035913683719208988) (lf 8120639541) (lf 8120639541)) (node (lf 123710025195735) (lf 8559982881516640485388) (lf 123710025195735) (lf 123710025195735)) (lf 141304224768221)) (node (node (lf 88521357615247) (lf 1144021519816441908) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114341567) (lf 1117015860944175200) (lf 17114341567) (lf 17114341567)) (node (lf 128108608643271) (lf 9445426601454356086804) (lf 128108608643271) (lf 128108608643271)) (lf 1157564759124410560))) (node (node (node (lf 92919001325701) (lf 3522881) (lf 92919001325701) (lf 92919001325701)) (node (lf 89464347826477860678582280) (lf 136350717116456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302181903) (lf 1112516661644951578) (lf 5302181903) (lf 5302181903)) (node (lf 62129856700463) (lf 8707908134668730171440) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235077) (lf 3424633) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681343016) (lf 8412471985918548705304) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8255135771) (lf 5460875831733246869512) (lf 8255135771) (lf 8255135771)) (lf 16443547861)) (node (node (lf 8043618171440365453450) (lf 954870333855924252) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622809) (lf 9371972902526925963304) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297)) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 1135023663659057236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197744817) (lf 135802974158899) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454243881) (lf 140747421515796) (lf 62129454243881) (lf 62129454243881)) (lf 3326217))) (node (node (node (lf 774704907278172292) (lf 3260747) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 163834346553388) (lf 105564793733166) (lf 163834346553388) (lf 163834346553388)) (node (lf 123159128408264) (lf 11811577904) (lf 123159128408264) (lf 123159128408264)) (node (lf 70926084202605) (lf 129757271130206) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671562903) (lf 10201686040) (lf 10671562903) (lf 10671562903)) (node (lf 417811) (lf 8486529178191163850776) (lf 417811) (lf 417811)) (node (lf 53332555767837) (lf 87970057289736) (lf 53332555767837) (lf 53332555767837)) (lf 13872496543863466164280)) (node (node (lf 121506840682651) (lf 1116979578335592478) (lf 121506840682651) (lf 121506840682651)) (node (lf 16980074677) (lf 7822284277342989189172) (lf 16980074677) (lf 16980074677)) (node (lf 1153045214564941984) (lf 81373390077966) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105473)) (node (node (lf 10625756967207516225560) (lf 136352529055856) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 21744091220) (lf 1071931485487259656) (lf 21744091220) (lf 21744091220)) (node (lf 136904835670185) (lf 8191147086930162090010) (lf 136904835670185) (lf 136904835670185)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p33211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10bc5a5c6f50de2154a5a4cb4908222d2a7fac3250d6e17327f9c5c10ce922de45b84029fe301dc3f087e311d223ac40687db0292000402a4fef832e087a7f6c1671fae02a47d44813918e204a7f5c76b0ab11d063a0874d0d753fa612b8f389183230445187e900ed3f867f080789fcf18ec7f2cec100f50f861f083f306693f8e183830500413f86760863a9fbf09541154fdd9146230431d4fdb87ce0cd279bc25d1e6d3f66451883c9faf05c403b4fd580d2019c1ad81369fa707140e483349fa308dc7514fcf80fa3b0431c4fcd914623022adc35b0275155e2ad843b0aad3f2e21e84450aa93f2608384c49ef31bc41e28f788ef31bc43bc4fc78e221ba43c1865d0ec53f1621b843f09093c462ce8f109f87014c3f6c7ed11d21f627e0c31f063607927dfcf8912693ef62b785269107220c21647098dde1c224b9c38701c909d613a89729e9f1bbc7a74f8b80f225de3f280550fbb23643ee470d8dde1c3213ac97104ea25da47bcf8b11ed22ee47588ba9de71bbc7794f9b80e601c47cd4fbb851e394a7dcc35f1de53ede0d0894e9e8f006c00c8007001e10fc0818f4686d70bf41b54fb591f223da7d9c4db036e05227d8c32b07ed3ebe05481489f5b1fbc432c8eb10c93eae7ac84029f5305247d3cec90fc13e967cf80769e9f17fc7a74fa382163e8624784c69f3f10047cec7eb10ae21b27cdc3c7057e0cbc0ed4f9990e623643f8485f90be218447a484391c2210a7cbc0c90615214e47c88529f2b0f1c15f4f859f0a26a27c7c9011f1e24127c9c91b126a1e3449e4f85932a1e344d14f838482173a4f3c3bb13cd3dd62d286ba9ea73e0c18549fd8dde0d747ba49e7847a0bb415f47078dde17ec38349cf877a0fda4e5c3c90ce927164e289e713fa1e944e549c5939e3d4c3d089c49ea71e8c3d289e691131b9c3618eb70dfe3e2c44448178dba0c420dcc1b9062e3d4c40b499f8f2a267a422c3c51f091f563ea884486170bec1854f918de21c743ba4f8f83d2246a442c8f111093e364ad87a312c91f4e0d8890482471f4c091497d92f21e8c4be4847862e1bfc4238f8b91f2236a7c4c9390f32246a7c3c07300e2152c0ee4f8580e62396181872906e1237e42e88d191c2237a3e9c7d311c920b641688d111c53e0e42088dc83c3266c3cb89a483bb077419581e09a6705b46994f818fc623ac40e4551879615427bfc7d510bd202647088088aa301cc038810b0aa1223644688b191a222c27bec6ef0da63dec18e870691a71bbc36b83530e0d1f5e3eb88d30d353dee2c285ce908323c44204f798e521de27bbc7d7108e0c5a415c8e1105522ae47c88aa9dbf048418b8edf100d3dd63688706919f23444674db782ea36da7b9c6b3066927ae3708310939f273c3d389ea901705bc0b38dc48fa71f4c40545518aa207927b8c3030de21ca435d431186020c427b7c8f911110b1638e877685870b0c19482c49edb064410f4f6b9eca033a7b4c35b1ecf040c09c4f6590d2200646388009ec7139c0ad4f438dde1b4c7a445b38dde3d0a2d6c6f3048a16242e644af8d3e1ac4257413d8b5a1a842d94135827a0c7c09a4bd5972a2f4c3c38bd49ec31ecc1df87789ebf04ec09c818d831a3d76037802701013d6e09d81cd06690fc61f883df066922de43585eb0f9f1f3c45b4f59917a219e46c88669eaf1154013819b01013d561ac870c9ea72384425441987f210627a8c6ef1e9f0d74386427384e60cac3bd44b586aa0d6c10e44ad895a1a8c25a4f4d8d3e1ac42554f4b820604ea139c6f1098a1ac43ba426f84de0c741394f4986ba1c2a7a3c0ff01fa155422380209e8b0d7c3864f4386be1c2a7a0c071013d3cfe12485850b993cf636987049e77042c2a883cb098a1ac43bc4f3985223cde03c8f3585c63cce3f188eb10753cc6038809d013e01a4033810b078e0d6c7594f2f8d16122275fc06f1d7d3cb6474882e9e571f84431840109363ca603e81630a513c9e2cb84029e4b04646ef4f238a123c863f38f1f918e225a78ec1a51e3700dc22f808e9e3316842014f1784b2015241ac7cf10693c5630e844a9e27100c3e6c7cd10cd3c46201822f1e1f21ac413c8a3104d3c3627486ba9e1711ac23682c89e1318743264f079d8a09ea418c8eb10613c1601b8f03855a0242780c0911d8b3b144184eff88da120a77ec4ed08953bee23586749df3095477bc03100a93bd630c82a904f53bce36887089de3095c2ce822c8017004c0058eef84d201a2776c35d04d53bae25d869b11163ba647888d4904b08b441287cd8f9a1f9403c486f91d221ba773c82311d61f6a772c6810c713b8e30a86389dc30c5c41f8edf91f2211a76ec11903f53b6e41788e90fc13b662cb8e889daf00dc0484ed5889e3b4e235848281b30f2c38e80d89da30244214827a9d9f1f84766c8e90fd93b2e09583349d9323a44064ec7901e3b1647587ee9d870abc13d4ec19182228c3f44ebf88a2020a75ec7e51d7723644124eb988da027a244c5990c71121e243842f09113ade24584ba81b31bc42a587ab0ef1035606a80d900413ad623a86789d671bcc12083349d630d5c10681369d5f1bc43368bd18492174a5b1ceaf17a217945b14eaf8bae176c5b24ead8bae2ea2755c2410b993aa608184c49d4f099c13183349d4b012420d4ea38b0216e237cc6e70df1) (ReplayFast.packedGroup 6 0x4376054816d0291436e082810900414366766808ea1af204c3f9808ea1ab1fbc04750d39e0e025231fc7350d1a18fa868d0312139433e35a85b0a19b170420a50cba12e218a77ec4751df943260208020a18f1cd4346863aa18b163411650c38c2a0a9c13d50c1a10a100a85fc005013942f62d0906aa16f42dc13d50bb9122141a85cc6391eb2427285bc837110542d60168f02a1671df43df50b187ea0872857c87d115942b62f28054a15705e484750a98d62401242ac3d510aa216a853c7e100f542962678882a14713540a550a187ea0bd284fc17700f9170e0bc85c291ab13b446a509d8946101284dc8a30cc942662678848a12f135442450958b6e1032849c6652123228c43a508f8166056a846c2b91e81422e75382f49fe711c47f9504189b63ea2814c02d011d408e14a8078a003049c09783349fd70ae423c80a09fa300b40484f5b88e6011c05145c38166039a126c5c3049909f630a82a704f93cc61568ed69d6f06dc7d98ead8002023a751c60f055a199a47cc5c1083109861308265066923c62398047013923be01687e11d9a0242475c0ff1eb523a601d8f308cf71a9c33d44c78206131a470c46b2031236623a900c91af11d481148d588ea3faa453c479205122763758fd0901705ac40542738de209ca447c6eb1d4516ee37585ba8b731bac2dc44bb8dda12ea3b2c6ed1d6d1bf637386fc8df71b9c37d46ff8dce1bfa374c6e90ec91d9e37487668ec71ba43b148878bb23ab2430c4772081215e23a90009033218440c47fb91c21fea3e8c8570fa120de42b88369053215c414481590ae2052401c85710051fde42b87f6909b23ac426400391d6000a411c8eb10452206453888e90ff229c443487d91e223523e4c8f10f9121ee47888ee90ab23c442a40af91f202ba07dc8d901f51f2e46c87ca90e72364439484991d221223e3c8e90f8d21e6474889c8d37235c34d442d90fe10b2427c87d0859213643d842c90972204216484990f210b218bc84f062d201642683168ff7212c18b47f990920c5a07dc80501f502be3fc80ae8f931fec05740038f92000a3e8c7d100051f2e3e580028f8f1f1c001508980e601c40ee4fc982f60204219815a9daf117c76b4fb98dde3ee27e3c3b71f8d3e0e3798f829efb125c7e442c58de20b12383c35d0e0d17be2f78f7c9ef71bcc7bd4f618de23d827b1c0731ec53cee3788f3a9e8b1bbc7a24f3d8dde3cf27aac6ef1ea93d263778f489e7f1bcc79f415d80e605720acc07302b1057e039815e82c301cc0b0441b87f2106a20ac3f90829026e038809a814701c40514ea587f23a923bac6f10ee90dc618183708efb1bc43be47778de21dda0adc07302b512661fd8498810b01bc042408780de021a03fc06f00fd1c2e377870a8e0b1bbc382477b8de21dea05ec3070179173e37985ce97a31bcc5e845d38de6174a2e5c6f30b953aae3798eaa8b9b1bcc2e645d18de6174220bc3f9082d08861828220813b01c404e4eb980e23ae2041c06f0105020603780809d531bd475444c38dea130a265c6f50995131637a84c489931bd4264409f88f2027a7fac6ad1fe9421e2368ffc9e8717ec7a14f5780de3d5a463c49b0a45228646388a09f5305ac0548fa900f9421643287daa10711c422544e389ca138a83bc12d20a609941308fd320ee0852840c42f0876148a464c2b10669228e45188c8a0ff18541478fcea0fb1d84333507b88f241e615c8674a0ef3f4c03883dd05da0cd4021809aa0eb0a5c2d08f12a0e71f6c3f78053011e04440d18216a0db00f4836507187ba0adc17a506f8b6a1812836c03f066941ae2018f590c71407e0378455032a407a3efc8570fbd41a63f1807680db09a4035c06b000a01b2833c44d0aee1212774c3170d363ba4424409f80e2011415d809ea0cb124427944e389c61aea831c35f0f85214618b886110a1203e475880ea0c3182c30485850ba5410603884ed03aa410282fc25d00b141763ed87e391d61f8a82dc3d10e6a2a927fdc0731ff5225e44b88c710d141662708522a08341040ad50578e4e1de2817c25d00f23ccc173482fa05e20ba82acf3305c9414e01d802500c919ee35786250b9e19ea828c4510909413e5538a9f0f162a8a826c5670a11412e35d902b07fa112a406c80d019e23a43fe48af91c222ba824c5750ed61f02823c48f0d7541163818334a087097477b48d591aa1a6a820c011013940fe24d8400a07b09241f0503b8b2e3c4a81cc0ff1fa940de24d8528a06b22e4474882f04f53eae24485971f553e8e37a8fa2a06703443ffc8d90ffd40c6406902f91d2218a808c56b202140b611e82c0907b01ec41e87e89f7b13847de4fa18dea3e82815c6250c461aea814c1cb1fd5028603880a0a04f11342bc8480a04b15cc2424feb8aea3faa811c76b0ced40861fe86baa03f008c040501d8ac2142280dcf2d11713ebe2138fae88b3116424250198afa121280bc12d00cd405622685790909131e09783350d72131a809c2a304f540462268484a01f00ec7a0500d8ae212123f5c8570fd5400e0888052903f231c40f483d914620f4801500b90760b92804c82f11d220e2449c8eb1125401e2ab84e9200b1bd4263500384aa0b9a800c4e10ed615b42ac4fff80e602cc7b14ffd80e200ec04e4ffb816613b40ad4ff98dea1bc42ae4ff78866)) (q (ReplayFast.packedGroup 6 0x4a3e2ec888ea51b0af4945c1c901414a26210804111f14a1e3e187c10da23d22916c59924594a1636286fea507011c2398f40a5031c443b1527f8f0e0ebc1ea527d8d3e1a8c2a284c506561de21d6c3ad24f71e641a286fd11be0f5293cc61d0c9d49de38e8778a4eb113c23f501d899e407290dc1b709b6486c047527389c211d42255271852e01e275ac76b1d6949be2f587cf10e949b61e5877ca4d712648ad526982c60a0c03e5267a15e16e2932c60d0e5a193a931c43d1f96154c1e58776a4c3187432452038062133c90151dba3b6423a92fc4450c9949760bf84e70a45496e2228522a4b3010c1f85257814a3d8a92ac0270336021a929c4ed0302423a928c17500ed493e1b1924d89ce057a86fc47521bd492e86c87d8a49310b478f8504a48f05e40e1908ea2b7194c326871f22b545662769158a22f0a2c88b524588ee072c04e5243888a1922920c6b50c4d48fe1458078a47b0fd417b523b834a023a461c829118548e626f860f24091fe63e487f8a46f096491ac28b104948ce0189094a4631fa43f0882710de10342ef85d7045948be23b8554a45b18e47608078a4571354426522982c6087a913c1cb1fd543c60e590f090733b3441c52258ada149a911c4630362024a910c4ed03c5487e41a87f501194876417827ea4371fdc4414fad88be40a47d684029ff707547fd509b90663aec116484ba136212a909d213080545268a4853aa4331a2c7d55217822203aa90ac2930c1e482c8e252139e1e08b28dcc2892371484646481d783ae0272860cef90b424302907c00100a148362c286baa4173f3442552098b421012903c61510914816439884ea407134c268840b00a603dc20084030816103425085811dd54696202849b2349480630a884ca3ff14ec25b841696470b0c59151fd855a024a8fdc615051209ea8fcc61504f523a62398041083223a420b4f0388ca3c0a8fbc455031202028fac4a32232225c87651f38e6a159c28651f1867e1bea8f7c2af1dad47b619782c0a3d7439c7878ef0a3d3173420d51e590d221b440087df23ca033a8eec03123b9479e29385230db61c7c35d51e58002014a8f1c0a9233d1ca639483c50eed47861e682f4a3bf00b48eed17d210a44628edc3c302bd476643d8738a3af0a7404150d3855e434a8eac03109be438c8be51d39e3e10b28e8d0ed231e473e3fb889aa39b0abc7618ec51dad464e0169192a39700b48be87db0fb2203c7669192a07340e403351c9834a40a286ac037034a000c86a51c7848a162411051c58b423b928dfc03b119209848df51c38346423a8e0c335237f04c482951bd82161322772c60f1dc946ee3f58fd6a373185479751b789b646d62308848919302744648f40a2c3458403e48039006226a15dc2bb057a0cd28d9c4a722b946c60eb81d9066923261e388c8a35f125c80250ed8ac643b28d6c001019d46ae0c291a98166057a8d3c4e10a41469605280ed061208ba8d1c4db1fd9468618d81dea33f06a426d8148a12b05c4897917c89771034207845b097521fe30c827a89bf117484a44dd89ba137c252869b90fe1a6a445c48b09761294442888aa1af13540d290d702914676098906ca2231854147911104fd466e7628092a1070fe48415199903e1fca8cbc04b0669463e231918ea32b04d45045193834a3ebe7d7808ea32302a4067518f8362023a8c6c03708be06940b3918b811e3b3c03b51898c1e196c31c475588a61d542548528a30f187477ec0731df9461612c8ef6a30700b402951818b2e45fe8b08076a2fb0464029517b881a3e6404748f988e223e2768c2a71da10da6011808086cb0d941b48ee881830a1411580c10f9545e62e08604a1071874841517788ae0a7404251759f3a42728b9c8010fcd45c636b9140a2df06dc7d4516da2be3b5a8b5c35504d945a607286e301cd3ff60e584771ff9459e23c809f1fa63ff2846c4792119459614891638b3a3c4a8b0cf9d0805457e3f787e300f14576310915b8c3e1aea8acc1c302b5455e054816b1f6545562069153854616d433a515185163b0e30c8ec2a29f1fac441514d850e01e28a5c58d08054526426889ea28f1ad426250e588ba43928a2c24f00a93fce30e8ff2a28742d43f68050a24f118c893514186a61c2289fc0b5093144f68958ef681df10347cc8ed681d303bc00480e8a2770a4412a8f8aa27309648739137a10a015289ac4ef0d7544ce7f582b9013e07240e28fd31d4e0fbc17a5131837e42aa897d05d00ed44b61488ef92257417403c512982ee128c7d25127836e023a892cecd220d448e25180cea243199446288311de9447e1308064a23b114c3a78648a23701f476d8ef4a233128c20051178f8e429a88ac4950a9a1312889c72d0c91444679690a6a21f1f143e1910d8e3a1df2885c3c50e521df27bac5a71ee944262c285cca20f0a9c76b510588ca0abc7e848b1885e10f4326480591622012881c07d22033b6c13d50ff813a43f60218334a1f73aec3f2807ca1f3123c26250b588ca42d287bc813085943d62c6864ca1e7097402a9085080143c623b8558a1df13540a650ed899e141a765c1331d9543ae43690e98fd601da872c59d21c9439e2ce8402a1cb100c2db886310de1032834d06910e1438e43787d8a1a3434486e50358b4240d431e50e18082019a86fc76b0aa5) (q (ReplayFast.packedGroup 6 0x8244808177260e38229d6c0cd04ea4ebc9d6820912024c1c3e953ad819a09d49d7837d12021f4e0b5816f1ba90df622384370af2149c1c5821a819b09d49d78351026e03fc3e980cd1e8e370c0b58900819b0c2408893af04ea0d4409b832b065e03fc3e9837d089210dc0388d7f1b1a02a40b58f8f019a0e2c40087e7274e36ac8b9c29b0c9d0df603882bf00e20df46bf8d99015205ac14380cd22e601f21becf471b8638740b5837c9e8f059c0d2894e8fa701cc6dd8df502e224021bec2a712ad09d61a8807300de01c413a8d85275a04dc6fa81a101fe0df43e98e0a86fb15ac7a3427587260df41c4839706a201cc03793ad026e04d40d093b101fe09d29d9d3b31b1a06a46d353b3836e06947174275886e10fc038848320ce108c4698fbf1c6e36bc0d28274a76310dc0388137026a0cac19793b0a75f0d4421b807300de01c46948d211a724ebc09b81351a8e0cac19780ff02ca06944a7838906fa0e4c13a93b1857e0b24769806305ed4ebe03780731a7234a49d7816302da356c2bc9306a75f24049d6c437087e083c24253ab872a242a9d4c75b0c9d4e9e147807c93bf05b469c495d92ba13fc28089de92bb257427e896ca60f111c21b8351260e148a9d2c867109d24ae495892900414b463d48ef29f9306fc0bd8fc901020044217809ca0730f1c033806925a240e4098823d06694e8e01281369f333e6426f53779e8a3d44035453ba6ee14ea452c7f711494e867a78f4500c94e7e0ba807aa73b0b8c1a082e4a737062404353998eb21aea9cbc25505220b9a9cac0ab01ea05229c9c04700414e46293852308961d643a384a720414e3e0c08f5c907342d41568838a637118c98d483990720b8a0c6c45103193b760b98edc890315cc240538d844200829c5c04100d14e2601b84dea70f110c010538585724a0a9c1c0330356023a9c0c0b3215613bc7b1937fa2d212ac073537d802616b420c509388ba1032465c45d2126103241bc83711954dee233841f26f3010420c5377914a1fdc0475375906a45429b9c28b22a23b6c84f50e3a1c6015a9b8c1110abe08729b7c03b1d714db60118ebea6d700c477b90e309bd3fbe1f48feea6d311540c48368837b02dc0de815aa6cf011c47c536583063fea9b1c0b1025203aa9b0c16f02914d7e15380908cc71864331535d88ee02729adc20511e1497e219925ea6b3119c21245bb846e16042dd53578362492a0d7c1af20514af622f92bca6ab107423f854521994d4e2278482a6a3185490c5155806e3b34437915501214d3e22b829f01094d3626a8169029142be2c085970c2642bc44751ff899e21e47668563231e06c401591fea57b21bc7668037257a023c9a5c4b725c144e60169138881b00c420653498ad612029a3c429052e18e2463c163118d4d162009343912e14121f0c09d043a010c02283e0a683123c99fc10b098912ce35084b2a67b114495b4fd580ce105c0818fd4a67705d499cc50921d2226a05dc0bb09314cde227857108fd4cd60e588f0a6673e9c03b533185460a02997cea7066a0f8c177532d8ea2192a189d2dd00f5049607c8764823f0494189811ea65711441b451978092465a994ceb70fc12dfe0ea81608cc71d843314b278062014a575c48b09492b5e5938ad7018e03145bf4ad795d62b5a423c5e704a6211a7e1cfc320512bae57580cb15e54c9e0b38076a64b011c2398416a19b11c4866532382064012990c32b063604ea98fc45f25794c76352869d1fa6421a594ca09145203245164b2795ae2c9c0648b289f6702a47d9531b836e40a298cc46d01394c5e22a819501094c5636186fca627145c36d875ca623152c1e5877aa49700b4925805496e32dcc5b885e316e90536054881302994c3e262841aa61b065c1d0530781c24c1a07ec10101fa0082985c02d1f860242984c25716b13ade7648ecd08c63ada787cf191f3a01f2118cf0f0461138e2d284e29027204c3f3807ca60f1b8c1885305820a0082981c5a11ae11d2e3a586df0a494c06016808ca5ff0c6438552fd806e117c04a52fb888a10cc32451f18d8a47c297cc8d111992cfe2f08b3ea5ef214c47652f58f9a1002979c6f30de219c2680c037005a3402978c02d00a94bbe0248418a5db01347f152eb9d8e3eca974c5f11ef545be6d58e7f1bb645bc70752e78fc201e2972c46b08fd436601690d90fc14b8e0ea9086a5c3068c2aa4ead9d5a052296fc17725324b767908506a5b7219488c452b806e1032292c525086614aa96cc3c705814b5e2288080a39705948e552d582ce0a5403d52d388a2120a968c10901fe019a967cf1f0a194b3601191d6a59711b424052c98ec214f2963c19f05320212962c00901014b0e1ad8270a5830fa417952bf82fe3d8a95ec03708154aee27681c30aa9437626a90dca573225c28552b7883e120295ac3ed043d4ace40a889aa56304bc1f7821ea55f1004956c8970a0d4aae0e981cf237d4aa60df809ca54f06fc84352a588ae3d72951c13125430c34072529f850e09e294ec7e900f14a6e30a827ea53305dc03b52978062102a8c9c16f00ed1ff608c81650152033c3fe8ecd1d92464a8ebc45723ad194e3bd877506361a7c384464b8c9610d43295295849217327b0c71d0a8a3d82949c0211fc6090c19a47218e3e1c84225529186be04ea1dbc3b70ec5) (ReplayFast.packedGroup 6 0x207c06640f180de0a2c6b140db81b624a448082051209036e00c8007001e005c49580711b5a01cc70881b71d0201bc6b18035000e005c2b78e7909aa244c480820f11fe036c24d80c901d6377206dd2df031e3772066c0731c2201c46d6806f1ac600d40038017034a3fb40fd92171bb900d606d8143120200d41c581e1006a0dfc06d806f00e6047c69c80cd072a25144cd899513260d0c0fa87fb02820ea46b283d512e21d4c42e88591ab620247da816d09fe04844cb80f101ee26642a8848f1352131429686e883c300d406d811f019a01bc0f0857b072a351c4a281f1132915ee1bf80db00de01cc08f8d39072a264c0a0897101b215ec2be8d648af71dfc8b88f8483c30e2c01ac1e100de01cc08f8d39019a256c6b2896d128615ec6ad816d11fe01bc08f80731a72256c6b285751aba15ec6ad84d503ce246c0378071023e34840398d39036e359406d8c0b181e0d0c231855f1272242c491837b0f5e245c49e83a924fe21744048035024203dc29d494380de01cc08f8d3900e234840668d4702d206946ad8f11211225e40f8894292db01bc08f80731a72359406d80cd06e61eec1c383ed134a25144d189931a8e0d2c35f871702d21bf439d887b11b9256e06d877f22e23efc1c389a5133e268a0f0c0db00de047c4ad8d6522e207844b6495b80de047c0398d39088e10dc2938d5b02d2351c06692b490ab11948cd8ec281b7047c03780db04eb0a346b040db850609d48b8811f00de359406d8d29050601cc69c8449086e193c1c583970eb621540b68d5a81b701bc08f828d1ac2036c1418449086e193c13a83970716256c6b240db823e01bc7c98d4705060a341428d611a9a047c03782751aca0c3403980db1a713e4e141806f00e6047c69c8449086e05a46ad828d275235827c6d2711f3a482275ec0791d7a08ba0f0c38707160782409c4d510264d827c4c5290b1a3d1e24d84049e23111c21b87532449271619782c88dd31c64374497f8362382a4bec02d225e01524b4c2871f7525961a789ea92b7256c4b287a322e225a24b6c77f22e227124b1c58d22fd25762f2917e92af107447c49558dae25523fdc77f0f3e1e944d289a30dba450201ac033006a1fea4aac3530e1524d622f915483c307844d148559f1a25a23e9c28b1e210eb615182f4823f0a2c08f890102870e4c485411f819a01cc003801702c60eb449a811f1c1205dc6dd916905160c3447f890b072a0e1c1bd89391246246c48b870906860ea438b877f10aa0daa08fc3ad0fa60a2c1868007019a005c0b1916902d601cc49a88ff12160e541c3837b1246246c48b870906860ea40a1877f07aa217403c88090fc2048408f802f0f8d253e49a8df502de38b249ac16702ea3822491c91b1272242c49a86bf06f649ec1d48916875b0eb424d828b25e90eb60b180cd088e10dc0398007002e039c29486dd07160eb4399c73302ce05ac6e147339b7605c46fa43ad82c610dc22385290a46005c00380e700e601c410a856f0af603647e08709075a05ac7c98e12875b3e4c6ef40db8efe0c3c1f487091f26246c49a88450f4a3e2448b892901b2036a13ac449086e076e3a8864e81b7050448240cd819a036c070807300de01c413a81db1a721ccc0ee8df5075a25fa399c07303b609d406680db01c20064003800f002e4c1c10493ad124638220edc275019a036c070806f0032001c007801703b64eb43998d47260e08246ad8923924613fc4954733a75a076c13a80cd01b60384088807102de1ccc09693071a123694016805305161f6c485800306f6050c48b473380e601c40ee83ad1c59076e13a807300e203fc0f381db019a036c1e383cb01c207741d6873302ce2402399c44900de10fc0388d211ab605a44ab82af0cee358a1d6c447086e15ac2914275819a036c0708447086e01bc038897d075a09d469081a5129e05a46ad85290eb60e546b0828d12e109d61d6827512fa257406680db06a201c40b38f47129e4ecc2b88daf12c625b4187870912d20a2c3cc8954875b09d44be895d019a036c0708447086e01bc0388d47075a05bc716856b0a524ecc1ca828b12e10eb613a806f1a8e25f44ae80cd01b60d44038894f276615ac2b88e2d1c6e4eac4b68733061e1c244b4828b075a25564aa838712b54eae0378d4712c7033406d93ae92bb033406d80e1088e10dc03785232756351c716816f12c625749d7c395051625529d5c447086e148c0378071275634846ad81a502d2253a9d5c447086e148c21f807102ce3d1c4b1894f1b4a07bc2b3895d2766256c9d58dae92fb09d406680db01c2111c21b807300de10fc69c8df512fa148c704817512c6253c2b181ef0ace2574705895b1c264eae3d6855892fb01cc0378d3904ea37d406680db12fa25fe7048175120125f6039806f1a72033414582751bea01c46c280db01c2111c21b856b0a52382c1ca81b112e109d606680db01c201cc037930704ea34e470489011246140c49c828b275509d606680db275a09d4482821b02820dcc48b4275819a01bc13a830f00e234841a8857d0ae6084c6b287091aba06dc4be897ea75b033406d890084eb033406d828b04e94c1e223843706fb15e429142759202242c482814106f6245a066d30700e64eb46dd80cd04ea4ebc1be8e0902ee2402983c073275a36ec0668275275e)))) (q (q (ReplayFast.packedGroup 6 0x316e2c682fb1d792f8617f87c7244a218c0b1903708091b8e8e1861d195a1194222860d053609a481980d105fa31b41578be119220a0462b8037106a323c3f487f5084201dc0498c5b0dc5470e17d91c30b1a3af61458ebca3870a6c8cbc44f0c9908be2ce822ea2ab2b44553879915a543be22993a8a0670fa417b4be185fe0bf40b38be098fb2f7c63e4fa787f2112a649cedb04fd324617f87cb0fe2024227dc41d09f5322615781b110a9318e8a888352539316e0b191c2989f03fc0f14c4188d236e25f9cbf3191d30d623485731b712fce5f28bf897d7119c20f848297c3069403b8fa7028d1b8e61b86e301a2324c3ad80d118ca05c45f5849b17e51b8e06886e317c12fee0688bdf19092fce6498c5108a644da5f0cbdf18fd1b8e6498c5102fe139c0de845305f22f843ad829b07d2149c294930d074a1b8c1b684b104c2124c0358209257d2fae17f82fb206601da5efd1c51db6453227dc46726a512fe1e882e484ef1d6c89b422fa29a0a443f48827045d034613b84fb10d220040688c3684ef13ec4318ec9097e31445ef84fb10da1fac03b816324a2218c7668277195a31940128465025a4e040d182af01252f7e27d886d0fd6494417f88630f8e00b476484bf04ee32b45f58bef123e2fec2678bde97cb119c20f935289f713ec93d8be517e6100424d923697e713ec0ba9225006e4ad493d8c5102ea489401b8c8917ca02cc0398175244a00ac27d802507f245548e3802097cb466c61b4bdf88ca18641578b25851642da068c4a301a11f462b092c889f72fcc13b8cad05fe00b43e587f1220912fe0b790ee84ef1f4c27d8277097e108c20f8c90897f49ec8cd84f50fa2489401584bf2512322225fc46b18b631045f28c91004a02cc8aa84170b92171c0c184bf0166009417c82fd05f64a8c19a836d02be2c9427884ef061e1aea25fc103097e4dfa3e8c16302ea1f44944804118823e6463847d185f22f7c61a8c4f18c63e6401280b303824a8c836427785fe09da27dc2ff232e09de01b845f0f8e1f2c91287e10fe201e476b82ff0f8e218c3e8840109f609dc44151978fa64c1c93d919b05f230dc5f08c8918a22fcc93f80b3005a0014025922502c605d463281c1232d4c1e644841d19394ad620f8c88a53f009403347d385f61f4a93fcc8911f2327293dc16f23263e9c87752478936491a91bd23718a1491e6288c37246f31942e1c025025a170a877c2ff05fa43ba912c2ff222d272e4e58670819b108c0368269019a121a90bc467083e409a8fcc58523f1034617f82fb02ee03428fcc5f31d55465e8cb90012541466e17f82fb2532128c8cd51f5a2ea4a628f1c58d045f0bec11751c585fa0a9c94f519b82ee40ce81987e4918f10044638076a323128c9044fff830a3ffa7efc2fb1fbd45562339378a2830a4c8e2513789ce062c294512f82e647d20e0c17d06da07040ac511f86f20e1410a50d9838613b485fc17d02b5422614f8082a0e7158c26792dea08716748bf50178b6e19927ccc025202d3c1601b845f1f323c1281dd08725b24dba79cc2ad1e713e767ce909ea0431c2435086d31fab174c3024fc186be1c227ddc5b7116d3e4e23384169f1b008c0208467083e3f52237c46f08953e1641882a723f53c460ad843b01393b4675d88329b73113c2424c0fa0ba0162540c02d20e5035e06b80209353144422549a59d4e0bda4d1c49b25e9267e016918e9337133c28449998b3a48da4cbc295207526561fd90209327097489b8f2692f3068c04e497182ca478a4b6c11912b705948c849458daa1c124a1c9350fb124f6821905d204524e6267845b109124a633a867307961894491c54b0ef1247e27692469237133c285491788c647fa489c255050a00b44808054921f4464090453b8362118c2b184cf0a75242e231808e92031f6476687db10623b4247fc4690909211610480669013133c8da47fb80764232240c469090119e61618a808ce719e421e86728e774b5c23690be8cdf02cc0ac457b820604da2b7c77b1ef20efc1d045518cd619bc22544378e2e1cea1eac6c70e2e18bc39c43438472196c447431386921bea185c34b262907d608581e483c33b6c8fc41cd9b7205bc69341c787820afa0a2c6bf0bd21bea0a1c6cb061503c63db83591de5036e3688704819b084c17b408b87921dea03dc39f006b0f041b8401780de358c0398e1100f6059c71a816b1bba005c0b18007006a05bc73c80ed0936050c1f48f8d1d161d6c14d83a480f703c403d890b0536050a03dc0cd00de358c74580731c2203c406d807d0fc218540388dad0fd220d48fc808b212e39e43f2886700f6157c223843712020e6481f852081b7036c68880f100f6157c0398e11196201c46d6806f1ac632bc21b843f00fa1f847668eb71d02050c0a28e35034a023c22f81e0828b001c0078901028a241410181c7039a447a0a2c447087e068c2ac8845122e05143e341e1a56e39aa0a1c0711b5a395416182a7121d036e0398e1100e236b40378d6301e201f43f08eb71d0201ec2af8447087e4af4735891f083a44e474340cd81e2242a03dc0731c2201c46d680db1c6a06940378d631252240448290891f0e24f4078807b019a1f9c73c881f0a3a15b40fe89390f0e3a3a08fd0d900ed03360378d6300e6384426a80db1c6a4e7c18987e70936) (ReplayFast.packedGroup 6 0x3e7488c4c2b88a61d6c6158bfa97f316749094bef9c7205dc6e34be791d24a0c15a82b111e211cc1fc803b00e200948e290531fc604c48df8bdb17c71bcc20d48e9a5060ad447884730ff600ec134826511d2018420c84171fea042c75948e984ca09a494182b5056223c423983f90ff600ec0388fe311d22f6c20d86f30b5a4c125f0c87f1c792f760ba90ec8fa710bc3e94ba788ba4a5a5b5c619236d2c5e26d8848962b133c30c91b4952f00c426f4a9588ee00ec908414b89b606a40a54a8780760094777414786020c0c1d140d1860e0c0c0af40b981a2308c17f80b9050601e43f087c700561fa441a82fd028e3ae217dc47705f3075404e40b981a202e4611417f82fe06fc7b1822f802202720a7c29121f63bc205cc22f089e11b405c82ff05fa0be42bc875b032e1494293849b099a139c20092f510c63b243e3802b013a068c0a7829118990be617d80b908da08bc5f182f885f702e4236822f05f60be2328c37107823d0217dc2fd05f60a443288a6706fe29a217cc2f917ba2a5c5d3817d037e02cc04e81c1000a004c0228a8720020f9410a422f97ce113c05c8be118660bf417d8291229a08bc3f488271fbe194454a8bef02ea2c541c2839716d52c5617e82fb162a0dfc58b4bef98e24c545f74a9599764c545fc4651889e19443068a94987f13c489a4bff97fe100a619c0b918fd30ae222852697ff21b43f5914c97cf02e463f8be3a29a1fa4413828723c52f863ad86510c1a2a5463f4ba79866466c6424a97989a49ec6424a9585fa0a1c649914c8173034405c8c22952311dc0e580a0919716dc4654a8f8ec22e9a543c071066a042402180b108720082115c69f0d5e16ba084cfd321fd02e662d8a9105f2042405c8c2b0c964b1c3a2875117c20bcc15182b1056a1ddc4fe82fd05f631841158271069e0d6c5438a93151e2a5454b911f0bc6072c6624a9198b6192c3a2875105f204245f082f3056a1ddc15882a3258e1d6c05c8c2b089e193430f85cd05f6330c138834f15262a4432c8a9697c30bf417d92aa82130ae423c861d20f6423417882f3014204241aa83d71d652f6e37a810b06692f661ce8153074909e63a8927684572ffc4cc8ccc828f0a8c13c40b9828e0be476d80b9191e2f6205cc14705f202e417882f30136098c1eb83e900862f6c99740b9828e0be476d8c2b05fa0bec03a82a305620ad463083e905ee093c05c8be70c320a041458ed1045502e61f482f700e23a9c021809d085e10e421e864f0c9a1d5c3a285a50d76088405c80210052063c800821497b30be45ec82f105e60f5c1f48bdb18da3a9c93d81cf18952f6617c82a3056a31841f481c5037e0bdc7538bd924f62f8a0a3c2fd028e114c3ad90ef0c9610f430684450b1a31f45f0802b188d051e17c8edb028e30fc912802b01360274151843d1921051e17c814705e20bcc13183d71d7200ac0849225265e05d45f141478346079c04c844f090a4d4c0a381d50afe1d441f5864b0bfa0bda0a3c2ff05fa315c03b87e11d92051c6284edb857211e430e92f3211a19dc17880a102120f2c7534c3f85f230fc62b817509e2497c2778be31ee931de43687eb247d318617e8c6118ed324676d864d0c9e16942d3875b0e8a330c64882f902ea315c61f8be322693b6e2198453198630fc648c0770fd220d46484c3f98ae058c0ba8171211e30fa661c2fd19860a2c76d92509f7b0bc4179835504e1315e0ba816718ad334e229875b032e3ef2662ccc50ec2334a83ec46120f94c1601d807104c2018498253378db216ba998c3e305ed4c56236924788464d4a8e2c12920a53b6e76d82789857323c6154c9185164712623d3311e8130ae2278c2b188e03446114c47988e10f4326864f0b1a4b1c1279234988f00ec8cd927b05fa3d0462382a30c320a04419883510ce1fa42009251248d30ae0688c2b08da034461587fb1986186401d82fd1e820a8c648530d81fe04da983c58d0e5a192a963c2fd05f60bdc955c37907162a1a630c6191921311e01d809d0ff60be45f38c472556318295fc17927014ad62339354a437118c90d50d782d2435a81ac28d2069435622f90d492030a14480456f9f2215ba42ac2af10a9204e0b78812a547118c9ab466388c2198a0a6c16b029948b614b922ca2370a1c88d4ea38d023a8a263c6f5098d4a762118eeea033114480c41458f2a0512948c28926a14a3601292a2815f0bfc05747c985fe1f2213ec28904f9422622b90888687175c1a15285804a4d8a295c45f0a551ba61d986e8a4ff119c99e45bb8bb616ea92ac469266d48de22a92c6a38711440425037867e4a127bec1032521321e23c928c91ab070c46a489d8bb622725f9c45524a92fc63da8fb897bf1bd47be47078da61c1a3e9c43d0c9d1b8e818840281a30bfc37180d105060a6c03c87d30fc200b43e347d397be2fc2068cc5b0dc6034417f864b0eb62fe401687c70fc248fa371c6e317e62f7c3e98c8697e740dc5f94c7d906620d443387e9080a31f403b503797f61874656860d05fa0abc648c281106a1fa491f4c7d82c640da5fdc75b08a645ca5f9c04f01a2470c30e8cad08ca0abc648803717e51b8e17f86e317f60a0c03c87e90fc220d43e3803718fa4a2465691c585fa09fe30c827e97f71b8c62d8bfb1d7b1d6c32546e385361b8c647c75b0c96)) (q (ReplayFast.packedGroup 6 0x521625580e8a90741d47424e2988be119471491791c8549ae92f926aa69b06949a654818d5612aa964c46509b606dc964519d804a01a48ce806aa8ff0d7c09b546f877e19da1e1c3c303c50ace159946ea7cb0c1c9f2547d8316057c1c19136a11f060c847547b8ae2121aa3cc6f30dde1822a3bc3eb05ed51d61b8839ca8e70ccc1908136a8e3068c78d538b883e4e2aa37c2b7066951b69fd83970a4533d60ba817119e951ae75382f0a8d309c4178546784b208b2a32c44d28c71094241546187c60bd2a2fc41d08ce120aa2ec0f700a5516e8828ddca8b311a42b5841d08fd515e0b88ddca8ab219c8a542ef87d60bbaa29c75f209e1e343c98abca137168484d923ea82f0a3ca0b5451837e0582a27c17d0429513634e86a90dde16c43004f49a21e4a1c7a4869f0ef9512e279844aa89320bc43f501788ba405aa23c72d27f54ebe2d093aea88b108c843806d0412121a8bad175213d510e2e090cd25de19c44e584c50d621de29a1d3432411205e1d08817073551062318848a84b1cd4a12543f8a8a19c2303c5b10c0d10b6216943d9e3e142aa1dc6b10eb9432e8659118a8731cb4a1a54378c1e19fc31b54358af2113429354338c1e19f431b4fc3805a3f0aa18c6f10ce550be2359014a85b0c04181839aa2f310748bc52bd89c24af2a15c573090d50a6096806ca84f35fc6198da4a84b19fc9ab54238af240540c89080a0d719fc835542180f241748c1541f8b1a3c4aa0ec6ef0de21f0aa05c8671e310236a05828305ee0bcc12782a30119506ea0d821e811b00b44be805502c61f6410d8ecd0119506e07f821a9f57183c33e8faaa833440403c541785460782a0ac57d090d4266231909883c3078403c54138846121a210c42127153db60968f6ca823503436c860aa81f13e4424540d8c1618242c285b0a81701e43f08ecd0fca1f74016805302220154127821d05ea068c1519300a8131f8c43288c6875b093c1d65407854602360d1808ca80b10e42188484a80711342bb92e4a803011c20b53ff82ea41329fec1670352447a826c73520994fee290852718c3126c0b18c60a7f3139c0c58526a07300ec9b79039210d4fde226857708fd43ee0c290faa34f11342b591a6a14f05ac8db90a6981f0954607914ca7eb10d433b499b8ac6266a9f9d12d1cd14fc68b28e84a7df408c9f6d33d0fd14fae0c28ffaa7d3167474244898c1e19f424444dd89aa137210cc3ed02fa0862815c0b120553f9e0bb87351fcd030e0618052a66705d40fe4b1788b62c5a8cfc1672666467a9f3c3d1040107fe2b283d103fd4f9618080ea897f1a3425f53e3849217428cfc167233d4f8647b87629e6b3cd481153df832e14929eec86721cd4f6e2d090d189aa43429ecc04708e610647e4d28304923e72788cf111f914f5e30791b6a7ab02d4255484b8b6a212a959d3cb256643729e9cddb18b6383a9e8c8631e314f3e88c889727953c460028009037e05ec78853cd813a0044072834d04294f2e26a84a302da141a9e4c19301014f1e35890050ab94f1609e8ac28aaf1bd43788556a7870aa49e0c619216d4efe1868360a77b16741429212a777213446253b9a74a3c629dbc4db24014ed61ac86029fa71eb41624c17982e30547e953b187760b029d7c4031eb218f29d6c60f101122a62478ea901c9206640c88a8a40721bc9018848a757183c22e88489103168414982552425049644081249dd7128424e8eeaa3cb046488c84a302e647927b2d1191eca46d29d4caa1159a0efc3bd539b899e48029c0c61512714de688c84a302e64b3e9678868a6c706a426d853ca6c3128c7164e399c7244646e3502b8166077a7a5cbdf01da039c1a88f4a95d70e54074463b8c2a0a2431d47598eb240aa34dc48b0d362baa9abc60f0c75030e06187c6a35306048d4535590fa22b444e5351a6a23c628d5d1ab10d54d46435933d8b4246aa8f6c32b23d940d62d092129db70aa454244b98c2a40d2089c19f06d103ee2db8eda814f0ca40ef4039814e00e408984b901f54cbe4328f18a60b060c0af52d981fe0cd2963c19d0a454ab60cc807ea5570a8c93dcf1910d620d491fc615051a09ea835c60f20d5406e8dc901b23f5478e1e082c09db7186476d4c7f88e631fa8d5c2931f9a18548d58ee2a36b05a408c80a9224508be23b81d5045e0582771c2891dc546ae41a8827045a0b4c13d513589aa44d28cdc2a3250518fe7e6863ea26b05a4283512188aa4e6a88fc3d10aca07f287fc9392177133c2b18173094642ea87dc4e70a513f7e15482891fbd203608c897102ca02a440650f789b643dc4b8507b917620ea829c17320a52e663b08b98a0a7128c876503189ce05727efc87f203645027cfc5a1052618e27cec8f125b24a0a777c6190552448276dc2a90cc93af61e882e69d67139c8d54df78076011c2124db7856a02841de82f29017202c6db817102ee37da6dbc80b1b6e36f2666cbd1083a1732662c16f19863c8403e41d78086075a661c4d502de142265dc6f10dea072c2ae4c93886611143274c91808a2322647c2b50141321602388f1038a232263fc6f30dea31f6023841a98e3128c956911898db123c2554c619f3e01f20e4c2b50392026a62dd1192062437262bcea90d723b2a628c3ef04ce0bda626cc95094630e2625c12d20a5311e14d8ebc9867) (q (ReplayFast.packedGroup 6 0x4dbc15190750ff638fc8b98def26e237a2663ccc7150f108c5434f29a62a113414d875b188e2fec649858d0c3e100c2d7886d0dbe1fac79452039e563cb443f4e9d8b6e480a65ec7e10fca4f7474e4c5f98be331465e5421837e513a9c1d3711c19471635c8ff5261d47063b08ac0a14f47148e04e43a1ce21fc74f4e3f851638fc853887f1c8530ae0ce8c2a998f0a6c66353618e9e1f4a663c19d29113176663883310ce3172853c82f21cd38e614d94769bcf379c03e4cc9a6c2370a663cbe118664e0a62ed0e71c71311607f81de988751543244099838a3ff401d87fb037e026462188c91992317c66890a71889310e62e8c43199e429c66353998d6a17329c1c87f1b914dc6a2490e6a57b1d6c9fc52038d06198a8b9c17100fa1fa441a887f1d15429e30c90a6950f4dbc158846d26a6421c3fd8a8704d201ac303848701fe51fc830940d28021a8c8adc54709891d4e3a993f88e8f1d1c9cc506f82c2056c1bb838105ed181e37786f30d3a1aa43034f738d4e3dca810c6a10c4d3a7674f8e9d162a3a42620c57118813e9e36f84ab0d6a16ba7c9c02d22f93bee1c980ea9dbf376c6198e769c53023414591629bcf4f743f24a89894639da463c03721c9098e83a8e32824b11345b6856b0fc2218c46340af863a04e2046c125011a02bc1318dd88c1344644348f1f1002128c62d80a92796068c9b880ce84c744a473a41258c12049404680af04c62a241418c470b1a100c8bf88631d9a379c0b88e309bcf114c6e382511bce1d6c23181b124f2024c1578dea9953405421e8bfa98ef010420f8f929513065c1f4829b0eb60e946238965206518260468da8824b520c046c08d024a09a4227842328be4d4c76a848700d610f43048283283e2a225bac32f063a04da544c44f0c922fc4305460985e222c43e985a517e22f443044a538b1a31dc2014247a526091c19a41259512294c09280c3155744a468440c38516030c97a41259512023405c80af051633cc03c87e510ce100c2c687dd0fc221bc76692f528424bc4092824f155645e46e74aab9d9a516a544c0af0516509c529c28b04c60232061c0c300f1258e18e8b748c0b114c3258c9312c6149a046c0af20ea0234134948714a6108c03c87e10fca21bc43384030b1a18142da852b1bb644a473b8e69089a517a529c26905060bdc211806b06ae294c1128223155627ac5444c758b8641d40b88e32811b41d468780af011a521c01690750b861f2684a8e32811b02bca4390751a1e41d42e191291cee15e41f4808c81871f943ee87e1005a030a2e1d0751bb50c5e43280b5818e1002057c28b015e02d418b8c75283e170c2278beb25ea01e43f2886708061f844378ecd017e38c4733845f006e14ac98f8ed7231a4e0c11c848b18c6223c45687c90f95170e61a8c470b853296020841f1f31170e03c92f50fc2126c2e18e751c1a39f40b78eb698eb0a2ca0f8317016a02bc145844f00f21f846868ecd220a3a1c14d8f0888434d647d38424862f02bc210831698e7192c3268f0905ee0bc430f80f117a2180a18bc0af016a0a2c18b84fb00f21f846838ecd10de3b5c29582a30b6a31cc30e8efa98e747bc6884b6d88d215ac95e47f99f7203c410f4317815e113c05a828b017e31cca1092f500f21f843f287dd10ce0a6c3fc4125a5e20d1c016845f263e103478d8ed70dda03dc11b83b502420c5c8c781248ff3100c2c686cd10de3b3405c864d1e122db430687f908be4c7c376920298e713ec0574b7586360b225b6c86f1d9a1934784860d0ff2117c98f8f1b109203dc29c888a8ff344147354121868e00b40904421804a09a42278423253a1084769935300d6121ca3c803f20c210f45f891728b2b09a414d903284ff4d6424340e18536192c3ab915a816b36a4057828b04c603842278d8d1b4a05d48bf858d24a21f9c78f87e9106a3094614829b036a1934784925f0c9636bc30f86211b5a1cb43ab85670d7609fc66180b506c64c146c240e185360fa407090330bf617f45ba941516e62db43d18dae84c701e43f288670806163462340e1889e30d4a2f829b031e0fa4819942d24be192c78482f304c61d5c164832b065a0f041e384c922b60e6c10a80b501c21262128c56b188106d614d932c835f111429440af851641d405794871d0a009483a826908464a749c5942900d600fc7348e33026203cc03c8e770fc205d4437917f0a56163483740f3890e51e422685771da6408483040afa0ea3a141459487291a02fc83a942100f200b43f087e525ea3b343ee886725e2100c1a3858d015e03cc0da81170b2a48942c6824f1d9a00b46548e7704a212743e381af08be119473491791d1506be8e481af0ff116560ba8e76836b31cc0da40f3a8424bd403c87e11d9a21bc3f288670fba4bc420186cd0b1a00b405f84f501e648940da8117231e222c98f8367889a39fca2c8e68836b0d1c127802d18ea38a4090c2510122023c07a83b51dbd03ce22692f5093601e43f08ecd28420444016816301d238cc8c78e7f0ad61384a3640af88061b341a3849b1d9200b405f907503ce508c6548ca51cee09442ca849d0f8e03cc09088071eee02bc3eb81b502de0d9c851548da0ea343aa45c4631f85258e0b18962a9131d6c6238bfb1926187c3aa85aea0b315ac82c4e1782ce385aa43d0751b55) (ReplayFast.packedGroup 6 0xfa414d839aa927064c8bb4bff8b1a2ffa9efc75b27bd524612c8a58a77b095c9de548f850e318a9c9c193269d0c160388305060e0fe49c9548d8c3a114c9395489825a4f92a43c16f22fd51de1818301053251da1b4c17b06d1520e12b822ca8ef0fa41cd52c185364b02a0cc28b283151d677a82a920134024171405f8efa1ef202dc05f00b60082a36c8d123e1516e2d78648a8b3114c0ce875b09c214a2a2ac0230105513e0119088a89309545285221830e4882a22c2a726be50de762923ea84f48043f74a0b8232282a0a3c19d028d4886191832706060c1c0ac922101a1500608c8c38828f1d6c0a353dd8c3a2fea609d07518254e3683a8c0ca7071f849d35331857211e430e8674a57b062495e50c987f20c141838025219108be276822ea63b062c95e53058a324af221bc6cb086d435e05490d6a57b139c06852ad833e1d6c14f8146a4df039c1a880eca473011c23983f900e2500420c8bdf0b8a4e32917c16719f548463f09250a3c302cc1b79304a37f1d048dd42f9808e11cc17c51bb8f8a1f04381876f066945ce3968fe080b3096402c5147898a44463589240a1c7161c2e6509b8fc649c284bc19d0a51138e2d384e2a0ef093c8f04be797ce1f92835c7350ace14348dd889aa09b11dc908504189da075491750178e5a1432807c45325793eee1458d469f43196c43f4f298152445a44fc1a912e2136c44f4edf86c64442749c1a92081198e45186629c873a9c6024e3f830e218270cc4ed03aa056a70bc0b32609300e0138c029c2b13540b4904c9bf300c422e92389bdf0a348354deb8e6a50da6f4c0311e3242148be4d6b852e45d26a0c5b70cfa09642cc926f212534f614c8187238534be018825921c6137a663c46d09092f8614c8ebf000a2f8262fc6a30989312e09e8ba2983f068c8204b258c322c9260ec51d0fa516b62d68221228e106a60dd0971121305e34186649813019418e930c93232644113899c980b0a6c9984c0385324ab25f0d27b05463ae25b5c827152b0a3411643ff89f20ffa543c6f30d3a1aa437785b10c05026604c896585324db2474c56b03bd075e23b81d6916f128c26792ae84630a6404141c9851a426a04cd36f0546072404c82308ff70a8c118d27b1ac1072601d8231259a0264038936f210e11b498a8db9040a07240128c4b05d222dc7f18c1120ed07262368231202a421c0d192a7259a02643fd81c91a5e350462d8d6a839311b484382311b72082c0e2936f05620a8c9539315007607247fe92cd01322c74431896505ee099460b8b6b11d125961418be091d330146018334846308c4012846d201e0ad401d8a8705064b3404c8071262a36e466388b718be3f8c60891be916f0ff421884430c9e4cdc3264231807611b404e900f056a2a1c96680990ff64c5411881d703aa2594604824f04ca23a460d8a950b3a30742db88b70d06359260ecc1f183a0982604c099150e11b480782b5262a08c401d809d03aa259414192cd0ff6113c6dc935305ee150c20f8b1d10d6228c6b28d5f1ac6403c151803b013a01c434183e3261a0194006844b0c1a405c54acc09180e2a524b2c2831c720bb44b24231a62a11b480782a3150e4b3404c87fb1a7a08c46b14d3d88da403c98a82b50ff636e48338dee84630a0c966844f1b7215fc58e886b10c618644518de91a7a1d6c62391370dbe08c269ecd3f1a8634f4341907c9bd346dc6ae4965836a1d444b2822b28e9227e407889f0a7932f62ce8fba98bf1fec0eb8dee983700ec60c8c1b11913176354822097cf219c2024a87a59a02643fd936f262a0a8c5434be1a8922c725ecc2a310fd2c768738d5e950f357c873886b106a21fc6b14099851602648438a87038a51149538ffd26de0ad4158846d20ea1fec58e812d1896099417682e91ee64c7480a837118ba058c10f83a10afa1d7258ec09920ea3b7c543830988da405204cc28b013108c6327864b0c3e16ba04cd087150e11b46dc82050416157c80a81c5288a4a9c9b782b505620264625824f04ca0ba47b98371285a0e6c1d0907706121cb462f90e70b3a08c204cd087150e51149b7829b2066093c1328bf901312a1e145907517ce2f643fd936f05462a1c71f8b1d25c62f8403e87e90fca20d47214b1d8516421c9b782b5163a40ac3fd907505462a1c5ec8e3f17ce11b465e81cf18ba00ec0b18175251a32fc66088c8997b2f8462eccbd00f92f860ba8e1697b30a2c23687fb26de0ad45438be71b7237bc971829b0abe0a8c5ec8be10806439c2c68e870c964e0c3968cc497c321ac43688350fd621fc03e817502de37e25eccbd900fa1fa43f2883510ce21fc8738e9297b32f64435883510fe2f840b38e1897b3439c71881671c292c761458b1c96432f640d04b1d9bd20a2c54387fb26de0ac42369353083e17446dc855f17ce0ad4151908700ea31746f792e30a960684405807d0fca219c201858d05362c7458f8b210c96175c32c872d1d264de46f54def8afe0fac71c81b50ea23d0c11590b297cf0a2c6f78be708da419c226936f056a0ac484387fb033a45cc07f81311ee61ddc79484e10ad6154c7d085229e5311b48b9908701fe37bc0ce8f2926de0ad483a81df09ce034465591bea2e737bc0ce936f004a113415a846d210e12142b5902b1346039a721c8671c8537be7948de9950e))))) (q (q (q (ReplayFast.packedGroup 6 0x1144139857d074a359423e844f12e60334036820f12d125ce6b08d5f0b2e1a24625496988a211341d282730ae6113c2be83c117050e9617083a4902f128c0bb92dd213d0e961d2844f08a20a821e0c27308fa11340968f99004a525c1e0806b0022039c1e380e529020d3c83643c184e611f40968f99004a08540088972874b25a41398573089e11341d28e771cfe133c1e08205031e05f4843916e8783113c139857d12d2113473b8ca7195611f440b812d1f320094008803f007a039c94683351e9a4c4c1dd83c10741205e40b8dda874b25a4139847d089a0e94035812d041e084c58d8f0f94ee29ac754c2dd14952c6e2568e4d037a372c0bb8b1a908b421c01d884498af29dc53d862f14e5205e0bb94aa874b08f462b896904e615cc2be855f01a2113421a842f102e4a9c843803b1a5a081410582c1285a4bcc8b3834f07370e6c1d2872306e1205e11e82a31f2a0afc4f38ea9102e058c03e8f0f0fd21f847e68ecd1e4610ac26790c71d053c3e03e87e10fce3b3478f8f0f1e47398c76b8da49e1f141c284873516e53aa6096818f0429315e4b482730ae615f42af844d0866393472b8e4f099e1cd46628c571bfa372c9538f95215525a622782e112d1315e0bb8f23213d2f5e8b880e4975b401435a85ce8a674e248488532975310cc21792fd26964c7a3fdc6850b6e2ed2299c67d0b6e183c22e866484e7113c22882730ff60b8604c8e2884e7121c21180d1089e11342288433085e0a8c1398e511ca635347248e4d1e4e218c766886f05c2366497e931f034612dc2aa8e4f099e06dc2998dfd215606f496f8dca85c33ff49c08e4e84e7121c211844f08a209cc1708d611abe165c345813d26110b869f882950af63c4a139c48700c608f413982bf090e018c211844f089a114415192a7175a2ea41708e771d0a383c0b78de685c32eb412782e11cea38340b78f0e85c31a2c2cb840310d621b47ec87eb05c201f41e6922897530a8c5d44bad85220a4c6b04baba252376a5d4cd612036357a5c2c009002201a25c1cd5d1aca356c6948d61099e52d439a84a326852dc669682c0969316848ba48f98d7240122bdc5a127d109ce1dd83c70439034620f848701a24d6c9bd82490de6107c2178041082e3294227844d0afa15cc2bd827304220eec47c4273a6f6107c2178041082e15f42b9827308a211342278ca50de60924068857b00d64d6c5a48b71027a4ddc5c08c5717062e142568bd6970b12b42f18b7317392e0e5d48ba50c623a325c0cb81175a2ea43c88b8297032e043c687a317552e065c287891701315e6ba82971d412f5e5b98b9e96930344141832b06360f1c1e08b488af70a0c107857b18ae3aa41e086a30d621d741d04bd5a2aa52845ea8bd7296552863c487910f062e6a0fac6b51d5103460688451089e107c0fa94a091f3082c47c54a180d60ba41504bd78f461e343cc8bd683eb4dec12486f3083e10bc0208417194a113c226813303ea121c2be85730af6315c75483c10d461ac4188875d073d2dde3c0878b17212dce73d84a31bbd06f672684a31b95034620f80d1037a0cac18d83bb078e0f040fa8b49883e10bc0208417194a113c226821d0afa15cc26286a30d620c44a5041bd81a24d6c20f842f0082105c9bd844f169201ac243857d042215cc5b8813d26ee06f45bb82738cda09ca5b8c24904d2170416341bd96e606f45b88e8896df0c9c35c84c49693107c0fac20f090d03469ad937b04921bcc20f842f0082105c65280d103ea068c40b88f92856315a47cc04100d608541768355058e23e413641bd8f121e445b740d1886603441e383c102b9034621980d1037a4d6c9bd82490de6107c19a8ecb00d6099415f41f5a6b632949bd85b5083e10bc0208417090e15cc0fa881786360f641e0881683eb07d45a4535ba6f60924379841f085e010420b844f089a3ff495390871a5a071426286a30d621ae419a8ecb00d60d541a79415090e1d749ad8371073d4c0e2ce930297cf2f9c03e54d3a1d6101295fc025257d53462af92de824304848c1452389ce061429154cf8cd209248714bdd97ba226e44d87eb24a1478627891e083c30a5415381e088df13b403983f908dd528e7628280a0ab0aa414394a307a24152a66c4d529994b1e2b592c6a99b21243f09192a99706647ae54c985f6075411794c7808a478c050534988d24d22a62c1d50ab1530e3a89278a7ff0a549cf87e90fce3f3478f90c708564ffaa60c57125c941ee14482a7218e41ec25f54bf91e24b2c2a39324a97b15ac270875b033a149aa5dc5430909162612285890b9d4f0e14293c2a973026404654b786b21b4c3dd87088af7084c1ab857aa6ab1bac2c09354a9031a74a404b458d721a942554b37968a2d0c3c58b36a96b15846ad410181fe040404e54b38f022a92a58d453158102be19780aea95f421487354ad851e318a7d1c46d20cd215e27090df1f46215a696cf41078e02725f7cd2d17de352a696cd2d1ace05c46f04d2d82e605d469645498a92150422554ab89ea128c2568b1a990b11cc64254a988a223faa53c497020e02f2485c02d1215529636a870894a3297452882d51499528e143939ea9431d741ce549f808e11cc20c549d901e0522a4dc303060e06fc0bc8158a933063ca4a54978d4a1ae41808307095603b2a4ac3030602) (ReplayFast.packedGroup 6 0x4bfe35292fe969b16745a65387a20a1fbc3f888650fba4e1c2014ec5a2a23b1488248ef91de01e227bc4f72755522e16080a0a9130b0454853878bb64bc2760c0791d823b924d7c6a506321c224d6c9ad135e3f8a946c399043d41ee3f4883523b522e645c8f2d23b53b661539437220d15362a690569a932af455f8781158134d63e98db89a670ff42218c908f9b1f342024d3189da385a695c4230279348e3c08a62992310c432785b0835f06bc8774b3585162cd25e7c3bf0ef12ef61df87b107ed202e4058bbd1a7634ac0b28d48979b11dc5964bcb8c2a41ea5decbbd1a6634925dec17302d2348a5d9c16d1a692d2614b8b488f170a2c6ad45018a021e2a5d7c2931ad111262249386974b0eec9494275851609d25d1c5a114e52e860db92b2956b0cc4648423f847e2ad25a3c4a31b752d0e5a1816f02da34c25a1cd6d02d6379259ec3b31db12cd61428d4e93bf34a44ef8d5a965b011404e478b967a2cb427e8b348cbb2cec94643b78cba0eda374c78b0dd12d0651c8a3b0f0228da59fc5f912a923de5188a370bce2892374c6f911ee1ba2280cb3f09fe14045d94b3f975e140c5de423f82c6522411f4b3b885e10cc2ac4b39877a077a59bc099084906be21a81ae962709848ce4b11966e2c443cd878316752c465a387a116712c3e5898b3f161e17745884b3f8bd22cfa589cb131686177c5a04b63842604ea556c58d17962d8a443c887174a2e842ee8ba2910f221c5564bcb8bce178c4c44b63931627fc2f289f296af2d5c5b18bcf17962f32a44c5030a022aba98cc0452631026e02282b101352ad611f8a2f09fa28b211fca39156a13fc55f40dd8692222206bc0dd01ad08ee11f823aa57f4a5420d412188c625f489480770fca1f743f08ecd02413f2e09692be8cd711142ae8fcb0cd60f242b88776a3a305cc8e8453b805a14ea970cecd1092023c26692e0a9031fdc4cf547784b22fe2a3ac1b1291551ae767918ea2bf457c8c7546788be4c7c77384b7088a437a092c4e10249195e32b840ca663187404f82b926624ba4050867701b21922077c03708be03baa25c7051e7a1b44324542d88da36e29f8c1b1016d08ee11d8020a7d3145c25653b38d82178c37d53918e4a1dd2924c5a124914dde25192de9fcb113c32742c7847a0b1a244cfe509113c5603884791e2918260b686088edf1dbc1e38558a4b710d492d44c991e2027402184c892ff4ecc6fa897f1b09476636291f123b22372869c61921a514ce1578532a6b70fe4212534b8d6a1abc27953498ace1594739534384fe1212994c46925060ac46fb88f10572151c2a1841b21c62d822c5c01f04421ad4357858b28954c8635a86a109552d462ef85d716a14c2694382f49797177c5ad4b6187f24c225abcb5717962d642ec8b609797179c2f08bca90bf217c37d4b578bd217742f18b56a6234be437d530988ce112a47ec65911f9104e32a8bd0821b2f7c0108413021a132247ec7630d2a233c47e52f7809e04ea96ec57129514a960cc92a4a04b11a48125069a0d214aa7b1c6770ce209242e743c388c605d47b140499ffe3acc0c2804907853ade0b38eb6a2af4c846224eb79d6e1f849934ec7a2ae3b1c98d4ec3851a3b0a946c46908fd2a064328a80890311442405259889e2e1a924c29717cd41ce2519072a453124c248815ea327464c0b79328a417219487351ff915e233242fd2f90d290f563ce83d310be0f5276cc7170e724bdc1b54ea19db23a8279fc66d1e7d44361e4910ca21317c488451fd8d8a3d4c8f848df87a6237c8f851e7863a0cbc09d4b778fb601520d6c78d16ed00e60d68038999b09246664c8598fe3212751c4651d45476e1428ef4a35f064ca3b516f88a23b4a8b3c0b323b545560129488a15f11349a4501188d24042636c6d518d932ee23b8cba828b0d240a243ff82160ffa083c107235d211e0ce93908dcf1b9c42350ad8b3e42ba1b2c2fd06c92a5e22291e690eb2a5c2db866310e942ae3ee8867215a100a848c72508953fa6988808b01413e6612a88249707119c2288b829ec747fc3f080769e4706fc47845a38b464d52773c0370ed611d4077c6770ce20a8c2da80ee989710742434bbb8ae652a21dac479013e321c08441b984aa015208ac3b5068e08d408a81b89773423402182b91b6e51aa5dbd08d013e49625c5c60f24163b925c4c68528e92e1e23584849707108c2414b7b88463b4a58dc9cb057d25ce33889cb20ad25a64a18ef891771a141568fe88c771a3c75e405780ae3b9ca33462d883a4b9205bc46523f9012602480b7082e042c7b14505842e086c1ab813882ff11b40bf43ff8a8e43e21e0c5970c1e22ec432884d07fe50ca1d2c423282909ce19582be81a303441398b8b0f3a2eea139c7830f222e22068cbb7170e1e1c5dc40cd84e611f42b9857d0abe0344227844d08a20e946068c111aa6356c6b08d651aba1cd422d84cf019a353434683c10c7614140968f99004a01ac00880e5069e41b41dd83c7042914166ad84ad1a52128c5bd8505249218b444a8867213918ee22882730afa0e946b2844f1ac203346a6868d089a356c39a85731aba058c80e88991f9a18ea1e0c45104e615f41d2844f01a2354c2b98d5d08b611342af897312d20f024b9cd5b1aba133c6b08d650e6a34a42518615249125a60c78b82819b)) (q (ReplayFast.packedGroup 6 0x1874227944a9fab128c2838891112a2124433860d21ea4272449c893109a49942844f5f89da056a785c0891c513b0614a8ec09e1344143fa88a30fe200b430c82af08ca4e1c85586649deb0a44665c2a722d9326629e82a30ebe19da41cc29304aa20e2640c83123b531ce955928298c718549dc47b18f621dda630d2eb26353166a4e87ee98a7062c92644e988d213a422548e9889e169c474864e8eab11143aa91b2985f34b40ef4c19889e3c22603c02d13253006153901a8833012c2e48418977324d49734b33a012476a598c02d25e21fb478148398d0220e2597c42322dd2bf623c8bb895f744ac8c24ae78cee161c2e749a988d6113ca168eff05724a0c99849438062250c02a492d850e3bd2474c7450d7520365128a3505ba28aa28dc51b13511b5e3d4927688f7081c98643c7878e4b6221fc6d51f810c4636b835306210c169b090668607067c9a7421788ce4ada0f2c3f52091001e0f28c81235e001c60641e5800e30340f28c81180630e20f2c05d17ea1a9435c80bf09620c9c02e83190276001c4968c81017e329c6068c67089e0a7408c808503ca326410b92ad1899085e406820d830e314a0f2c0bf0d4a0c64a54825125ba157c6268c950e1232d457d8afd0f2a4de206fc119142d001e64080df0baa023403a805d000e00a40f2830518722fd463392331915037e06f844f257a01c4a168c191dfd079606f844f00ba3204106808d03ca17542bc934283cb001c626820d1902037c22786a50d7212c418c805d011a10042ea886910da1c2c9a18f1f0fd6157c0f2807d0506085c93c872d0a1a325210bc5d5064a0c8c1648ff505e608445988b330bba2cba0f2c1e51901083664080df186a001ca1683090abe313464a8c59255e07960b1949481bf24b46534007925a329c191832706060834002843f08f623a40038c35192a15e4759942303ca037c10b4007841a001421f88e9001a001c02e8319064e0c0409d80e9089e01746408c010d721a94255849b089e143c5738c07087a1f4c3248283182b16343e64c07889e320402e832506460c64225861d011a4bd416485d5050651a2474c05d0d4a0c8c18c86b9064e0c04236942d013a301c09d80e909564c144744c078d4a1ae418083090412521223dc43f00ba320435283190d720c9c18084f5095603a4a4c813a887f11ec0b18c81089e3bfc03b87e510ce10fa23dc20d180e00340038005089e320423d8c151d72027484682a3040a3064a2f8c2f04a22dfc2a1844b0c1a322c6578c53192a1174a664c2f82c60c8c19381df02aa0a2c225807d0c1a440260cc05d1902109499491c4982b157c0b1844f00ba320435b86a5064a0c6404685d50e16109413885af16ae3fd430e90830c921334289872d26723252603c163285a43ac640843fa1ce0232106c44f00ba320418c8327041a0a0c21f8c6127ca04ec107942d18034d0c5b5c5d5011910fe02e86a5064a0c6435c832706020c1c07280ed027612ac184843e841b0174352832506321ae41938301060e2dac10680e501da04ec255843f8af24054a02843f08ce4bb2106cc8100ba0c941918319064e30049f2813b041e08346dc8f0b05e5300635286b90956146428f860496d7113c02e8c810d4a0c6435c832706020c1c77f942d060a10945b585fd05ee2d8c07580e50a3212aa5b5c05d19020c9c18083070c9631cc57393e501da083c2ad4ae78d4a1ae44d7c517095526b630c845d110521d634188749357096454a492d80ba2fd4640938d08a20c9c02e86b70d4a18a42d88c0306321ae47af84b1235e48dc6268299125a2be457d863115cd24b6a008c668d5b12dc29d45ab8c1e11944414417901628d2170c28b18c501761708655082e3fd435b86a50b5e320404c86ad049e017497f8887185e24b415781c90b5524b604c8c2f0c323064157941880bb1ab4127832305c219541928c8101320b2420b8ff526f60174030892d135626bc15789ad0b6e4dc41458c06935f023460c49ab980230bc1458bf8925b0b8432a84170d5a018402e8323064a320404c82c900de4b347f1892d055e3092496c6b70d4a16bc2bd89aa8d5b0b8432a84171fea1adc35285af1902026418c870b16ae30bc04682af183249ec2d5d2cd1995105e64082e10caa0c9419186ad084609a420b848726a6119c785906105ea1eec4d744178d6e1a942d88c8105c2195418c8327084609a4a068417090e01ac4d7857d2745105e35b8325084609a49c58fd485c3320420b82e1181a4b3465344179902105c35b86a50c5216c460a85a120220c9418c86b90e1612ac64f85ab083e173c8738b5710d6093c5b545ab8d4a0c64385892d0d6e0c942d585cf219231345ce4c158d4a0c642118269090e182c2b88708882f51446578c15082e2dbc63b9154982b32044b28c14a2ab320435c86a5285e12ac8aa8c4d0802218c6458c0d192a4b349c08ca6a8a3320404c92bd9c52320220bd2bd19160104233841f16de105a95ecc671932514464092bd259a303295ecc81194e4af461c8c0318194af622d912f192a303495e861521ee314aa28cc810132309401b828b22bd16ae35b86a50b56221a88bc031222d2dfe181830709da2dfa485cecf1215288e0b381a51445316626684d5099e3164181830728a14716193804708e642348e254ab8ec2227aa50c4232855) (q (ReplayFast.packedGroup 6 0x32c503884301ee04843ce851913e103de090879d079a0ff41fd83f90e0e1b4c2f78fc10dfa27744c4894d13f228147b886c906821bac11b89e3138203dc17e83a91eee20fc7cb89b914a6234a421c3fb0daa0ce44b784aa8a3327547a7898922e2210a19cc3fb0a32332a065c121079a032c19c8163001a00745eb843f22e203b25ebc163001a00745eb49238796248a065c121079a032c19c48f391e627c21c5c38b26b5032e06581631c2e12b4090879d1c8a140c4ee4e4582c6385c6ea40cb819645c450340cb82c604841e680cb1c2e0ce2065c1210f3a12b40654e1ba06e26cc06289488197277406589b89c2f110421883fb0a521b542584d1d9a3a28043d389ec9a3b1e743cf89e899fb0fec2554a07940e0482502c3fb07f22812665c6d5095532de1fe86d30b6131e6368871d0eb925be0908441086200341fd801d12de14a43cc896b087e45c436a89b4937b110c21c83bb28dd2676317899c931b26344fa822713792dce4f8863514012ab65569002936b039425849919322088c11289b494a70ce42fc89d4935f277436d89ae858b0f2c1624a078f3224da502c545098527ee4fd85e313dd27462eb85db13112656378871d1329262e3c0893692f30ff49d045e1931627fc4fc85e1131123ce4c48843844e26e219cc339140227fc3cc89cc846308c449946fd8dfa1e443ce8a068dfb280c3c38a0089fb1e4449f43398672274c3ca89d086731e8c3ce8a04846324dc3ca893a824308c474686fd088604842188a530c9908c683a86fc83f706c48c54121846235942208431003a04840fd849b28fa04840fd849b16e61104006801d1c2e060c1bd80ec83f70a0c97a41218242332c14192f51242126c0fd8cfd1a3a108c72b91651c3507ee0908cb718f20a0c03c87e50fba003400e9233164e36fc0888efa82430a0c03c87e510ce40fc63c816719960a0c03c87e7103e13f44bc8121088210c400a8439013a240c49281a307320e4c1c683810a4224ec48a891d1232157c3648339086e07ec47988431f2d048611881210342240a4bcc231024213d40d08b7312bd13f6492800d003a3bec27e844108620ff41fd8e7b197232d43a3909689fb0a0c03c8c7902ce332c3f3881f12f213f44818399127525e60b38111002a10e44bc81fa92b74f2c4ad81ed21b9332e1fc8e6d1c52395c6d78283199531ee22093a298f30484722812118f231ec14180790fca219c22184312192452c3244e45a0ea391268ec29b013241d468e522da4e21854918922ca7733dd4324498b8baa0ff44c589870bca17a44f793a113f5457e01b915e93170ff42ee85df0bae262c4c293a18da616ba9bfc2410ba545a64988659127d1bf66b2823184620a7c218800d010508c621894cb0462395c37e8121001a4d447228df11a3a479474c819f25ad1bf621894cb2656067c37e500393e226142f489f2846310c400682309edb10c40068083071a0202750c915125e089c4844cb787f239b2659c59d1d410df61418c508697089c4974121a80a0d2c68985790ae63db41be81e7001a007409082050412039c9bf41219cf6005421c809d088200746598cb71d0636bc6b2812102c605bc0ad8e129edb15e41be818d26fd211e0c992d686fb126c1a583fb07f239b4689803106fa12b4255818f080221b43ef800d003a400c8b4437d996a32e422184410862006c21c8579032e211c1be434b88620d2c00693c91ac90e2e006801527410d2e1c5834b031e1bf6256937e871710e480a434b8882003400e86fd286a15e41a5837d025a03941c58f6c8dfb240c37e8ddf02ee39ea9bfcb7312491bf600683fb003a04b49bf437d88820fec25684b10db650d21a5c44108620df2091c0f70696048c37e4fb1863e3ec29d1c01d02b60e040b0538d895a12629c3c61d08d619da9c0c2af25f94dc607493d501c94d0e227934288df13142379004a6c300b487953438afa331a99fc4cf0ac24d12998c5cb265311ac986d1011ef619c2967c4a3259e4272982c4750ce14bfe95c909ca5db09749514ea99d5229da973ca7714960b4c53250f588c6511279ac681052a0ab479a4d4fa8d63f5a3aac35b0ea92ece87a8bb31a9d4b6606491aea57b0f3416e8a509a4f349c0b98d4ea55f0a246a252ad89da11dca6252ab9ca236a404c8d0ca4cb1b7c28791ff892212aa8fec35707760f1c19a81030ab947161de83bb0141456e3ce82dd07a536f6085915a80b70d6c07e805b02711a5632d834323fe1a5269dcdbd02d634ea4efc9df21d705ac87551af867a050a8aac5031b7940de06580c7128d3d4e08c8e2c8d8b1b140628f53206d440633882490ced412e2c485cf07fa008281dc8a50a792f0630e8670894f129c254904a977f4dbc11e903a974315845d04755847a0f1a0d7c75b035d139627287210a5106be8778755035d2e365df8bc10f322e3260ac49b182905ae0b581771c1241d48805105899a50d2880c17102d637d40b18e0f0af236e421d875b286932f612b8cbc9f331bd437984149793119c20e9274978f0a447cc4b93978e2f243cc8b92a1eb05ac0bb8e08a1d737540b78dba9df73bec07347498c2a0a3431c433f867e47f239ec73d0e922652864c7450eae2652777c2851ddd42ae12a8b30a0931d6c87786490506507a2a7c54f267d198611c8661111d40261de81e29feb) (ReplayFast.packedGroup 6 0x45a43888d7320ea47621a0c2351ca224cc1a0810f126d0d0603185e912110cee4798952866f110c218864f0279097e0318ea0828314d4483410f80c6110c218810f0c9e32dc0a0410f9276110c2188439090616c432494050abe1bbc031823507fa0fec1fc80c70f5e1eec261800706760cdc35d86bd0e024d6c027801b0b96043c12f8985130e27443178e5e84bf0d044e489b116a2097a1a0c711018e1dfc1a083af22b6216442d8fb510f64a0439c86590c5e27ba00dc443001a006c00a8439003a0fe4880904b0ce10cde11a8443088210c400683370e5516c62fc89788677031c3bf89891372280c4e6833b0d961c441d783d310b621ec39c82270c5232dc4f844c3921224cc16e891c84bf089c19d80c713de279411b87af0f76097c08789c710560ebc42e915a869324cc319890c82470d241c98629046a10c400681228693110c1fe86310dc2324219bc3810247020415040c98dde1bc43df4063926610c421c848307f2018c21285ff126e048c11e823500c609ac19b893b086210e424180c707f210942ff84430bfa19242d886bf0f7e0f242ea9067280a15c43bf86fb11c6233c0648f4d0efa19541a486908193048c11e823500c609ac1a78319127610c421c8483018e0fe421285ff0bfa1afc3df83c90de20ff41fd86e50d761da416040638d7e0fe41fd94051276031c2b884c3024608f4218843909061a4c833877f046a013c211806304da0c6c19b835d069e1efc36386d31a5608ac7d386290efa1954416893701924c4434840c98bba27844db89db0192252a416c9ff13c625344dc80c913b91b4e091823d046a10c421c8483084609b41ae86931276110c324882d0bb31b4c2ec89fe905b3a14497862f1265176636989f90bb227c2369c9fb0bae17744f946bfa80a24ec0638123047a10c421c84830d2608d422183bb0f6619c4160469387fa0fe436945fb8e320d0e9f091f0824710e422181230cee0eac49d893f122224cc49880c70f063f1c47d88af11a20d0c49785fb0f7e24dc2ee91f1122a1b841c38d328bf717ec4bc41239276031c09187b32809090633a82410b9e0f562fb892087570ff41fc937e824724ec063891d02460eac3d794048757244449982d50756031c3bf844307fa10e41fc89370d7e0d141ea86750482173c2ea85f70be61bec97c869287ab0d1435f80c70efe442c48c83d507a624bc42e91f911a224c42ee86fa8247048c06346d38bee173a091c57128090326064812289970fec1fc810b09951b1e36586bf13751a5637085ae8c6318c44d3899d134118c65b986330c6227d21a5c57d280908d611a893b0d2a0d2a349c5d51266031c3bf83fd07f224bc300862f0ba6195434946958baa031c499877f059610c421c84830bfa17fc2fb892f126e24c431786950d2e244446682ed11a224741a293b2869710c421c83f928c60fe41fe82351f0624c4499834b0bba175c49b8979125d0d2e04c823507f20ff47c1893b1266110c218800d06960ba448680830c9e18cc0468d70869724c44998443001a10e448886750cb602346b991d7027a3a7c1a4c62f125d08d6165890912760d2c0a2c937126610c421c83f9028a17a446d8fb5046a20b402784830692109211ac0c70efe0ff41fc8315046a08dc3638911126224fc5e8865525010d260a288e71efe238c46785e90d7e0d24063877f086210e4a02848310be1a5c2b886550c5e24bc2f891690f66442c48e894112310d2e063877f059610c421c834b0baa24cca0284830f761ebc2fa891d127e23f4498434b92aa24544848431001a005421c83f90906109403285b30da60d2a363c3fd07f208d411b89111d5e24c22d8c3fd0d7a1b1c35f85b113e525266858947a25e3422416c34904be20b40a2494186820ea48ad48fd8e220ebc47e48f392d617a44b348e5888a498a41fc83f2071215e04c8bbe89d30fec27441db8536076a422c33d1f2d210e1ab8b62907f2114243423189c208c23d8c35f1ecd11ee1ab847a8e0f0d645de46fd88da4aa2373c44d20b1153e24a854e883311c420c46d5877e3f4a063c72d018d17bea0e91ba8adb096c37340c19d760302294c45f1dcd140e2389442887f04bc9e643d98c1e42b21c5c68720a90bf621a8a96846751e48304231889a4b1a109c56d10ad084649d80c7824208c40658359018e10fc221843912420e2c7a785f50bf245c4384869f021e0efc5de87b10cea0bac0a0c991130a260c1148980821f263c4fb8227137d03de0db8df4818f032c2f7844108620d64a0280f7042214a408786d5018d043e21f893e818f0f64108801d01ee084c220820b02b60d643778015140a043c19a823311ca24648b8801d001a039c220815b05fa25d44a3895913660504063915485fb0bf400e800d01ce10c4040844102b61c1c70d883f0a0625244bd89d9067a03d48d783b10df920fe69d8141120d1c1e17e895f12a225044b083b1067a03d496c86fd8dda3b8236ac6a50e11032e065891c8bdf24dc0908795126514662a381de887f10fc49d898b024110fe090843f0a3245c436a94b70bde275a36ac1210a321e0c21f94b713aa17be7a78121131a1e0c47945198a321e0c3c289e88a3328043c789ec887f032c09089d30f062732065c0cb12750ce6455889c81ef00341fd801d087e1b54a52833906a626d2065c1211a3a)))) (q (q (ReplayFast.packedGroup 6 0x1f849cf46e981323422372c2b9068a44ca370c0a906e5195e424886f0cad1b7e80b86488dbb20c449646d391723b92363c61d22391b160ad800923ed1b0e22b94548d7f1dcc33b46bd8fb22c9a34cc82305261664a4146939bc6475474b4691a4161fba337d20710c519869c98e7686e700dc1b94633a232449443146318c2a486a312c17b22b117ee43191188bcf244c72945d988ea17622f0c4eb075d17662758625075d138e08c8d28899711e4229861d08724bcc27184ca8b7304646bf45318a62441a2d8c47509c22d2c22a806f07aa18940cd84a724b508e611c8765111a16e22a8c4e108ee0eba2a4d4371dad14d6a3f82328a630a141538f0688131bac37684088a3f0464a3a451b8c36213227ec1191ba913de8ed8e7889cb11d49798f0d075d132e3ad864887af0adc1eb82f489870fe4279400d801a139202dc00d00b5112e006851a8887003486d4247801a091a220c00d174908ee006823a81fb003407e40d7801a035a21cc00d1e290436006810c886f00348c34431801a1522209c00d29190ff6006855087f700347f143f9801a1c821eac00d24e50f4e0069292876f003477e43af801a112a06ac00d01a90086006802087573f8427b87e0875305bc6fa424da0da09321a0c34110e10de66648fa486e74bac893436b8946141a1a5c26728c10d264148882868b1bcca18434385324234002847915fa020c21a92f2868321942014337866e100a19ec3bf0f5a49da19dc76b26090cde8429184862b0aa412a828516650c4e2518b2a85ff05e433742ed8c320aa49dd907c858f0bfc3e3425f836e118c0b7918a849739346018d5a848b1b7c823424189aa3fb211ac19b17e6139c108c0b3004e46a40ad916703c603fc1bd80e483f7114c3ad90fa828b0034122824b00410506006905721221de2091cac30bce2b22090c68b205d03e64bb807c81bb05d40fd40d99512376a063cd0f010338cc08c8dda80c70cf4362401f855a45b200ec31d069e08ca00dd2091eb23e7a00ac71707520daa006c01502420034031891d1266006c3d189370da2265418c92d080370054090800d123a13f44994015a80a018c3bf87b50f56005400d8081068a007436e80c701b224fc1d7801f07a503662da83fd0baa16bc2ec401f90b23ed442e88d1002a0ebc04083450036018ca02877f0df61a6436187630cb2007a063c01d002a0374031401da80a018c3d5893f0102006c2da8015280a018c3d5877f075e031c00e80d90e3224cc48a91690bba0d0a063c015075e020400d85b5280a018c3da877f122a0d141fe88df0baa4cdc2ec4081a80a018c3da89368037501403187b5126e24cc00d8931010203e4379806307fa0fec06340f9802a501403187ab0efe0034261801d0756036449f89150caa0ea42fd40dd872a0072040d40500c61eac00a86f30dba0ff41fd83010d761c8c040870f0efe0fe406e88db1f6a24fc1db87630826244206ec0630de61b741fe83fb06021aec39f8015068a1dfc37d86c31e9a249200dd40500c61eac2ea801b1261036603183831231031e003874081030ebc1d489c2803b243416d8932802b2474006c063002a249436d8431001a0074040838f121a33f43ad8274803f0fec4d7401d80c600541fd89250db6147c255401b87fa0fe400d85ca802b048c03183fd003e00341fd8015003a031c09081410de21c7406c892b126605143d086bb0da224da06cc93300c6050406c89071ec2249c07c83bf018e49dc296871d0de2048c12783fd07f6051435d86d90da22ab406e8936828b018c00382d9071e24320a0c0c70242018c49f89330f1203c449b40c78246018c00f800d002a00743d687b90f6e24cc49f892b126e17a436180c70dd20de448c40c7818e0502091c06307fa007c0068015003a242409186d5075624fc498893322d205143bf87b90f6e24ac49b86c30bba1be446d88ab1f6a084449786d9124217f46678cd10e7a16a2108c3ab1262018c36a893f002a10e4330928f12220c5417683bb058e1d9c063809c828b018c0908789126e27f42ff89208247242422184390246006c1ea8670824726f4091835500c6110c1fe801508720fe43d6927707ee49144f382408247110c1fe843907f20bb4120410f8b42394a065c59d0b42397a063c52d0a62132c4934063818e048c0318431087208440659067021e031c11a84430882003400e839306f602040af8e530c9216347268dfd290e3532031c4390422032c2188483021e031c11a84430c9e018c3df8b3f0c62394a031c2110196501408780630f5e0512108c4310886031c1c3864f06e60074220838902be3db40878235042224ec1a489031c4635440b38e0284230fb4108410f80c624240638063098624cc16c83871219031e19b893b018e1dfc08786c700c6130c12f85d5088200744848933126e245418982d911ba243443d833f017e3db41f6838d06ea240c0af8919101613d421b4337821e018c0a2c909028a24ea12fc25f021e018c221844108620ff400683fb087200741fc8341098624ec063834b0a6a178437985cf0b960cbc19291010ed61da404f8f6d0f661aec80483370b62149c36f8c7b067603b44054535868214d403184c30b630e3419b453588620034040806306821dfc261810f08860ff421c83f9280a1ecc9869331127624cc49b8915127e) (ReplayFast.packedGroup 6 0x26ce3b389b291870624293432b8656271237dc1e11c3916ce0c5903083cb0fa40f289210df61d342d946fb8df60fa40f2857525191d2646187488df70fd43b585750df527be01d935d08ee07647a0902d18120b024f6c2c31db527a69668d5293cf136c67d49e589da0eba4f1d4cf075d278612b82851711277612e8b3093b710442a949d9854e0aa46d649d78ed6235c339844513ab104486f49d397aa3a324e4c9c91bb92746165825504de29724e6c5c108e2433497784c48d8b062427386c4887f0274002843e9393046471a49c785962cd2473ce79225237721b6c36d05fd0e8614d83a10ea2239c0da49c3805200824e0c18f025e0c3495883ff01d126fe58a90ba8a174c1c28549bda3da23ea108c02703024e3c03f8433042126ee08c8a1893730ad494549b7a95e01624dac34b066926ce2568b9c936344e474249a1834a2152332c6191341000e92b80028adf0a3433240a7865e029a1d0d10b0ade1d441d041cd89ea2ecc0e649af9f92106a10cc5750431269e87489ac93430abc83e499d8fc64942475c4f519ea05dc67845ad84420082073c0e724de479c47542b188e6011c94188f10562073c2d649958232373a4c8c2591d09263e0d18edc91a316dc547436d86da40020f6c0a909aa05a4468909d21a207b47b5498d827a29124c5d2b92411262641891db1ac5261e9039382930b1fdca3840338066408a4c1c5a11ced00ce3f480330fc126060bb91ac92f705dc39a909f1fce1f9c215943c92f347843ae4977975635824bad41d237d08660e1821892e7128c4a6496fa77a37624b5c4d5099e381a4b3c2831fa9258626784612785257e0d18fca92b30a4400f43bf8d0a32f202fc3bf00bd254e3fb92fc8c6318c46fe49519c3a340c08c8dca80673f644518ecd0065023e07b808e929b16848d592088037183c00d491d82e6247248dd13d05a645b23dec94d27e10efe3e283bf0f79125e24a849702bd22a623189008c571f843f394411e3e18ac48d44178342105a264d1bd09911efe79f87be90bb2f7c45480ec900b0ebc3ddd4cf08351b4e14986d28ccb20c4001885d253516ee21a87ba877316849e24033852a1a0430782ad08ca3b0479a8f031d463cc405b939d0cca08dc2dd8033077220124a6c7f70b55252e34386dd87a20aa414386dd2015200e23291c886d705a41b58803236925069fe8f81264d24fe03e8937962a1f823bacb1524211c9e9c887750e4e0eba498c45300f201dc14181630c96324c7c4490b8536051a474c28b2205199e34384610ec20aa433342ed899e1a1c23082ec914b133c2308b24906f1c345ea46678c32199c8ed472fa0f6453237ac90b00f1199e41b866682fb4c6c45292c882bb05f40ae42d194a20b4495e893685a32a841688a848d7f0ab4542467b8f3a24c215ec479057a1afa269c43b12e50d4e269872e81f71a1407d41af88ea19ea00ec3530039051e0a381ae848b1bd41224845864a24fa367c6cf10891bb62d288e88d371bb434d46c18dda3baa2b6c6c10ad906be0ce81ae87b31bac1ec493f865e2ad249dc46521a519ae21e866a926f0b4c53f49338c3a01bc22b80c092630b6c72b47998f3224c43ce87a3159d24c6551879515491e9e3cd87a6925f413ca2994b10f4a2b42167cb431a8605ac6df42cda5ce0b3c52e82cd15090b665648acd0f022b2a167c2d9059e2932496cb0b163e0b7458c45e98bd224b43d1879115a124b6564878d15991e665658ac90f322a823d3c7a10f4e2e6a495cb8d12562f143d18b9092571e743cd8795171d249e5308d2314bd249679d841a87970f2c0a041ad972606b45e28787171d1dce37a8be28bd32a845518789154d048e3b981230bd2179456249218ed615d43e143a38f721ecc98692fa869b0e8c1d0834d13d51fb615387ec845b0a14116491d8b3a23423f6c02d08c64bc43f68090923305cc468491584b23942488c25514ad243e016825e921b44e4016913b01120234726490984aa241e148802d1f15240e0b784d51fe1240601680dc91fb0a4477848fb985e0272363d0c50d8d23ce0ba90429037207440d880f1d9a3ab22c5c4532091006600c858a91cf38e47a187be91c70e3451a48df8ace069495948d1a13a225c1b548cf89464bfa412c2570522209245cc177115522de14591631ce922be14d83e305e50f7e15b876d07be4c22455c561116d22362c6828322c121ee11587630ef24c3211dc23b04d9093622984e7087104ce269935480db05ac794400b84d2002c036907128f204ac0998ecb0566093242fc4530eb60a7c93c485d814a493a403c29f21dd03de0d880f68a43114c3248c150a411cbe2b3872f0a1112ee487880711563dbc44e84ba90b7163488944e5837e0bfa028c25526be240402887f08183176427240518182014242cc3d10ace07f2416c28b15f520ae26785630a7920a6115934b09e61a8c2d747c780e602cc01047bb963619d23dbc45129951eb614c8ebe8ee7297452c85e314bd1da625192b922311d9e6ad84a31a511d963b585710ab11d8e1948f7b13951cfe0b78cfa8e7b086c10f875505e51cae14189a28e4305142e9471d96e23d0213bc45304ed12a625491b28cf71dc433d4719a5b621c22f0c6210bc11c5e0a2904a8a37134c28d46e98dd23692387cd11013236b237dd28724791be662c8f1a8de3)) (q (ReplayFast.packedGroup 6 0x2916147915e8c0f108c97243d7884609a430383d7233928fe790939e93ff4cac013806f1706119c20f804113fd281e27a81751a4d281621192749407108c9fb49e588d22792500c67d158d27e61618a1093eb0a1c47749d1987e2d820fac17119f100fe01f81f4809b01cc02687c6931316846f5495b9eea038249dcc1b226908a691587ef247500f6522803c81a705cc307867f0e6a47cc44c88951f9a1ffca1286370452034a01ec4230079234e0c982992385230e0c98b22916b013c4e8408f88c6023a42ac04f12a10dae26a836a84ff3d1413f44d3888a134a07dc45d01f5211622794c2907711ac5e047c3863a21123a9c44f24f11cf62279082817713bc05d4439889e10e221bc44f086d1bb637691968dc3128c4ad40fd87f21d72026c0fd009908ce232860f04650b8e23282e28dab0abc9e046999eea465a33cc57d282a4d646dc4261819a0982330c7c3221a1f122f5c7ef10e22ea2119d3a5241100fe2268025253a09a42118beb007e08cc03540f783463ffc07b427f91a6251407441f584d2108c2268beb00d6121c119857916e906462bc827f1b71000e0578049021a07d40c89237000642ac91b80030c3214c42f58d0703623f7c233841d1a16343c2b59274800706242328d03005a0abc001419183ea06445f982830cc24a9433c88391342383a33cc9a119f519865f98283180626846fe4191833e48dc0c88cf32156372a0c8c6790cc233ec05bc1a5032202da33ccd031bfa02a40b287fd18c2126c3738e4e8cc3046433041f5821a079c32a8b8308464cac9b4803d215e058c4bf81dd0cf20ab40fa46799eae372c7278e490dc237f2001c5eb0122068c00187ee8bd7062442a85eb05060d8c8908009249919860168255228517ae2328619055e528c04941f5858628fa086d23703ea36a40868d9919c61a1418a410d9b52008c037865526da04341418d991b4614de2ce85b704ae1a142f58537116907d691b834d03ea34348558e5083eb27840fa84651a060964951924b1c9e06942b5900f1bf907d632d81f52156343a32dd1391a0514de4118ef0869b067c99540498092356a171c2af1e023b0a079c5770ea5012605780f31a4201244c4417d93c2335a024cd2105c6079c66a802d0a6e119c32d8d5f083a42bc93a93f71aba157c6b28619055e267c0d8817d12761fbc69c8283106201241a6465b9e12335229bccd51822354c29b8d5d133e06c43f887dd1f2634a442a85398506051a29bc56b16da1f647c98c2b1a510d36623875b03160a041b1834c85c734841718cd51ac235744cf932f0fdd0b8e171852f083a42ba297ccd5060b44e46af42e39ac2354c5b693d081e702bc0798d2105c6108c23290af1a9a0c14233937b27ee16d44fc8d6f0d0e3bba182cd4d055a19546a9883b1dad0b8e6af89e11a9907d612b82ad0d0a0a4c17140f39a421134182802503ea108c5f58269253a01ac01f813101e507d632a89f5004a31dc9bd8041083e4e2c94f90af03ea3aaa086c46718ee4dec20f937d215e0432182c44d015e079c32a830508462fac134806b16ea08ce119835f01e50c16057844d1abe0c145f58d52860b0abc30c8465006e16dc2998d6104a235740d8893b25fa0a0c3fa83051146305c6b240af815e14bc71645358b223ba2297c699015e14bc6d28bbb058a398c73986610c1e168478c886b10c63f34766886f27562c5c98f852b1c1214e40bd92fd23860a0c8c4452f815e356a10dc423285102be34c80af0435006e340801a858b119c20e92d28437086c6c68655058a38741568678858b108c67f90ab1c39086e91b8d46807b300c0118269253a01ac01f803d0a69064664087ee815f1a6450080af272648dc0c88d991fbe36aa0c8c21b2156065498b82830322343a10dc195202248dc98b828325ae002436a85791a02086c92683831185086e0c88e5b1c0606dc49d419188ca183c78c93af10c61cb48828848815f348434c80af14023354501819120221b542bc82cb000e508c24d8d5d1aa6086c6158d608437405421d94350e5a00b423285790caa100443588631f9a3b3443793ab0a564a5c29c821b0a5e14dc04a82c50cb62f0a10dc46507ea1cf410d828303464d5c32d8094815f28040578a068dab119c20e9026858b15e4a1a82c50daa086a501d0ab1a9902be32a8a010af20fa40cb8fef283602bc09c831b05920d2a500c42313fb15e424346998d3227f471649ff80ce4df406a49fd8d32356c73a9393149927760c9932a8d331a6471889fd1a8e27fc6c68e1d13ba33fa4ffc2cb140927f67188d471eae3e344fe89e113fd27f67ab8f8d26da0a0c4fe8e251e0a3eac6ca49fd9eae3e3450046998d32280c4fe4a079a42262632a8cd51a9a42d441dc9890fdd1a6634c8d5f1a4215e42328a0708ce36e46b08597032e294234ccd21242e19544fa42e385c61a6441d4a518c1e3c9c43588631f9a2124a1984cd2871293673b8fab0506064c8e14a4588a22faa502d2371c39280e233901493ff280c50289fe940f15e44fd4a0588a64b3414e8425010a4d4c60e8486940735346548d46940348dc4ffce1d13fb15e480f89fb884a121a4fcc285191127de1708e348e7b0fd491e941d0e7927d66a98d5f118e358a461c45509ce230a130c26105e907b625181ec93e70a345bc49f18e6a4de24e2d303027a) (q (ReplayFast.packedGroup 6 0x12142af8c71279e10ac0c390bd1bfa1a2c70641d1965e39346008e7480bb34a4005834d095a356c6a98d4d1ac21d9c02e80619802357a02ec42300ba351ca0a8d650d1a2ac202ec03723a23574211947b17963592005c34d03a22594165805d095a35846a38767001601846af8d650b2e1a245d88d2b173d07464b28d29069a356c6a98d610ece05cc0e89119225e21a46ae8f1f10ee47cc6b241d19ac20b2c02e8b7b04d2504c2118433086a01ac5c286150222157c22f8d5b0ece304425681e721fe24ec6ae8d390b6241bc6b281d10a9611eca3f941101a10d3620c834d0b662cbc80f8e311c664a4470e45b39ac235342268b7b0b910d361a68d611aa635342d984a70b934a446af45b3806e11ac6ae918f054e0a2494887f51abe3f6450184bf1ac91066226846b20ce50bc5bd9011090a25946a38d2908d6354c6b08d5f1aba165c0d8840310c63b34764886f25fa25c429582a31a7216d433989291ef216ca1dcc4a323a10a661dc8d0f05320ee420c8cf31692342220cc3b91a1e0a641dc85a11e16340c20c88251a190ee614c8f0b07724a242bd8e53104a3a121dcc2991e164a242e492170d2a372c1dc8dd88d2b168414b91751cea39341dcc68b0771172694485a105323c2c2e48dcb104a37622e4d2890b420a6478586950b9247d49488e748daf11345264695889a2faa14cc6d71a1e1b5c679887b0dae1a5468484ad0b42128c14c894d1a050a661628299027a27ca34ac5a1246e340c34a8419883210748578aac8d2b1a54686487b99aa1b5e36b86db87be3e3236bd289083e3b4c22689c48d2b095c49946758d1a25ea2e4cdcb1ca238740de81710b2e534a2e3c4491796342c68985710c5a30046864455912e47ca1fac91721750cf6227861d07ea306432482eb067a4e1a1faced508aa10942be85c704562f3a159c6db23fd049e2278ed308aa1094093821507ea113c7698455084a15f42e3822b1245049e16580070c3a11ac9798127025e0acc33a82f50b924b0a2e3c2cb000e15e430e846b25e64e1c8808671056e40042e38fa70d2a03a222ac57d194a11522c4c46b089e18742fa85f91076272c36b864888ab11ac30e887b07eb0a6c60c427988d6187433889cb04f10f7e011932b13aa083c93f43d580de11541ea433b8e6a4cfa130c45f1092183449a41e58d4650ea095c615051e3f8202bc59904b20a3402b40cda04a10d42b9848706760792030c2cb000e15f4470941507ea0f7c066941d04c2428409580610596001c235857d11c20fd485883df1f8a10d406682610cea162422149858afa149421a945e924326145c345238af211348f085228bd710d422f85ea86770fd419d85f5124117ae2f5915308192ab64e686018d46433a20cc41d083217048bc8eed0c012a8e22683d4952f0e9443b4503883a0dfca2f9415086a140a005c423001524ce1498a951da2430a3dcc72d0ed70a6c3a9452988d61dac2b885288b4f11ac2e0841d082a19c497791148207009420f8c7713aa040c58945a588a201bc235861d075e0b2c8b78db9053a15340038c190ea6169c2d285fd0be224cc17b87b909a51eae69e8df48a9b1144037846b0c3a0ebc8b78db9053a475c2128c190ea6001436c841b0ce2272c3d5854c951f114420f8ed28b7711ac2e0895728be012c2dd46378e6a1a2431b4985886a2612523c68f148d290e201828314852a2603984e7075d2a1651e87e093b7276c3384a7f88d6113c30e85430a960ebc7cd938690bb113c30e8c19073219223b1c46b0c3a21ea2d7c44f0c3a31dc9bd82170b8e15fc3a88fe50c920e4c7d3928518be16ba3a5c025089e187463b937b042e21742e3857f061e1d44a2d4743889e52f2258c46b0c3a491c8338be5096249643a1851d08961d8c7c7874b18311246227874f0aee149c24892428db31b642c285ae94af1874227846b00de0ebc995851324b1294e22788d88987130c1d74763a61a1d8c93b474b979e0bac9c34525883a140a258c46b089e187443d86488923149c292874b092212c2139c61d089e1d6c324928918ee107c9bd8419042e500c2e385af0d4649f42628273270d07ee2738073075e12a40fd4a438b1a306251ec4631d9a21e4049853d05461d7c9c34a198c3a11ac979844f03b60a6c07084d30ea61b6490649d5883e4382079c44d01e526162b88985090d112615381b108c6024c13ecf850fdd021e0cc802708a2021c99580b31a623d7c1db836306f6068c31180e523ce0884224802b054e487c13e437f88d60dfa4c2c46b0ed615c446c8671086627521bfc41d0b82517c8668985090d078e23584e7263a078c1bf8a188cbb291c51e82dd1485071e7ca81c702c116c623a876b220216c2303d4c1086a15c43b588d7280e19722d8c4750ae21dac46b8af70cba0f1c8fe9062894f11342b5860686ff15ac5a5436f8ad616c20f1c44d08d601cc27381851ffe3acc8b381e306de313c19984a701d20dfc87d498da606263250cc56b089a11ac0398a528a8b16644d5426588d6107c63b8f9917d64e2c24384c10a8a10d413282b30ced261621a943e917f22fc78f8e1490ef11ac3b5857111b22cec2438433086a440486f841f0ce2042c5d645298a52519c2228877130a1562317c62f1431294e2ec852294a311345bd803e8a47139c03984a70a452936234856b256d) (ReplayFast.packedGroup 6 0xfd66ad8d53083e0fd223acbe513d10eee1dc800b089e11ac30e8a89077611d467f8d0b1d6e33ea23ac00b08aa2f9471244558112002c227846b0c3a2a240ee84b104e610ae7328eb71c090eee005861d0776201c66a43bb8112002c227846b0c3a2a240ee8a571a8e354c25882728773002c1dd83b9085644a4716442b806e353c8948e72877300dc2158cff1a160ee4684442b88d610ac6a392cd248e38749de8e30885700dca2784159aba1d9c8e88d5a877700dc22f844f08d618740448a8912fe0eec0b5918a87770224227846b0c3a2a244bf8f1b0fde203c1dd806f14ae0ebc67f8cfb099a11ea1ddcd5d1a8e25c469c42399d9a157c227846b0c3a06c49118a3d054613349c383af00e63e1c7db405d8946218c448909d10b61432025c13d0b422962005c04b1bb608e402e804b001600b404483bb0ae63a1420a8d61225238a473b8e5309c2113412e940916ed105602e8bbb0777012c005802d0f92012c0058d611c66477c73b92370bcd08e60258ddb00ba012c11c8573177635848948e77089a04943168e688473012c005802d04721f246b0423980ba012c0058e3329520b142b58e6923ba39da02ec04b1bb60174025800b04720eec6b08e7f01123b1c7428e0f225238a473b8e53089a15e492e849b26c10eee11c8e7f08c63a144698e5304ba4bc492587db034606dc4328e0f22321b1473b405d8096376c025800b0776017420a8f0b1ca610ac8948e76885711ac813841d1dea39a220ac02d1c66353c73f43bb88d6114411c942f28be39fc73b8e69099e16c211cce330a3e39fa02ecd610097012c02e823920ea34a21b5d1391bb108e6a5490110ae237546ef8615051a1cd49d741c788aa1002025d0750096017400581c706d613d425184ad0472301c2cb8bbb1a9a03346b28689027a2ec21b5cbbb057f50bc6ad42399776357a0e3c04b0016013c09a81c709ea128c256869501be38c20e3c04b00ba002c0e38f2710da1f7c7c990111c59071e6af8e75022b15aca54404ba0ea017423a800b00962eec2b9942f1ab617ac1bf8d52809710ac2ea805d08ea14b400580890472114415f84a3022a06ac2e08957083a18b495a84150022012ca60855f0a7e19c4339860d038e0eec337836b279638dc44c868d0e6a0a247ee466f9bea2f2c70943bb9c3a09863fe8dfc8357477c71241158caa06ac88c8c6518d2218c4368ecd04c21f7c26a8114857f002c02e842b047211440278089026a175433786bd0b82255c20e92b5009642bca6086731c9a38b473d82bf02321a341e883bb15e91af600588811c9119be296802d0caa117c0d580511c3908e62ea852d0caa351c1bf82388bd74464431886f263e12dc22f802d0c2a4b82215c05d08ea002c215866f204a2eec2b985031aa64464431886510de17aa337c66f2952157c9e791df0f5519be25184f5009e12b43378d46894f13540b687351315045678d8ed723060454978442b80ba002c21584a71776356a253c42b0baa14b432a8d5b058a38b40d58e628857175429686550ad650bc22694a90c5a351c11ccd530357117c08c8f931f861f6c3ec81ab10ca3b34437840308023b5c98f840d0b2208e202ec42b1bae10ac02e800b094e1af4267846318c51af634a8de0894f10ac2e1842b00ba002c6ea84a7005a43d46e544a7894e234c69444a7894e0b146e18dcf036216847d644a7899e118c6929427133d10ae2159129094d19d614a8674894f129c02e8e728d2b3c9c2cb886b104e26aa215c4a708d601740058e7309461af434a84ad1c9e357480c842b15611a56005805d094e1a5473946bd9ce61a544698d5c8d2b128c02784ad1c5e19be09a80de8c6724d435e44a7a0ea129a315ce1d180e38c2253c00b00ba129a2e4d0f51a9916ce2d38e250b6309842fd44a78b62133c23184a68b6300b42d890f51c9916c62d888d31ab516c628f8e2c8adf133c253c66f2231017683a800b11020172215c68d1d050dce226945f1aa50c5e2cf935483ff04640d8899f233207fa14cc45f01524c6c0db83730fde0c5c7e1405d801610ac02e8e4f08d6405414c405d80ba48dc6ae442b9b9648dc69442998a3e387202ec51f246e50bc6a3400b8016343c83a800b0532341c253842b00ba002c2b78d031a1216c45dd8cfe8b632f2c2948d128adf4044253c00b0532341c253800b19e5129e01b842b08a2002c2538d091a16128c8e88cff11c20cec68944a7806e10ac0058d0b094e50bc67f44a7a31e1fbc407897119f606242b7447b815205940d286f88857002c66a405d88d6002c66a8451090a157c91b805d0ae64b746798d0919fe27c4689405d99e648dc4a488d319fd002e005805d0b85106623181b10ac6133c64c922280bb002c14c8f0b00ba106478581d11e1610ac092847b20460a543f288671e4e1beca508a971cea3a24251867488f744a4726442b9e1611ec77a8e4d037a393c0bb842a88f73bd4a178e1c885747d494c84cf0c55017614c800b1e16017420cce6903c2392202ec00b1e1601740e8cef51ca501760b8918100ba074477a8e5083a305c425381d1094649221a6cef51cad074677a8e4c80bb00dc6a78ef51c9d002e14c800b00ba07446ed8b2f1b9630046ec41d18532002c1a681d11cee394c3198e6883a30a6402e800b069a4db4141932b165e11ac0e8816308a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac0af821307763992109c17508be084c266828f240e1bc2109c03708be423c0d1918a82bf39cc5228e62809b01340af848b0016300c22a404d809a057c13e8d471aa6358469c845f089e294c0d28f1d1aca1fbc3f9881f0426356c26a81690ace2164449829b1a99084e3a1800a809b057c13e800b011210dc0268d6082bf002c1098c0302be389476c8e1c82bf0224005827d042601347ab815f00163d5c76c8e6317964b74736415f8016300c724824b1bfa117c01b82c6809b1144013806f030202cc27689e5265601fc0af862306f603948f382210099084e6a3827d062e35341098d5b1aa62f2c2948d6484270c5c6a68d531a8e09f4005808903c634e478e87f505120a9c7ec84bf1aca084c11843179aa600dc22f8d4704fa40446ad8317058e34e218bc27d09da40446ad8d5308be302c314800b0caa423c0d18f1b0fde2194900851b09a20f5c66a83b91f5a0c5c92543d7981a0f5c58e427d889209f41ec848b80164a940cc932b1226343a1ecc3d904fa11240058455a54a394a224c27d07b211ac6ae8d471aa635346b084630362187478d87f3114211246ad84cf0ac614f43af80ee8893113c2358c11001630340fd8d3903623c6c3f78865104618740ce875b028e1924141858d12d2335486a8025234909f61ec827d1cca38942248e4884fb0f6413e845500163b6401b845f1c3a393c125918f0c2a1fdc85244559eae002a13ecd5d1aa600dc6a383d91a9a09f48c743d988d6002c6018d5d1a8e354c1ec8d610c3a00dc0d88463231e03bc3f9875f11424f744158d5a87b3002c6018d471aba06c46a983d91e3510260058c030c520b2c0038d471aba0f644cf8cd507ae06c404481e303ba26321ecc00b1806118c3f783d92736356a1ecc7ef0016300c231808903c64edc69c42c78c2a08a2155c997006e117c14a902325ea3c4c8b687e10d9a1644155886f058e102498f852b0916223c1ec88ad1fc2212438a887c88331d8c20c872b18311066227861d0ec63064324885d15d51056235861d09610eee1dd921087ab097448343bb90f23b3484c860d08310ee622f803722f50ea60ba83a886d73c1c98041ab86f2306202ec5bd187d002e00583bb186a01741b581ab00160eec21b8dbb0c3a370c3998a53034a4c9c2c58ddf023e1f9c6ea8567084e207c99c88590e5a1dac6e5436b8356002c1dd843700ba36ec027861d08d6113c694806f07aa2eec2ec83af09d237546e184cd08aa372c1dc8dcf0b4e0daa1dcc169034a117c294881b10b2377a130c7e110c608e652180788357002c1dd805d005a06ac61a861d0b1644a484a8e2c8357002c1dd8c35001601741dd8437005a013c227846b0c3a105411c806f0bb20ebc2748455099a09841dc81ab0b4e13bc66490f31c6113be8e591e51c1106ae0d58e62877311ac1dc85b11ea5098670e81bd04c1115630e846b25e60b2c003854d053a1a6220ac4370c3a0f5469c91cb1a8d0eee02e802d0016113c235861d077610546eb84551baa097c6dd8073075e13bc278850d1b9614fc6e785a71bb209743f6453f9872187423592f312862ee412e82830d323762286cc39143111561dd800b0c3a11ac227805d082a375c22a942f1b85115623189011d6e37545448dba882b0eec02e804f0016113c235861d1bae34a4231806f27260ebc6e184cd133e06c43f887f310e6228420a8dd50ac614f43af86710b6a10346e785a71bb215349768dca882b217c00543bb80ba0eec20a91291219105602e83bb005a002c227846b0c3a2a240b580770fc23b34764942f011225fc0478faf1c150eee005846b07764054256939308d635746ad8767099e16c46a9844f08d618746dc88e10a06157c5588d6528964d143ca8ab287770174016800b089e11ac30e83bb082a01bc1d784cd08aa14346648e2d1c3a4d842d98e308a1b147c8f28e7288ab013c2d24415882a351a1ddc0890016113c235861d151225fc0ee804f026a201c5058d46877311ac30e863280bb002c22783bb204a017400583bb086e0ee46dd8cf31b8646345f28dce87770174005844f08d618741dd845519e62fac5bd88e11b9e1d8c60c8283177112c65dc89350506218c8a58c1888ab002c9c98d288777017400583bb08aa370c6eb8dd50ac606c42678a8524a111561dd805d0016113c235861d151212c46e18dbb231a1152258ccf719e23adc67743bb80ba0ee6005846b19e634a4966924712de372a1bcc6d90ea50176005844f00ba409402e8379285e2aac005844f08d618745f58b7b11c21d8c60c828318662ee4731437980ba002c23590152726113c30e8cd51aba1d9c6ad8beb16f623846b2933f0ec6444a02ec00b0c3a017421b83b902d6162c1dd837887eb157c9e743bb886e3f5c3f087e50fce3b243ff8f1f077634243708cfa87770eec8948be51cc50eee7eb87e108d6187449a43b98016017421b90110472513c67f8d0919f6069462d4239886e356c5298d391aca237c6a3405d8016113c23583b9077601741fa8239199238bc7168e25099e534410b423988d60fd403a844f0c3a3f5c0b887e10fce3c7c11c8e731cca128c8fa82170b1a157c36f423990f23b34227846b0c3a08e420c82171cc50176227861d19fe342c68481b10ac605cc2678a3d00b90fd623a84b11aba0fd46a344b1a48e1b6c73393bd1c91) (ReplayFast.packedGroup 6 0x184020808702f2023c0738ca522ca340a081c00b009a11c40308041010e05e404780e7194a39444848d0c811f023c6dc40e7801601840c6804d0082021c6af8ca522723352047c33d024d021e4c28bc880ff0134238901500c10106026804100160184652818d0112358468785031d0a38a41ea8e5280c3013403f808f01ce0184081861d089e10dc529894f010e512c08f8cff03c638c208fc61d089e512c21b894f023e496453f917f0b1a21745118a37146a178c706411f929e047c0e8818103c745fc4be858d049e217447b418199f6060468941d19c1a3a240c0c4d50ace1ee499c411f9a1244e473a4087889e1704043410380fe0184073808f008201347198e7724a21f943ee837f020501860308be50099018603f80411c66039c73b92510fd2209c005804d011e329c0308e53251223f474240e7811e01fc020804d089a15ac270862d01ce50243ed9259020702246878e851c524bc412e8e5281cf1b5c026408f80fe010402680e7011e040c30e811f19fe38bc716802d04be37d4039873d0b4e44e4718411f808201fc073808f02060134044818103a225fc4a7811f00ee118c3f08ecd26020a8c7f981e283a3013430e80730e7a169c0e881e3a27239f20e8c99f1d9a09820c0c04d08e2342c1dd8d08820738cc6878e7f115239da047c07f01ce0104026800b011211340f181dd12fe040c30e8181011e0b1c3f08ecd03a23b5492c8a23120a144c210408f99fe38bc016808e83a3382c4cf8cfa83031074a018524820738cc73f8eb71c1d039e026804100fe2f94026841f08e238cc73f83c31da6113473b407f8082002c03f810303020744952804100fe039c4d88d0e83a30b2c6b08d471abe10dc52992591a72359453f81a5148d0606020807f01ce002c0e88c0303010746020807f0a5e039e073804c820701fc020800b0206074410892a51c66343c73f92ed1d0908466a38cd51aba4bb46af41d1809a002c5478d6103a216bc3a541d185960134044827282070104005810308aa3532081c04d0082039c03f800b1806351c66a8d5d1abe096495140e7951e2f946b0407f808201341bf807e810f4ad441d407f809a107486684b712ae003c00292890016273424784951e961cf46b08e331a1e39fc0cd853b1ced010683a804080c300941324041809a002c0208061031a329466a8c070a06357a030c04100c2021c03f40cd84aa095c686408788a20b2c0058087019a3d5c073810302bf18ac67f410385120a9c30a81a506d601342e38d0881cf33ec6038e0c819b022402682cb0b75021e00580890422021c005407f80c2010402684071a8e33546038d5f06e610741bf8d5b219a1ab46ae4061809a2a3c020804d25120182020c04d001601040c68d4d057e140c6af8f270b2e21ac4318fcd0c2a426431b8d5d019a3592020c0070082040c6a68e1d00fe039c7268dfd1a0600b4228804d0c62393c0af81818cb639420afc1a50b82107495a94c10ce6395c1518e15239e4c02073cd03005a001c005836f0c62393a03fc0070082040c6a6800b004e02240f181811c9a01fc14181810166009c6818c831c3a001c30a80ef1c9e13b492991a901ce0d8c24d921d2411040e026800b1806351c66a802d0c2a040c69c81a5243635748088d5b06fe357c793859710d6218c7e68ecd0c6e4c046b282a30ae2275c30341038016300c04481e31ab6351c66a804d0c2a03bc6ae837f060901060268041151e3532020c04d08e201043b9841f0016009413281031da60adc2438409086a19dc3b6857e81df118ca4090a4809b03bc0af804d03a208c41098e691c0a341c0168c35285e399412f8e6284630744077804d001604b41098e69089e23845bd90250831084e0e880ef1dea10540778f0b1ca5074683a80ef801601340c681d11ac218746a9803708be057c69c846b057e30d46dc84d51aba03bc2af81b7224e1d7c81d41d1801601340c6815f1a7207446ad84d51aa6117c63141d1809a002c0c684f5057d057e005804d042607440af8e49123e3994231914d054e0a1c3f088ef1d9a341c4af809282bf074477a821303a2057c20a8e5284273c2c0e8c00b009a06340af8d610c3a11ac6a980ef0c3a11ac039844f075e13c448f8db911c2248c7bc82fe82bf41d4005804d031a354c01b891f1aba1724026800b123e06346ae8c11181a057c6ad84cf1aa6117c1f492070b42152441083ad1529057e2358522809b002c026815f03a2084c1188e691c4a381452981a502ce4c9c73687e7103e1d0c73184d50ace216499c87b91c9108c611884151c6508c68c684151c1d084e0e8804d0426389470293270fd220d4044828f218638a47244213846246347858ef51bf907460af804d086e084c7348f0b03a1084e02682310112002c0f1815f009a084c73181751dbe34c2109c04d02be002c276908f034609f20afc04d02be084c71984151c49023e04787ef0fc621943ad89308427057c0268089042625fc2158f1b0fde1f8c18b894f00ed0c5e044897f1e361fbc3f1800b058f4c9c03c8e0f18aa14e2109c15f009a11ac005808903c6084c20a803708be39fc06e8e7682bf01340af82c71c5e389401b8f0b1c3a4534767808e858f02240af897f009a10ac13ecf1b21361fba0afc04d02be08c678586fa842739941dd8e6282bf002c04481e3009a)) (q (ReplayFast.packedGroup 6 0x1194307815f1b863e3467f862b21961eaa0afc133001617540488c0313fe057a099c1330122065c00593931c69065e099800b1d1504ce0488133006e078c719818d032e376a0f1c1c1006e02440cb8dc31e0a08a2099c1330caa02440f190ab0382389467f827d93fe1b6a0f1c09103c608a60c68c031c39078e04884510382370c70e8e2508ce12142af93cf0f5507069c98090826702447348e3307be343c85588d31ca502460e080170122002c6b18d6108ca183c15784b9051a04ca0f0c4d523a638520e0c0170122002c6b181251ac106de251801a81df1d8401940959bf2354a048c00b002e022404880ef1aba0254161801708d202446a6844f036e1a1c8068d64836f005c04886bf1a9903be04a84650122005c26793c31a9902963438b98812b005c6b140918122005c049c00b1ac5024600b861901223574267809319aa02546af80ef1a8e19e46b286830381025600b80911aba133c0f08c11181a18641578465089e2c54852884d10c61fdc438809528be06dc6a98d3908064c7c200858d096e126c05d80e08127005c0488d5d099e11d405285951a8e06c404940a5802e11d40488d5d099e18646af8465240a4e22048c1e1002e11a40488cd508ea491c8728d5e8123005c61a8d470a5a07846058619055e119404887ef0fe21fcc3fb88310fba21cc40f827d1abe078c11488831aa634e42668bc90abe1f2c14080a506c634c40b0898f1a5109f615781e108ca1a4404841e390ca100c206931f164e146c2008581022e1b020f0c017005a00dc23a8cd48383119430c93bb0cc9000626a860f08ca08a42d58001102a4d32099c4f9216d0496904882f1d8502d61e08870807f05ec9628624802f0b840058016803f3e0442c4017802e113c0e04017802e39aca2f8e872272078a00bc01703c6022405a8e291ca9005e0f081e3231a007c01f812508be32b400b8e8b1cf23844227925102ea27943f5917f1f4a41a44be860d11061274250813283c7007c68841e1803e00fc2348e350ae636e40e0d0751d1502d615582951235007e785801e80ff15fc7168e3700fe38ba049c2af12a626b200fc00b003e0b8472a401fa91e007c05a844f00160a1c8a68ef5054e1fa43f08e6b106a3b346528c771c6a488c740827b098212f4214860d08de024c0d28e10803f002c00f8ddd291e372a05ac00b03c2523c05a40dd80163772061c4cf0fa100fe17081e300163a0401f8e11036e030a01fc1e3001600fc740801f1bba3ffc0d180c385161bd201fce8108c632bc658801f1bba00b40448e7901ba464c71a8e11016605e40e091e10efa00fc72a907507d23a2c1d0829b25823a3c819832b0bd23a9c7a8403f854e27d200fc03f0186002c00f8fd70fd220d48a88d1084e7175412c826f141900fe0058273089a2fac01f427385c239e401f801f24a21f9443384a324122f94745426580e62742130c5652955007e00f89f680c305dc891403f803e018401f825f801638d201fcec5003e018467f825f0016018400f80bf1c4a38d44ac8e1d118e38c401f8269084638b466484ad0c1629548fa8311044e2a2a12fc061003e163412f80371dea38740058e3523ea38b45288e310682137a12fc061003e389206ece7901ba3a0211cc43719f502d6a568e5280c302d47858e491e1602d47eb87e11d9a007c03080371a9e08e48f78e5c84730494170801f00c202fc47340b5854e02d210ac6110c26499a05acfd70fc23b3476b801f00c2523c7354033a7522b341e68f910ca61e6200fc033003e0224714800b016a078672a81e11d1502d623280b5055a022471490751ca500ce00f802d009e02fc04480330016239c10a913b1ca908565b5819084231f7478b40b59fa24c2c3f787e310ca02d403b40339d8a007e00f90751a1e007c0198c351a16022404685d50cf2064468988b91a11074643188910a1610120cbc71909bd00ce019801f1a0500cea4781d0803f0744108821500660e940cb842304623a3434382ad08ca02fc148914d1e72007c3f087e5049e39a476687ff00d6485c04881111cee03644c042318b423b0210ac033074a065c7298e570c1e19fc729828f021e42e431c8fcf1c9a22f40b5844d0af249744338f468067065c01988bb1ca6165c2998e49242e35ac72640339d0a39446508c9d0065065e0cb948f26e639320cbd2170af2504c2bc844f001602fc3ad8cd3032e4fe49ef84910a4e05ac4a2843b088e1c9c588834d1cd9084610881d0842705dc4b38816842352e4873937510d5074600581d11caa0844005907519523a2a108c00b20ea3a2c1088e79186a15f474088b91d1d08460058211186639e2108c283001639e461a8d3502ee3a0439684cf0ed1078e0058d1083a3002c8948d11001639e490b8ef51cd506b614b8488813706fc04d817907d20db410a418188ba2c92093c6810629047e1c0822f0341040e23b94c881cf11cc0239335250623c49a5854f257d023e1e88738810f2454681407f8ac206b2026ca3507322b2a020c1872655002e030800b186a0102005c04d00160184652804100fe021c0738103011e047c0c082611d9a049c727931b1bf906066858cfb2326342208fcd0d1cfa38344878e74811f002c02680610082021c238818f011d040e0819139023d049e12e92f10fb61f8c4328238823f040c005804d08e2) (q (ReplayFast.packedGroup 6 0x36aa092c74f0249057e0008dae82af000434385771b5d037600580dd01ed049621e843b0fa60a0c29040f78002366206ec44d1dfd002e0058e4d019f000437440938002002c3748d04809311b40238d2d11e21f0c20e9325021613145ed8ea70d461c0ca064041850e14da005cfdf1a12002c024804113c23a42020c093008229dc1658655007611b4696844f210e01c402080cf075e03741158647198e2b2c2a192650efa20a45588acd027e4a9c0ab86c90afe2a643bf8b3c81bb195416580cf10ae113c52e864915860e541138a92819f4dbc01d846d1a5a0b0412482a310ae18343218ac714ba2b0ca2785db2832359a049c00113c236c2044c2a914c90126684804100920b2c32a89ec8093342498a8423197e330441f80230e5e35a2020c03d1cee1a1498a8e74807b00046d2403788da4142016c41d27b1005e381860a80173424005828705064db45d7400b85061b0c4e34003806e0eba000c001002e012400180dd0016092c7268dd51a7a259470491cb1a11002e00080030126002c73c802d10723422016c001000603740058e7900924db4020828313423822001c001002e02240018049005a002c08a8e80805b118c01e8125005a033c024818d02be03dc81487f10fba06e20afc125019e024c0058001107239e2067c049007a005c000824b0016300c0678e54824b00f40008017024a092c024819b18064cac6814125807a01240c68125026706649954125809200f42968093001600040448d091a2204cc11a89e70f7900f601e815f01e600f400080170112000c0af803d001638440928e6b032b119c833412589b600f40248125001611ec12f901f053234420afc15f007a0124049800b0002005c044819700063a3c12f8e55032a0f44346936d26560e345504197809248dc01e419582be04940058d111d1e097c0ff8e5482bf057c01e8049032a15e4231809315023c620afc03d0092407c0f381338016000400b8089015e344201ec0dd0092024c005800103ce04cc0af803d032e39e4684936d05063eaa01ec00b000200f46844197800239d20afc51f024904ce00580011cf2024c0008e4d107204cc04980011a0a057c9f841338092024c36d813302bf1fbc4188ec2826706c400093f12702392a092c0011baa002c0678ddc81270494049830300910496092809300920004a278d08824b002c09280dd0092000400b90ab1c9a092c6ea8d3d09dd04960008e7881bb000406e800b1cf103760448001002e02ba049c001002e022473b800b00063a2a024c001002e02240248092819f00040448017000502de08680ae816b03f41fc902081230464067403791ca01442a9400181221144a65800b000200dc05a8d111bba04640f3813509ea12b42518a16816b0004048932b016a061c0058e10816b024436d8001006e135406e847b001639aa000c091016e259405a80370002049427a8091016a00dc05b8c031bb603643fe8d0e824b13d404880b5006e079c05b8c03034a119432a845100de0224a279177053a049421e860d1b72157c099880324561fba099d2b319e504960ed864d0c9e0e4417982f712c608f41648271065a0c8c37685fd09d215fc24340b7806e02d423280910002049405b8e531a0600b486b92a51b9502de05a80b7006d0496048936d050600dc4d080b5816a04946fe809108a24e3c09280b5006e079c0af8d0312a204ca0afc0b5024a02449b686db050647347244133806e049432a81e70112013c09a82c3055e2842092c1250122300c966813309ea12b401b81e7026a36ec67d8119168e285a092c0b5012204940af8d3d1ca5057e04881330082340c01682e2826734f40484125816a02446fe8e0f180636ec5a39191046621ac2678fcd1c16262496e8e12816b022432a82cb058618641568465012213d485580b5024a27849e18531254a34342678d07095a33cc685841d094649545be86871a250496a278090816b114427a80b52656532c0c384ad168e2a0a05acfdf1a1d01462758725075d00de09280371c62024405a8e33001638d423281331c5e11a49238cff005a18640288df509aa4f0c42782290f9602a46e14051824a00dc7188091016a38cc0998e2f08d2002c71a924719fe00b423292a51b86014469e8e1c82670494048800b1c6a119426781331a7a4f0c70e4133899e049404880b51c6613d46fa829f254a370c664816d1f663b240e84125824a024405a8451038204cc707817b007e021473f8283099e119436a4133816a04940e08091031a13d406c8ddb095a1954044816d055e234c46141258016024405a93931d1502d601b800b016a04947438091001604cc4698e548267002c0998d1104aa0a9c0e441338122063406e800b08a20da41d284231c223a3c2408ba11d0104967ef80b50122063427a88d3037a049205ac09109ea097c05a82291c3a332411984d50f5502d612f84650122114427a921500361354664938f1be900de099815f08be00dc0cb80b504bd065e048803708be101c05a89dd0c5202440c680dd094613d425685970baa109409e8b9c816b02d426f415f8266002c048845102be06340cb8e6b1b9e183c33e859703c642e20cbc091031a0f7c0cb81b70122002c2288c071caa3eac0f1c283032602120dbc00b1a22340c0db8cf2832f234c048415f82661754048825f1c4a) (ReplayFast.packedGroup 6 0xc2473d43e982d6410a189cddf02be05fc78886fd095a39ec6b28df702ee0c4a1efc3df032635921efc16320850f5e03b905d20bd0f1622286fd037e004485f43b788da01c4222866b00a215721d5c04711e24c94696810b0a310e8e2579064843f1d44161407b87ca063c800807b0afa087a03dc3e508da063c800830d2842087c07481c11e9a3d04989807a87230a2430a88bf218d0e2611781d5255a0f140508bcd05810cbe19780430e390dce2db8a0083b307646474369889e13a49dc43638c0a0a0c03c93fb0fca1114621434d8ec219fc566434188da13b40ea876480bb10dc3ab805d04f100d63bb81d900690cf60b183a91ff623aa195c46d1fd10c5e23692d2862b4e7c790899a85c721143b18c1885874bec21c42ab88a20b0a154d075032d0a9e217843d054e11b415482ab03b6057a155c46d01120b1c23582af0e5e03da154c46d08d60aac17182c7032e0c5423680f708ce11b415482fe862b11ac23682ae85c711ac236819700360aba155c2af05560b0e71482c68557006c0cb42a9852a1a0430783ab20450a9e234856108da066214cc04f0269088e30e83a282a347b404b88fb0e3a0544121802083ff0f240a040098012115c3a28621053e193a093c4770bc10026181800881a7187421c809f09a6112c0ff40cf88da26f475c406fa4da1df401ac3c901410026044806f0c3e1874222843d08ae4e4c952934f2112061c00480051d72027401a88fb064e0ccc08591ed26a6333420d80cf271a256a067d44f084900d6037843d01124224002809d1d72187c30e8457006a13ec94a80c18836151c242403580de10f40449089000a02749a781871d7200d4004944f254a18742228457019e03041658db926a6001c2a384ad084a1264658895a819f022484480051d7201bc30f861d17a210f404e81a3269e061c01a8009289e4a949c9829f088a115c09382cb1b724d4c2a58547026a12b42128499019e37d4003895b1862316c63740cf8abe0b2c06782670bfa192c39680d3000e325c82640d38596034c00380e081a74de461e40cf8baa18a460282f707220e24325858d0bf2034c14c80ce81a70b2c15480d304460a9c1558b0915de2c1c38891d885571a5c32c88cd160a51b457642a781a60a9c16c42a98232500461e904c854f088c32c87891609088e574822315e10a661658007209a2fb40f68be884fb2da45b2878116cd049e0449089000a187421e80c18e3a0cc419280c101124224002809d00124a9414f8457006e192c2a3875727d249aa060c0890c3a10f484480050e3a0c7404e92a527260a7c32089eb25ba273c1ce406f88ae01bc06084e9024d07fe97486488337011c4d7417b8e3a010c0ef948a824f02249c9829f08ae00dc32787510afd030622b806f011211b41d7808908da4d3c8448187000a13cc04e8543295102de0058d148113022430e8127017e0a7c9c988070ea63064396858d02f602dc0bd8089053e30642c687530eae1874403846b08ae01bc1d78127033607fc06085850ce21504a5441ff862e07b40ff419b82f6022414f8c190ea61874403846b08ae01bc1d78279105217c4969417b81120a7c3a9875718324e4c235845700de18741d792f3076e488461f858504f102de05b82aa824f4a9415f4089855e022460182bf01124b3411580891a7a48dca498457024e37d41558619279e432c2af8458824f00f47b2837a81130a7c07b865505860a1404440d395ca2b8432c8ae2816f37d426a834d07ae37d2057c4f500ea02da00dc5a10da6006a048c2550232483c048401b81ee300c00d810d015e1684069829903da34f419540d39a7a1684601801b021a034c0f682be81a7300c00d810d06c605cc601801b021a0d8c08c84a301a6049c18a92dd06e5049e87693ad1121006e16488d308a2049c0bd8085050600fc0c6810d00360d041b485a108c2133c5c5401b88a200fc08684a3003611842b7401b80360aa2093cfdf033604347ef812709aa183c1708c03069a05b425191911316218c39a91b705c64b74153419b91a603da093c33d11a637d2086c10d015e08ac09380f6821b48dc01e40af809e02bc00581330b424db41418965057e183c85c868101ed02be995865504fa01d427a819b031202bc0868423215e0f6630782ff057e06641bd845d21ed0f5e0b688ce87ab1ad425943c3830603a21e0c4cf0ac624721ddc61912710ee61988c5c875b01c42a84001800216e21d0c0010e1d0dfe00092aa86f700046c24373800236221b7c00119d506ee00081ba86db00046cf436b800236521b4c0011b010d8e0008d78869b00046bd4341800235f219ec0011b050cae0008ce0862f000461043158002361a182c0011b390bfe0008da285e7000467242e38002365a170c0011b150b260008d8c858f000469042bf800235fa15bc0011b410abe0008dac855b00046d942ab8002363a154c0011b350a9e0008d90853b000467342998002337a140c0011b51097e0008ce8849700046da42358002364a119c00119d908ae0008ce2845300046134227800230a20ffc0011859078e0008c2483a3000461141c98ec211842b2889e8383004400280e4837305d40dbc29122c106c624e84a10fad069604f847705723ad49c28bb70142235c2c382f52362099c2e741998002369a0abc00b01ba055c24341978002)))) (q (q (ReplayFast.packedGroup 6 0xcf403e87e9106a0a6c5ec8fbc8323030c00980a502fa024c19e911a81870294a16857f089e11b4052817d01260f9437e809d03460a2c061417d82fa340c0c88cff00260ffc1b7829b0ea606ac13c419182fa340c052819105e608cc1b7829b0ea61cb444d856702ea407466182390539064605283ed016e23cc68c417d8596097c688414782ea0f8467f40a584560ffc20a8d03039605f411580a5089e15dc236874f082a340c0c88cff028e113c222852702c6446a0a3ca89245e446a052c4151a0608ac1f6827d014a085c20a826f1a06064467f8291169e095c5fe814703ea446a20ac1cb19aa08ac23687c305363ef4151875b19261054227828b2405105611583ed07410ffe68883ed9352097a1dfcde7077d0f966fb8efe87c311b412f81630e7e06fc37e80a1165a00448f1815881871cfc03e8de70fc2345c68d887908c2030a1e4c07313c90efe88d8d18814b113c05283bf11fd09f613e8d1b0d0a347a1dfc1cb19aa097c052856b016e004c67f81c31a0605d468983d104fa0d464718aa084fb1a1c3478d18814b344c12f8d111a060d4467f83d104be070c2278687077e01c4236872704fa0294685427d9eaa0e3c13780cd04f90efe1ff803286a3097c0e1822b089e01c42368eff198e0c243938df7084a23c437e820b01ce0ebc7ce831d0c8a20da155c175147e142212fc22b0386113c30e825f0c920af4155425f83860aac12f822b10ba0af603880130c3a113c92c8a7f086223c4994425f8556004c67f8437042e48bc5298d0303860af412f82330d1e28d215ec7450eae070c155801319fe10dc10b922f14a63fd4235861d25e6113c03882bd09d20d4432383bf07ee0c641aa86bb0b0a2c3c68643bf886e004c67f922f1a0609bc145892c86a33fd413788f71a190aae0e182ab08d6113c1a88ff5045601c477f8cc7190e10940a088f1041617a46894351a68608aa155c1c31a0633fc1a882170c3a113c1d88d091a1a342c2b182ab0e5a19242c688248763113c2bb874f06c50d466898d03038633fc10b8d0d050e45343f48fd9019a18ea0e1c4fb03850aae92887e71e3e05d44cd933b053a133412dc07108da0eba0e1c1cb0386335210bc1cb19a9070e227822b08da12142af80711a06096c67f81c3024e40440dd8bf517ee34246898217050e0e2c67d8cc51a221cb430e83688387340c12d8cff045611b422782ab03862fd45fb8d071a1634443ba8619229a02dc3f081fb162e33ea0e1c46d04b633fc22784850abe4d4c21c84cd06a234240ba9339038645fa1a8c44f08da1214038906701a50aae236825b19fe0aac5fa8d0b19e6132c4a342ab9a1633cc688912f0126419c68987610d0e00ca12dc22b039633542278eff06124d0c0098bf517ee342c6848d1305da22e46888cf3013e10e464383b509a6162410cd00107ca17dc9df4217886e53220e5c0091a1e072c5f0822a8397340c9a880091a1d070e396858d058506ee227900c82bb113c23b942d0f8603d20a6c41f297d03d623b8071008e23c42a385430836438c210403f81122664163401381ea0aac009803f0112459416340f5807e15cc07a82ab002608ac04482c705022f2489682fe81eb0aac009803f089e15cc2348a05042e4964140806185fe0efc157403f8396004c07b801300c2247c01f82c701ea0d440a682950376004c1e484a322ea19d42cb824a829b018446a80f5002600fc163891f03760d4414a82bf055e0a040bb848881eb004c030803f058e03d40cb403f88a200fa07ac061123e004c07a814d057e06ec00984a30cea057a0a6c01311aa0aba07ac6550c1e1a0407a83a5052a11a42b992bb123e08641f687b122e61f1207ac57309da11a40e1815d0ab10186009837b01ea004c030818d058e0d4481187e510ce1f743f0886f1d921fa47e681bb02de13540f38f270502053417f803108064eac2008b271dee12749ca825b09750536009850322820aba07ac01300c206341638351052a06ec0b7807d0fca219c11580131e4e528414040618026065c0dd84d50026079c29683c901522eec1639023052a05347d487e507621ffc251937700c219d407a88190ad10f2600982be82bb1ca40ae42ab8396004c07b41cb80260aac81241bb8026072c01e40f581ea06ea17ec4e108d22d2c17e43518026065a17ec6e7091e0bf20e5c4692029016e14a94471fc1004e0eb8573266a004c1a881cb08ee40942198b3b00b615521b8c7e510ce1f8422e940f0801016e85480348027004c00382cb06460d440e58477165a5222009c1cb0aea11dc99a81d71522004c3b783c9200d004e2ba81cb03ae155c98c847707c22a449228005002201c4123900106be0dc49228013002201c4002805b03ae4cd41a88ffd200a1ad43909343282a1094300860286e315d40e584770aaa10cc663435186a210cc8124351a02249140218045008e00ac00892271ffa072c23b8439114e32ec2b9942b1522321c2aa90f10ee219b401b90d906e223e41da84b5082a0d7c08884c706a210943b3860308021634435886d1f9a1f7c6a6805319b233743468ee286a3131c3d893231ed23d9c282842503ca0d5c1a88163073a2234301441587ca0872204c6d10eb90ffe119829d0ec20dba1f4c50f07fe20121efcf251c6d0c4e2ea815f1bbe0f7c1898e1307d2359439d81a318b6) (ReplayFast.packedGroup 6 0x108ca3d405b811a0b1c03982bf00c2016c251906a811b0184597825e80e7045401c40618072004c09a82bf000212b416484a301be024a02dc16302ee014e99582c6807300e40cc82bf00a6016c0308197011201ca030c2bf09460184039d129058d018622888e10676057a02dc0390332133c15f82c90ac641cc48c82c7011216840cb4053800200f40cc82bf099e016c1638053089e0abc23082130abe0a9c242405b8112014e15781970946006c1638177045500e601e800180b6014c03085791b72022416382f3118a00e423382ff0762023400082af02be3a740cc403381120b1c5f28032807300e4a1782c880b7014c91b82a9058d014e07b803900a602bc0cb80730592000415781990af21134340860f20461f842308849099a016a039c03900a602bc0cb807300020afc06e82c90baa1954226857916f618b404990231e264bd43f0859f0936127c437925d03a20bfc114819906f6116c89e840d162e094c10a40dda5220a02057c053058e065c01c801b059250bc1574073850601cc05782c7262e0a4c1b540af850e01ce14182e106da4c5c14782c680a703dc029809301120b1c8968089058e0a1c04482c700720b242bc80790fca219c17f8bc9077d014e01c8053084627f4164405380a6018601c82c880a70a0407b857924b2485c0304039857e079c0008039026a014c15780930232113427a8199015e0b1c0b8923305fe01dc23387e10fca3b24433897106f601cc06e81971e4e0a0420e93f702be1c9c3b0818b15b5037627a82af015e0b1c01980f713b227e2057c089021a065a029c039012604640f381350002066402981dd12fe0dec26d816515aa3fb40cf82c680a711ac0498119089a2a2430e8197015e0b1c0b893a70fca1f7402940af889a11ac544861d032e48dc07980f702be1a3450d4039800202bc0cc80dd032e046c1638e290071046e9b48b2f06f60a044b885970dc500e607b81d1045211ac2268171052a01dc3f487e10fca1f9c7e68fd9103e46e4140842325ca4a24501855f05fe057c01c845b07a21a3488f84bf240e0804095907f03660a9426c84d702361cc429a40dd833211ac0f3844d011218741638a8912fe468c1bd40af809e13d40e480af01120b1c0b882af01ee01dc3f488a301ba04940ab86dd02bd037607b82af083e108c17f80fb050102be00080af01ba0b1c5c19369055e0f640cb40dd89ea0724057842301ba05c403b87e91f9a0abc8a08196852f108c2bb8486815f02bc14b82c6856f0abc0cb8281052a1222057c0af055d07260278a5103920b1c05783a083932944027800102e206b45f282ff056e0ec4157815f033207241bd837f093609da1bfc1990d0616dc200866310d50ade165837e835b0b2c027819706fe06b415740dd809e037415b411580260b22000c0130592000408a82c680030004049856b28260afc128829782e245fc1408597032d00062b584e1089a013c14b94090fb6000415f805380a600ac5938fd705fe1f944ab8867077f439c14043af88b6103489e8401093e4d521b7c5990e9215120a0cbd51f7e0502092c44d0aee049423f433d8da21c2a156c00b055900ce5b582af052e066414083b102be1d84341803285e71f8c43284030802163424d88b124d2420202dc60f00b509c6138803c852f09c4808803c84e3097c13882af058e0a5c2d0860f24e21f343f487e11f9a20d431c863d09f2212432f923e85df066414ec57102bd09e62af82a724e909c60cb827904e2097c16380930baa09f6896808d01ed09e613884fb05fd09c6049803f0501097e157801b0112065a119cd2d07a63ae20bcc46d0466526c0df8179087e0ed211cc3b5190e027c03d423388da139437e81bf298d08ae26784610c1e42949d6842d0fd6218c03e86350809085e3468ebc83eb1a7c81041db886a10cc0e58469090e37dc2128eb926ba276c3368924839715c449089fa836b11b4a3241ab836a11b43e182b9090a0284494854b15cd024e04981ab1a1d012663f8048836b11a480641aba0ea085a0a3c62104b502de143893e814b063c51d4093845602940a38093089e072c038846d285a0ebc27d84cd016e150c05082a319aa34440c08d06816f024c22781c31dfe051c05b829b232e17f481940b7814a06ac05b8cff042e05d4145807d1a1624dc68841ab828e024c5fd81c2828f08ac04980a5028e02dc222860d0386113c77f821703230a2c14d8c470eb617f479582f11e5a404a0a3c1cb19aa187c04981c3045610f43e180a509f6174c1658007032233fc1e2873f028d064630f8093038608ac21e87c3014a13ec2e982cb000e05d40a3cd110f860a2c8b0807d0b1a1fa43f08835162a342c5fb887f03ae076415183351d4e4ed417a40a587da08aa049c0a50126113c2b88cc70455030e0ba911a814b030c052819104be02dc68182910356051c1df41ab814a064412f80b71a060a744b0836e8323030c04981910ea20a6c0da87530b1a0a2c1b7923500f2093c3f482ef106a2f620c8c44f08da0fb40bec7c30ea20a6c0ed83eb032238e2061c093089e072c1638cd708da0fb43a8817d01860a6c0ed83eb1c721f0c0c8cdb70c4209c41ae90b28187072c16383ed0186336a0bec1cb0126113c1638571198d030e4f08d028127085c115828b01860644681846d0f8605f400980a50126)) (q (ReplayFast.packedGroup 6 0x4cc504807714623e945128a33023a045c3f386cd093a08dc9aa889d1e3e22cc1a988511bbe0e9c82240598846024c0098135083a373c2ea8dc30a5a404408d8089007e202c6948133141228dc03b917f1f4a047408b87e10fca21bc3ee80591ded046e6ea80131bba11740638dbb007e202c26a8d29082e01dc32b87e0818f02340634107a022000417d8dbb26ba068c2118093002604d420e8dcf0baa30ec6e1852d1baa00fc26a81691a5204cc03b8ff1141245fc7d2899d0fc20d1c08b86cd093a21c476490a300b228dc2fa8a330b0208dc1b240598d9a00c437f888911b6103c5d38338807f114408d88d900120164009803f1bea370c7198e371992129a01fc00108a2046c46c800900b211dc009812b024a041c003803e824b04944b98dde8257376c0b28e0e824b0e440b0411b8002002402c84510236026496e8093024a47946ef8ddd1bb616846f74125800211dc0098df502ca370a08dc0010012016423b815f0332024c96e811b1d7e00149ae8f411a5a1c740d1902d063a049208dc013033204d40498399071a065c0008013062e04ac2568013023606b407b8a17143e286c2fe862f01b106b61ef905b0101065e09a809304de065c07b88b513921a0404041998002004c01189ee832f013c09a8e5112a209ca0afc00108ee4b5c995800501264d747a08d2d0e3a068c816831d25ba0496004801302be0fdc092810707a2512202cc059032e024c0058b2f1cf1065e0cb80131c5a37547318de91ced065e0008451083a52fa02cc00108a2004c02c814d012604d47168dd51cee04f42d089ba80b3000473a8059012602649b782a31cee406c72640598026065c7138dd11cde0464793886d0fbe01620cbc00108a2004c0cb81ab0332165c19b41998d2638ea0cbc0311cee264c726419580020ae417a4173a0f200020b2c3f50909058639a8df51b76159c0b985a1259d057e73d8ddf1d1a4f6c70941259c5a38cc71b8e35199204944c44133802604ca0abcc11181a0cd2099c1a1011a0224063412b820e3872092c8bd10ce482208dc0131b8638b44b98e32822b39dc2bd90d0821b49ec7074107800239346e581bd1ca6043c0b9924903da353471f8dfc820700043e18f730c4e1aa435b88c881ef286c50a82dd141903ce71f800081df000404c919481bf2b7457b81ef15e5031e08180008113000404684ed03aa004c21b92e30682037c04480ef01e6114407b908f026a12b40638a17037a1d9c14a80d881ef00049b2800101e6114406f801301ee047c43040f78002004c046843725c60d0406f808901de03cc22880c7026a283a079c00101ee022407780df25c60d0421b808d09da0754009825b076e041c70c8161070a0ddc8478187070204d40638a0f143e285433d8a1a818f024c08c8855018e0f7c07984e281df00049b280010026023421b810d00ea04540838e1901de0754276816107024b8c09a838503ae40143008a0f18ae031a08ac00f000201d407b8437011a13b40ea8477002641042ae83fd08fa08bc430838101de29b2086c001001e03dc27681d508ee004c08a855d021a0ff208ac0010026041c70c81871a8d04362288d4681ef00040ea8477014103ce9ff8dd481df38cc14792ae81bf003c0008b7f0ad62a8c820862303160bf2046c08d000211dc0ea80a1057213b4057801102c2010c0238df728f61ca49e38001015e010c023847703aa028415c80df200a1ad46fb93530d4616a40088e1909da05840ec8377070a4f8c3bb8705110e2f5474440df800213b40ea8477208215742b8803481bb35646ba8d2f1aed023604680af85f60002046c00108ee13b40ea8ff916fe004402181d91d4e41ba044c2f9000101ce1ed8fda80e3004c1d4807d0fca219c78c8e3280c3004c128826280b738c49488e3280a7004c716403f800211449c283430355006e00089a9002650b453f9086801f01c4000c01b007e113c0078b7b055e014c296801b007e003c000805b00c2504c10d82691c7215fa030c00f009e016c156805300360224163803f00c20e943ba82c880c303dc007804f00b60ab402982ed02bd016e029852d007e003c211804f09ea29440ab829701de057a029c00f007e006c92384690331003e049801b007e1754007808904fa0b1a01fc281003602241638e2922ca03da019c44b0c91003e01f828105fe006c019861d0b4e255c007873c80670bfc019827117ca006a019c03f05fe0abc00d80330af22f24140403388ce006c019819500b62f242b5805280b7006c04482c7046a0c144a5824a807f006c17f803f17ca024a01fc03f0035014e00d8089058e113c00081e3044e0b2407b819902be07ec4a0837a8073107c049401b85520b1c0cb80390502000460180f700360abc5978881012500e615482c7032e000460180f70d1600e401ec36f012500e60998001800200f403982bf011a024c06e841f0072000425680af00b611a4029852d0946446443188691d92200478f86e106f6037c177815f295221dc0dd82c7035a018206fc2ff038e065c227843707920abc30f86830b6e172c5da40dd807211a40468093015e014c24384830abe113c15f829d032e165c39a92ce815f016c140408da3ca0afa030c197055e03dc00d82b7058d014e0b1817500a5016e02d819700720184234924680b7016c0af80610072) (q (ReplayFast.packedGroup 6 0x15120a6c159029a2b842f28afe82b32c0c57185db160105362eb85df15bd01fe000846d01ba00343e18c7f07e2026c0468049083a047426284110d461ac435a807f00de099423e8f490f820bdc1cc8383092d0126000846d0f864c94a4f8b6f098a01249cc41338cc25074822400d8596001c000808d001a11b415c80a1037e04cc1a280dd023a1f0c4da413380024e148468099036a15fc0bb40fd9a7a357a03fc001008e451c20d400d823a02343bd809b001a17540a6807f02be0004046846d01ba026407e8433089a04cc2bf813b06be0d5c497413380021bf40df91310022056c09c8eb1041e0d7c49740fd8002003c046846d01ba026c08e80991dfe121442181330afe1bf40df820f002205640be8ea71e9e1a7407e814082fb00043e182f707062a1c5ea835f021104ce000809908da03742428843011a04740bf81350ab604ec75982f706be0e0c0a0407f82fa00342ea811d011a1dec04d807f023604cc0f393490afe0604095867f1575060673f91c11d1501fe000817d001a01fc08e808d0ef6026c04c809302fe113491b945f030239fc7198e8b1ac239a43b092331442376c0c28a3b03e20f8c553418182560d3483a8d5c82fb00342ea808d0136057e7418e8d1d1e1184307815f246e41d46b2415f811a026c08d81331cf63594267914f24a104ce0008f110afe00da03fc001023a053423680dd0f860cd465c800108da03743e1809b023a00340a683350baa01fc6358309023501fe000846d01ba079c03f40dd8002010c0e7809c80ff000404d808d023a1dec0a6846d0f860cd46558c9b196219fc2b28761178641d40af857e801b0b2c003800108da026400688f128ca0004236800d013a0f94000808d08da02740bb857f002210cc85f400d800204cc0df81cf011a026c23687c3013200340be80dd00fe15fc243813d084a32cc73d8181030614020c0c97903ca1a8426291e882fb00040df81cf011a026c23687c3013205dc03f857e82ef00046fb848681bb00040068133037e073c08e808d0ef6026c23687c3013201fc2bf8487084a31fc19a818304fe0f8c497407f800211b42268a891d6643ec092872324821312006c001026606fc0e78099026a003403f844d1dfe040c000844d08da2a2404d80dd03ea1c12081cdf700010376000844d08da2a2404d811d1e82040c17482eb06c20e5489b407f8002026408e808d0ef6026c236857f006e121c6fb84251e8205dc1758bdf0836333435086af0e0a1d74497807f1d0639ec8978dde801b000404c81bf0266073c08e808d0ef6026c23687c31f7a025c006857f006e121c2128c7f02ee0cd45ef841b199a1a8435787050eba03747418e7b1bbe44bc71b40dd87c62f52006c001001e11b43e1811d011a1dec04d844d151248dc871810303ea1c140c583e3001a189c35a84c5083617a40008099026a024c1ef80dd028f0a2c5074133800206fc0e7808d08da1f0c04c90f9000211b4092857f2642121c2e6817d08490496000846d089a2a24a3290e318f9026e000811d08da1f0c04c89a9089e50b49a9809b011a04cc0df8147024a15fc5448c4704ee4c7430f90e3048a51940becdf70835051e000844f09e2051a0bbc001001e026415889c282c337648978e7c8267000408e809b08da4d4c04c88f10849049600089a9013205f208ec00108da0ad40e980a081370004236808d26a650b4227809b0dfa049469e81330bfa38e42bf8c1109ea04720afd23718210496000846d013602740a681cf024905361658006813700042369353285a026c0008011011a0a6c09985fd1c7215fc17884e7012e41ba099c29b188e4cb42bf41258f86390c19a411d800226a464b8cb109ce18640c8409b800211b44d487c3011a026404982cb1e22001c9a186fd037e3c8c02180a1056a026c6088d5d1aa6358c6b2815710ea0fbc6af829b1349026e00086fd089e0f94007800108da06fc05082b505461bf4021800500220c2416580071352023404d811d192e390c123411d80020b2c00389a9023a049204dc0011e46026c8988c8d196213340c041259bba22946eb411d800211b4a16855f0f8605dc6198c710506133c6288c9b0211046e000800f08da0b2c003811b023a3a147198cab1e221bf40df809b1ac2004400280430142376c61982b506fa091a08ec00102360b2c00381251e2206fc08e8feb025741d46b14125a0ea34f46a3411d80023c4404690751822357404d8b150bf634a208dc0011c5a39dc78890751ab5041e0008df50612382207dd11b1d0d006e000801b1a5238fc02cd011007d006e00080131b8611dc03a801b1bb20164857935328f637540998ddb1bbe05d42b388610e6a36ec26a933880370004009807508ee006c6e5808d20ea376c12881bb1352377c20b86831bb9006e00080131b86041c04992e31b764c9c3f48fcd003646e46ed401b8002004c6e1810701264b8c6dd93270fd2228c227801b029a377407d8dce820f000416585d5002611dc12e81071bb606ec6ef868f0236373c9b58ddd01120af442e87331469046e0008013187630dc47882f9034636ec3998fa522fe163c2cd84dd1fe1041e0008295127a1a2c79b919b1b9d01660008107008a075c2118093002604d420e8dcf187230f461d8c371b8601642ff85f50bf240446ea811b0caa022401f880b1a52) (ReplayFast.packedGroup 6 0x1643e182cb03ae07640038c1102ae390c000805900fe358c23686190f8607640eb8157188235949a9942d089e026404980f51abe354c34188cb054622ba03fc059003b00746b040598012300c037801d001a016473f406f80de0024000806f08da01fc04e808b800a1eb203fc1a300de01fc0008c03003a0264049800d1cd2383c6ed803101521f2c408923711a625c486e8e2c80ff00040378c03003a003416288f12506068c151810d1bb648dc08a406f803a3584000806f1ac61184296846d0f860034a1693530abe34e46a984db008e13ec47892830c32068c019841b096e4522019c001001e113c236910921c600cc0ac406f9ac60074037844f1ac101be00082cb000e116c203852d003a11b400684851ac2132469c8c1100de356c83385791aca351c130890b1a5101be000846d003a3584608800d1a72059458a8d2910c6100c200829b0b1a126c92f913f01c1007604a801d0093000423689b8803b02544698001012a0074236830900920fbc1908cc70afa18a408d80131fd20b2c00387c3001a3594045807f0d461ad40f2862704b647fc037408b801e0004190830908da3d341fc806e80ff003c0008321198e15f4184801308da13cc12d81f5016a12ac037c0d100f61d9a024c0010c52025408d82cb000e004c23687c3001a042435386a90d5613cc0ad401d80020254165800708da1f0c228801d1822042200ec001001e02541f78321063e1144184862902360b2c003801308da1f0c0068099012601ec014807f013a025c0378651009200848e382210d6a1a841ea801d261e022a00ec00108a20c24314857d040a11f46de87670eba0072024c00100fe11b400687c3063e0254314832106120b2c003807b0132114401480970ca2046c009806f013a0fbc04994a7017a124c08e857d040a11f43b381e5003b4c941cf80d1003a012208ec001063e0254314832108da1f0c18482cb000e01ec00680bd0d6a529c03f8eb90236121c0458ccd0835025e00786b10d5e02f42d6408b800202541f784510236004c04c809301160bdc628835d221e057a045c00108a201fc75c8001090e0254314832108da1f0c18482cb000e01ec1f7831f0236004c04c84ad0ece1094099808b1aca24bc06883990ff101fe00080950c520c8423687c306120b2c003807b07de0c7c228811b0026003404c811d20660bd40b0809706be12b43b381730a0a443c1cc807f1ac905ce00084510612004c236857d041e3fa423e8b2b17020b3a0b0c00108a20c2417a8097043a11f425687671551047600080950c520c8423687c306120b2c003807b08a2099c09e9303023a05da0afc77b125e01260248d74823b114423e89b28237000484682cb000e321c3729385002611b43e183e5086a05cc0be85cf0d5e057c3bc4095800211b43e182cb0236075c0ec8095000e05842428ff71d4e04741f882f50bde0a8c39684b882c3046c2b8811d823a05840068d471a72356c6b28e15281622520bec17d00010606000846d001a10741d58c4a812b000463980010236026404a842528f5025608d81910302183c0b0811d001a025422e81971a9634fc6b381e11ae9065e000809508da1f0c08d81910ba20dcc0c040958002046c0c8818102c2047400680991a6e355c04a8d548323000423687c301320ae40e59385211a06bc05081ab02ee248c9fa4181823a358a07ec00108da003407e4161823a05848088d5c82fb0ae433b41618a5a046a04ac4d5012a024a0adc62704b505660008ccd0b0e04ae9a5825a823b0474808811a823b300c006803f02370004146846d001a49ec81a82a3049e03f675c82f50142010c59c409b863e4682046c45303f501fe49587a700fe1e7c3cb8b9480ff1e9c5cb87a517a5015e18683c2809335646a08d76807b07dc515400d8002026c046800d1f4600f473f8e77009217540be8e3300ae3584601912f1bb5015e000800d1f46026c01e8e770132024c02485d502fa38cc92887e1011a39fc58a8e8b270a20b47344049800211b406e800d0f860b2c003809b007a32ac1f88fa31cee023473f811d1d0a046c7538195225e3a2c6ed8c03162a48446b0403d800200347d1808d0132024c01e80310092175403f80fd1ce6116c02b8d5b051e48b202bc0010132024c60184fd00ad03f6024803d025634f407e412b800201242ea807f0132024c01e803124a208443f240fd8002023404c809302b23572024c001007a00347d1808d0136046c0248e7d1cea116c267861510921f8492880fc809300041658007001a11b406e811d0f86012415c834507e2422a024c001001a3e8c02490751a7a356a024c08d20ea34f40958d5d162a4f4201ec0010596001c0068fa3011a11b406e809b023a1f0c01e811b02b601247318e65191a0fc475381951cd626fc83a8dcf1806354a024c001008e255c20e804882b700047d18e7520ea05846018d5e807b023400685d500fe060401e815a830300042ea807f001a3e8c04c8093270a398c2a288270fd2494469e8d5282b700047d18e791d0204ac8978c031bb900f633e8001013200f203fc001001a05f47d1808d013611b41658007023638b471784cf0c2a056c712804725064e1403f82a31c6a106c33e84611095056e000808d0132056c049417d80021bf40afc57d02ed056e7168e2f02b3116c26786150692))))) (q (q (q (ReplayFast.packedGroup 6 0x8473e8ca3193e0252010c00f0002079c045846d1946327c29680970076421c9b780251a5a40ac010907504863a14853824f0131025e0068e51019a025c743809904623a1204cc001001a025c7438e5101160074226846d1946327c0fd8e0d02ce446a04bc001001a022c7288291003a11342368ca3193e41d474281fb1c1a059c03e87e90fce209c40f93fd0d8e3a22045c00d1ca20a446ec808b1d0a4fb403c408b801a003c7288291003a022c7188171012e38347498e7d082603ea04bc00d00020074728824d01f5022e000800f001a0074226846d1ca2004c2bc93431cfa496474487271d0e1d84045826f019a298a045c00d000200740bf8e0d002639f47288291183e421a00ec00d003a357c72880431c6239d40458e85052a4fb49cf408b801a000403680431cfa38c473a801d1abe05d4728808b273e0c543f2872d10ce446c743914b0585022e006801d1abe0a1c728406d800200340218e311cea00746af81751ca211b40368e8503763a242b383d101163a1c15e84391fea306442e84cd146e4cec3ca83508117000400680431c623944236806d1d0a06ec7448e75003a0e2c6af406d801a00040218e311cea00746af8e5108da0a549ff939f1d121fa43f08571106a00cc74383891c1a13549d58e6725060a8c8fd403390ee072a00ec01d01e61edc01f401d88a239f400e938f1bb2010c7188e750ac6133c0048e850b42246200ec0431c6239d42b180091d0a1144706801d03523d740194059801a1dfc0218e510a5a199c2bf92591d0d010e00080591abe3c440218e0c80b3003473a8e5100b20a1c0068001002639f49a18e890ac2133c65188171bb205e40c7827f1c1a05bc662807d0e5a1f840368b151d0d01b600080130872321c82b8b4080b300340008e751946327c7288e85052a016474382391866376202cc00d1ca2004c73e8049a75a1f8481140439cea06346ec816d001a06346ec8e751ca2064c99584ad04de03342518b0c803b003473a8ca11c1a394471881a90ac600746af87b700674acc6ec401d8ac606a426a8163052a4b544ce82ab102623043f487e1103a1cdc05580ad106a07f48fd920725360b541e782a5268e164c1b2400d8596022c0038013006600040458013008611b402c801d001a01240b58db90abe01b44b58c7080db000404c80930062022c009801d00b20124006828b00da427c70587e10002016402189a9001a38141dd8e108117000402c800d003a01d402480bf09ea06840458df508da010c22781648117000400e800d009205ac05f809901260464077405980b20004021846d26a626a404c82cb000e10940ae80330115016600080490086003404c809309f601640f383091cc6041c018806c80b30004021801d009202fc04c8093026a016408c829b028d0166000804309f60074006804902d602640498df50152445c71240498092004c021825100b202f404b8e2c817b0004021844f08da4d4c4d4809928be057204bc00d00b201240098df509aa00741d480bc809301640248097003a00346fa84d50752022c05ec001008626a400e8e25134e38d204bc0590092010c6358dc3121638b2045c00108da1f0c021844f26a636e44d4800d28be01ba024c0010596001c23687c30086113c9a980490612025c14d9033258231442fe82a3021219343068c97003a003462a816f0115025e00082cb000e00cc021846d166e4d4a019c001001e11b43e18043089e0034184801926a636e44d4801d00ea0264023945f190a4a0c478803308362f7c01089c1005101660008099012600740f3804313520034145809709f602f40688059054602e4a0c80790852186430d87e10fca3a047358e1110de219c8cf840d1dee100c05685a281a344ac00e40bd8002003c021844f08da1784128801d0516079c4d4800d0596001c4a7807d0fd21f943f388350fba207c05e82a304f621fc3068cb109d2256a05ec0010132024c021846d1b72157c75c80a10056068c02a907703f9025e00081e708da1f0c02193531b7226a40068099084a057403740958002114c1d684a928b101fe000800f08e64c94a4f928311e2153c4f14043803a41d402140038002003c236856b09c2000a021c00108da010c73b90671d1a0034707801d202a40447198e7f264e1f843f288790fba01fc02c82b91d15010e000801d0596001c0068099012a025c23687c301a249443f38e0f1956010c78f80e1226a126c05e813b066a232400880051df636da05ec0010596001c23680d1001a007404a83a9008602f492887e9106a410c74282670696065417b82a31d160a0c43f40e180020b2c00380d1001a007404a83a91c1e135465592510fd6159c2b18e8d1cfe0694745917f135a15ec0c08e6881a3025471940bd800232ac3e191c507c60cd2021c001003a010c0eb908d1cfe1dd474540978002003400e83a909ea01d404c809301020684077409580020b2c0038097012a0fbc1ee846d0f8632ac0844097801a383a04ac609000211b43e1804909ea0b2c003801d0b8632ac03d8108811723a400e406d803a0034036407f88c21d842b29362807b28bc01e8a0880b30004236809901263d0407e802b2289007600e800100b2022c846401d800201644d4801c80df0004236804711e24a0c47d803302163a9202cc06f00b23574000846d00fe) (ReplayFast.packedGroup 6 0x1c19e831d00f502862ea8145086a533c38f848516ae1ed420440518062074c151804712ae01440e481450836153c11780a124f606ca050c1450062011c028841b009e255c05281c9021613142a7822f014218040549490814300c402389570195021e227814504a6082c050405180620144141804712ae013c00e808717f1014601881d30cd2013c0238957014a07240d1812b027a045c22887b7006e02141158155040a144c02883a322ae09ac0de898315f104ae22783790c99045e018804712ae04f413a8ba3027a013c05481b313222d32037c4fb0392029c03741118a8e066a079c70d1fea0c740f740a5814a011c0578013028a03040ed847d02a103060e48145297608aa052c1d30392011c0a284350cd20302026c013009e04d402640a182820882046c11d00a3060462d8176809b004c25681bd04d6285a01ac051006900c601887b7037d010e2a0854b03ca0282018c10d037e00c40f38147009a0474018808d04a608840098145089e0334026804f032e00040bb80a5084a3b54095804502d6234402140a5811a05149a9803104a6004c22780cd000e065c052809f039609942c4821910750296046803104a608840b7812b0ec2004c1298145089e0334052408d809a00c40b5811d032e06bc22d84cf000205dc0b78986809b089c018c16b009a13d4079803100fa02340bb8167264e48947d2917f0fc21f943668ec910de1f7477b8b2702960d1c08b888b174e102c20784270dd608dc44e88ad1166221442884a5034e12340a4408d809a05140038111032e0232088d075035d01360e6811d02d601f4227925102ea1f947d2917f0fba126c2c68b27022201340be812a809b1f8443790930fca1f7477b917f044a1fa441a861906e23e840268a76839b047403e8175021e45fa0dfc0f3030106d608e925100f906a6222913f22b905f642e926115d630620a5cec90d9a116c58b814b0816160c38d869a828f06ac009807c81e705ac0a380f3021a0474919822700f905b678c81b2828f00c4079814700fa45f43ed8865023a0c0c78c81ae828f03cc113811c81e705b40be816d02d613d405f912923ba051c0d4803f81e600fa0b6c013035606d40ec801309460514200886302da22ac80c8220836b44a4086417da23221a478f905300f905b605f81cd02da06d40df800908b6133c903817c83a310740e8429d828a08bc14b4217946e0cfc51440b1802202c41314179a0463ccc10b400d8036375a000c001001a05e214dc32b000105ee006817b000105461d58000801f0034000800f02a1033e00680cf0001066e006819b000100d601a800083b7076c000402d801a00b400041ff801e07fa14bc00d0e3a000212dc25b000101ee03d8000847308e400042938ca20002148c31700010a3e007836885030b0c000427f801e0fa20e1c00d0385049e00781270001034e000800f01a501460078050816b003c05a427da85a000201bc037000109ee264800081cf039c000411f823e0002139c00d14fd09c600784c284df0034503426d801a4ec211dc00f001a08ea0e6c00d039909ae006885484d300348b54267801e1c9a132c3b50001098e47d800084c3132c000410f801a043a065c00d0195097e006902c84bb00346934253a6860002128c00d1f6109366638000849747140004247801e112a122c00f088509060068706847b003c22042359dfe0002119c6fd0001035e00780d6845f10e4000422b801e2d82114d3190001089e18480008443003472b41bd801a06f2080c1010001087ea4f8000843b526c000421b9a5a000210ad35d0001084e00691e283af075c0004211a4720002107d36500010806992800083f70aec00041f598fe00020f7c00d1f3a00020f6cf5b0001079600783fc83c74c5400041e18e7600020eed36f00010766788800083ab4b2c00041d3a50600020e8d3670001073e00783fa8397321c00041c991e2000204fc09f0001071e4308000838b3d0400040a3814600020dfc00d1bfd06ee23c8000836b00346fd41b3801a397a0d7c00d1ca506b60068e588357003472741a9801a38820d2c00d1cc106660068e00832f00346414195801a37320c8c00d1c3d035600780d4830300346e5417f801a0b020bec00d1c0505de0068dfc82e700341fb416b801a39220b0c00d04d9057e006826a807700ec00040a18142000204ec09d0001057675c800082b707540004157837e00020a6c1c50001051e0068d44828b11b40004047808e000209dc17127cd04ce2c68bc68257003472a411d801a393208dc29520463b043f48e8f0c7e39e208ac00d1a8e38d43978e1c8227384c71b8e7b04823592086c00d1a9904260068093026a21540a6404580024f8c2e880451d71021e0068086820f0a4452540fd86be0f1a07dc001001e11b411940f58002003419740ef8002011411e8eb881c3003c000814521fa1c5a068c00d063a0ca41fb40cd801e00041e581ff014102f6199832d03bd02b64ca8e248157087c00040a9801a09ba04cc4e31a8d025e0008623025502565ab801c8117306430e838f0c9101f60068e1c80970034150402180e238b200ec00d0042357c00e844d1ca20c0c0898e8504de0334025402180020084718830900390086006800101163944148801d004239f49f58e0d02ce01f43f48095267a3a1204ac08b003a)) (q (ReplayFast.packedGroup 6 0x4c2b88047229a014c71b855f0fce3c7c3f48fcd050e051471a8687284a38cc2278035018e37d46618e37008e45343f48fd9159a1e1c9cb40538ad6014a010c013008e0a1c0308020809f004c02381d5004e00b620e912d1c49009e0098061129e410c00e4007804e11341268027044e0c9c0a2856b000e00ec98e8262800f0c641918027044e15dc0b986a50e1215ac2268007064e0c04183814525ee319c65a83d10222147428b80ed15ae30e2013c04f02c6009c64a8fa5080202ac43480371e3e157c28384d50419009e6268027007600940e74027989a013c0b18b45000e0c641938301060e04e497b80eb004e02ac8969043191600b400e4139989a063c027cb45000e1acc19283190d720c040a2815f0026013c0c6821d292e03a42798005004a0a7404e80a90412081c406813902ca13fc4884165982632fa09cc007156204e452a404f968a0c641938301189a28b40b2804f018a30e20b2c03b039e057c119802313bd057e18c8327060e0c045a280ed026e057c61c8c4d018b2a2c0628a1682bf0c64193830706022d140768c4d14590566227864504b503b607480ed25ee009206cc0190155032e1ba8c528177097c1018064803301b422881450f6e02ec01d8023013a4b5c423819f030e00fc05382630032091205dc04704aa032c73b80cb01761edc11382990102283205dc7b701de024c054831f06420c640ac849b01b200b42288145033e1b9c96b827b000a0a5ca178263151244dc05d875882b303bc054835506ba1edc228814502b212b40469011006e033428b89d282b303bc054835b0f6e051473b819f25ae001414b942f02b1032e06587b71c66064c0ec81e103464f4a065c7b703ce13d406584ad053205660408a1682af0a0c13a8ebf00460a140234151807604ac07d414d850e02aa0a5c1d10039052672381d11c55051e1a780a8828317cc0494105863e041407f823b00c904f60a2877f27c6533c079892f17aa091c35a847d0afe055c138409f81ba027c19a413985ba2a72097c35725ed04b618e831b02fd02ae02e8d61025a356c0a2810d181a3044055812f024a01a44b98d28825f04e40978d628273043402e8fdf1ac104be055805d1ac204340e890c11aa502ae02e8d61021a4a4400e408b828a00ec0e2405d821a04d4086813900ba358c8ed88330fba00b477c8d5280bb113c117812d1ab604346068c11050a04e412a9477003a484c2c69261011621740558c1900ba0e546b28d39027a351c009823504ca134c08485890bee34a40978360827b0f440b48a2a827304340378135a77a0072096c12d02631134126412d828a15ac2bb844d019a04b46b28579021a3034098822f04c23fd4288801d0d1e0b62098cd47021a35941e881451ac21a341448aa114ee092c1c7817306b20b62096c5771aca15ac6ae8d630ec20434343829b159901a601d8025013a0714034875500cd01fe01c807e809f013c09c4029809e00a2054c04f02bd024e02780a880cf019c049406980d2024a032c065012501ae0358092825304a4049412b8262024a092c4230125045e09680928047008c0494025804a024a01dc03b0125034e069925882231dfc0a0410b88a60d8a070c6f301c104260a2816480bb017411740b5887a02d2083c107008d03f61eb804681e706ec7b140e7916a011a065c4f501b102c605980b0806b00d4133404388d2010a060c6ef01f9000e2268002814b486402340a18f5231e2016c1d1005902660098272812b1454159408d828a419a043c14526a501ee0dd867080cf00ec0334069807601a2032c03b00c901be0f181c280db49ec14685a12426185485e82d305460774023809280bf07d4646405786aa05ca028c081132e0262026c25d04de05c40ca40478062011c027805100be01bc03d8057015e0134046841d015204f404a8037010e10440368b5712aa3df463680e902c606bc8c0810c80db00c402b805f008e02bc046841d00f601b204ac1c9028a0442046c14502a2121a02bc06f00be01440188047028a086c0e981c9009e021c08581df005a042c26286010d6a1a8c9a080a9252a00740848b571efa015c3854087806201440a2819a80f701bc02f80510062011c0a2821b03a60724027844d2022419ca2f8485044201ec20d8249299e4a5409282470d42098c3828251028101ee226810b0a9e1314888822a80df017c0288031008e05140e981c9089e13ec2418485010e01bc03d827f04ed021e0a2844f090a13ec0e981c9008e151c3dd80c080f704740d5807b0062051422784850906017c028806f00fa439c1e0886d03021fac9c781b5021901ee01884fb0039017e0288031008e051410d81d30392013c0098233044e017c22784fb04a608d424281590152039c07980870456190404a405f8062011c119801300a2017c01681a502da06cc0d6807b0331017e2ea82590196017a03dd3d710c5017e2ea813d009e02a41138031039205340238233002601440e9814516a6100c43587cf00f6017c37b85ed0b6a106c26286a30d621c14385926d0afa0fcc3e0405f96ba2d642ea8b5716b6056494a879508fa1abc02f822080f7089c2ea8051009e02a409e8b5916a600c4023823301ce07240a680130346051410d81d303ea001c8868b5f014208ac23e808d16aa1e3c110807b16ae40f4330407b8baa) (q (ReplayFast.packedGroup 6 0x25b474981d1083a126c7418003014e469c25e87468103015c01b805b00c6067c0558081052a09540bc408180b6015c01b806302c6067c05580770fce207c3f287dd033a01440468227002202040428b270aca0d9a028c03700b6018c0b182270022067c0ce801d00a203f4055405b808e00da02cc2950241015e02b80890155015e02b803700c6058c03a80770042016c3f04057806e011c0318163044e00440c4818501560a1c03b87e10fca21bc433805925ea3c4c3668e3300ae02947128dc318ca116c1d784d9130d029601b8227008e018c0c480ab050e05142268a890c1a029402b8e3503a238c205bc3df164e39b2053c5bf043d02166ed8e3302763a3202dc227006e00440238df500b638cc7178615162e46dc71281d11c69018e0428063006e089c0a2810125ee0d6c0978037008e00440ab8f0e812f0b7453b408580c600dc11382991eae025a031c0a700c5015e02b805880c711340428063006e02ac0238255020e03bc0a34063806e113404280bb0156011c05b8a2714ce095408380ef0152024c1ae85d500c629e205dca0f016f00440ab40a78112025e008804a8113004400c4037844e00dc01d81450436022c2268007024a3b4c14b825f066201ac0348b7480f7090c3e38b74806f00ec0a2809d089a004400c81310ad615dc03f807b008a00da03dc131089a022c0a2856b0aee07fc03f803b013a00440ab801900f62a2499482630136094438685e91966012c539407b826211340a2856b0aee00ec04e808b00220064a678037809600440ab8a7714ea00dc53c85dd003901c65388a0f03ee29aa036c0ff25ed017e01280648023014c044807100be025c3bf8007028a1d6c2299011019a004430e926104c23fd403d814100c30954493401180e2029c808805f012e1dfc11381450eb6114c07a806d052e0044030824b004e09b40bd80cb059901860a2829700561dfc80880cd17aa01848b88213073e0e740b1828304aa03e2053c1450efe114c80880cd044e1d6c18e822901a2029c5ea94a504ed01b622990110efe089c3ad806c80bf1dfc11381450eb6114c037808b202208d401c805f01a60344136409780e21dfc11381450eb6114c085858b0ad61874044804701ea01bc036c06d01a2017a044c453046901c63ad8071044215dc0854071844e05142298287011a022401d9011046a00e40698071019d0226397808d1d1e1d6c229813324c101c64d1827680db0514081826309ce0a72033c1190019018611a85ff05a1017e0a28235019a040c5ea815d1fea04b43864059a02200147174057889a00148a687e91f9a0a1c34093570e5a183c97a849b0fc246dc89b8df4809f05140ae809d00464b5c0078105045e055413140378e1a251406d9137013500be1258172804f092c02b4005844e00060028001015500160138018800301b4013802f0002383c002858d290d000665581d9000225da013c053006e009c0234037828a094c009844f019a001401d806f00fe08cc02f80370156113c037807f0116004c01d8233028a094c066805f27c63cf400e809d0436097c027802521d609341028b0e809f00ec009823300de0514129844f019a01fc02f808b0436097c9f1809d1e7a00740328117040643ac5874037828a00ec04e821b0116008c05d92d6805f01b473b802f0012356a017c11d004f2ffc002c02f00da004c0a280370efe001401d809d0466068c013844f00de033403f801d0b3a017c0278059030243440bb405f889e187404b80f280b300dc002801300da00bc01d8233028a02740d1802700de00742ce80090156277c0db40279cfe39dc6ed8e0f0ac24aca002c02f006e01b40f38047000a39dc02c8009004d016612a85d50b3a1a3c0498b58800b079c02380051bb6002402f80aa800b004c002855f0ac209f473f40058946004c0a28005013a08cc0d192b31c1e382c26792df00a70024055400580560014023913b108e02aa01bc02f00da00dc2ce8053035e39dc6ed8257213a21ac413822c80a700bc01b8253062500de03681e7003a00dc227825300de377c73d8027021207647094037835e3a342be9415024a107401b93f3015500be02c805304a60184023802f0441018602c805304a600040c680ab00c2019c73d8e6d1c2613ec0b7814f0039019e0c680ab03ce00bc02fd165004d00be017803900bd01860c680ab050e01840178125026901860f38afb004d017e0a282530026113c066803b0116009408b802f024a086c04e80651e9e03bc134825f027a20ea02cc18d015601b40098cab032e326c02f8253050e44b465c91eb005e049402c405380020634055806d0026001c73f81af1cee383c0b780b704723a2a027c00b1cf100be012811700cd009e05580470e5e007427d8027008e0084055844f04a60514066872f003a13ec043827b005e4e1c41d82a30bee17c460c8047009e0954531404f808e0a0c03c87e50fba1fa47ec804f1dee0b7c3c88e6c809f0954023402f81722b3455c80270b1220ec56485f70be2297460c926115860a0c1c1807915321f941d9856d0fba00bca2e4027a25a39aa010c0ab0042004c0308e2c8043009c02382870042031c038844f009d0086013925901120082013c013008e45343f38f1f050e001c2af805318d603ac0448df500e2330c22781270c3a1cb4147802681d7) (ReplayFast.packedGroup 6 0xcc04d403f8076086c04f803e808b000c73b403d8006398a013c41d043e171410080a7000e12f43a080268073000400682210f6e006c6b2914d0fca219c0008003044200a489690e71cda007427d81d11d1a168408d4029805e0086003814500c1006e0008cb8802b2af45468001067e1754049400d8006002400680450046079c1e684ad0532008429685710036019c0558171002a037c56c815b03410056001802300120084055800d003648cc0228571002a001c1e684a31cc610740538201043e12f426085c512e9008600480ab002a002400680230072011c01e912d005200846e7403d80ae011a01cc0150012008c00680031baa48cc7318029004310740538210802b00740048023001a005427189b6802b2664006c02303ce00ec01e800d00420062006c003008a008c00a844f00de00e43b3804d22fe1634006800b1cf21d44930400d894600343a8877505023772026c0030046079c0de876722ca2fba01cc0ab25ea000c25680230072016c0268fa50219016e16d8ab08073000c1418015089e08d401c806f007a00ec0a281bd05ae0b6c52e80ef05c60a5a00ac157000612b40a2803b013a022c003802303ce0054a398755009629bc525809703790056001802303ce00540d0880b0096289a00ac0010006016c256814500760274011813f009629bc5078a7903e20c2c51388db11ba054c429884114d200543678a7b072e299a02dc145007602740458045000e008c0f3805b00060c4401181e7079a055c0258a0f00e207c43da8b21144d016e5ba80c0807f00ec10d829704be01ec032403d800600ec022802303ce0f3401f857103ae02bc0d0880b007a12b409b8a2d06b620340de4045805a000401180451d0601d402d803b042a02bc0d1800d000600040f3811280b7008c0228051001a00041108057a4a21f943ff87dd02ea128c04840518006000473d404580060004011804500a23a6400093ef04410146000822120e649446f887e90fc20a549d68fcd1be6014479789391bda07446e94051800218546f840458002088401186290172011483992510ac6133c5ee8c490fc21f9c99d84a11e3e1cb402b80511be61c4c30b81b111da023a02bc001089e0884930858d0371011600080030442008c6f28fd70fd2209c143804500de3bc474a40518002414c4048df2808b000400182211bca04646074023800a008c016c0090155009e0038571098217ba011c07d0046009c016802f00f9009e011807d008a01d40138114808b01f41438087003a01e43f288671e4e38ca011c07d079a008c028844f046a0106000806f050e051401d809d011600e402b8037008a30cc02d802500c6391c72080411c55018e0a28751188203d409680c9016203ea02dc0031b9233242568dc70ff6370202bc00324b202642bf875117fe0a02028ce330046505c04540378006002c71e4023815611440118085010500d60008e36805f459400e4027a29a1f943ee81d11df23892010c06f009d007e0018e788013002400c4011850e011a000c003000a00040a280110f16008401d809d03463eec013802f02ea007c03b402f802202aa013c011021a0a2c0004021802200040a680468023000400481568003000c0008037010a000c0138037002200bc107805700a200d401080ab129e011c1e8883c806b011c01a83d1004100d63bf8aa50f061e6c5538a9f006a11f454d4051800600443bf8399072a01447dc8ef301d2070418e8f4d012a0a7420440518efe00bc02885e880af1dfc02881450076027402b804b0132496202bc77f00ae016c5ea4057804a001c0a286ef00ae0186092806880b7051401d809d004a1dfc1cc839500b624bc2a181590006001c0a2806100d211f405a825a80c3000c34e86a70eb9016e00186d11f724dc2017c011005e000c3bf857f028a24bc02d86d11f7245c4779839907060c7c07481c104c648a4255402f828a1dfc0314011805e1dfc0a280610022018a030c02f028a1dfc0308063819a113c02540618006071c4058003095a28ac51681bd07a23322017c003095a1dfc0178399072a01842bf852d038e00344058b29145628ec5f8878d146d0186001877f00c206f466483d1125e28ac54f8fb903e62852030c003095a2adc54e8793155d00be001877f005e15fc02dc05b154e2a943c28a9e80b7016c569879f1581016e3c38793157d00be0018011038e202c51d8a2b0f0e28e2013c037028a1dfc1c6802f004e0e1c1c7835906ae016c03180610101021614f80188103000c256877f0afe2c446a4823f269233240628dc480c7000c3bf803700b605140178359071e0e340e38b4100c600fc40540638efe00dc0a28027071e00bc1ac835700b6018602f8061008d016e02d803508a20146028804a80b7000c0a2802f06ae0e3c1c3838d0afe2f3c0668f4d08a203a4055823f1baa38b40b88b2880af1c341af835d00c9010e00180bd00d2202a01bc043006e29f2021c1450efe010c01a80cc808729dc001844f008629ac3d1879d14f2028453d4043800a090453c8a6d0f4211f45384035828a00d4021824c80a3051422780350086496201bca770f061e243c88a7b14f203c453540118006004c08f4003806e0044113800700c6058c02b808d00b601440cf819d031602ac03b87e50fba1ffc0408e8d1972377c70980b7052a)))) (q (q (ReplayFast.packedGroup 5 0x2e001800a810f00041104085800606f2041c1450435020600381fa80f7001c5ed4079801a4e5a039c003129d01c600681fc80db000c64b4069801a29aa033c0030239019600180011ad9018e00080031d3501860018e3a80bf000c0c8405b8002377a02bc0011d1d015600682e4809b003416f4045801a0b9a01fc001000639c201cc145013900ce0008d648057001401a4011806600440018e63023a45343f488350056074427b402b800622da008c0230066011c0088255001a05140028047229a1f9401c87e91fb20b7c15187e7103e1f7401f81a3014600ac02a403f801a0014712817503fa07e42b180ad1cca240c1078e0480730034023914d0fd23f6416f82a30fce207c03a81ed0346266400e841d03a209e49998114804703640118033880e44b401840239cd2008c0a58032804f001c2608073004d00ce0d780d9000a011474580c31c65008e4cc80d8802b00940948150801f1a2c00e400d8066003c0498047001a008c0f383cd00be013400a806300b500560008033001e024c1e6804705a2039c12a8039001a02fc00a8057067e17740918a5b0db21efa00ac033001e024c023800d0f6e00fc0198047001e09540498023079e00e400680bf0c521d4413e8a610f5e1b2c0a18a630faa1c4447a808e801f00040198039001a02fc2ea801500c21d44032805b067e015c380800e80cb00cc00a805f009a011c006802303ce0f34031c30d072620340f481f10cba01b407b400f828a13ec01c8c4104f60f340648087089e008c02382d1001a001c0f387030b1217e407a864925ee06a407b81f103d6203432e80e3001d016e02d8046802b00042ea8023006600e400680bf03ce03bc0548703061a0d6c032833f142607dc0f881eb002a085c0318a4080cb00cc07780a906b600341868023007202fc0f38a1d03ee07c40f58015146e2924031c5710306026a030c033008e00343db803e80bf011c16b82db14b901367548046807f055c0258ea880670034019802100de0494379944c8067051401d809d04360034012808b0072008c0f3803f00c2060c026806500660352026c1450076027410d808b01de097c0268160807f022c0038145061a00fc031805f01de0582031c1450076027410d808b01ae00ce622824300660a5a030c00300c2051401d809d04360034012808b0f6e00e4003802303ce0f349b8812b007e3114620804b073500fe012803b0f8e0ee401f4061801a00940a2869d061e0184059818301ba05440724061801a0c3c01c874d0d3e051401d809d004a1edc01181e7079a0a4c1ce804b020a3104131405b949e0b745494057808e297c16e8ac8809b) (ReplayFast.packedGroup 4 0xe0018019000201bc00e93bd010d006600c80328007000c015401b8096055c0344003803e004400d8075000a014402d800320e6056c046401b8002021c00d8028803f068c00840178546003a009c00d010500460068038801f0004045400d807600060188047002218a4007801f03a2006400080ab052a38d4006803480030044314801f003210740099415001e101c0468005002e004405580490001003e008800f103a1f8c811862901b1003e00f800f0022009c81187e91fb201e2013c2c50155007e0088629003e0362007c01700221a2c340800f02ea007420e81d10522358a007c00f03a2005c0088681004e3a042b1807103460722013c0110d02074402b841d043e171410081f5004d003e0078010802f010c0558047002e007e00880590039005e0338017013200f200bc0110c52055c0e8803f008602ac00f800d80221a0420e821f0b8a08048118ec10fd216347ec804500aa093c151801703da01ec1de800c807f010c04c8011010e00fc03281d10462018a04cc4070063004444080308087004431480188047093c026401180460044029400d801a2a82003c007028a010a02cc00d00b100060008148812f05140584095828a03d2001c0010006044a049c00701c102460a280dc811f000c664408d80023a0a044c1450445)) (q (ReplayFast.packedGroup 3 0x64016810f22c100460488007800600440008009003200b40138125282a51ec05e80070042004c0428029021e2f9a009c029002600440018017001200040168027024a5054a3d800700ee1fa47ec8c45004601aa013c01d005216740134029851600b2013c02d000a01cc8b04019801a000c000806f1882094c027805d004e019c00f801904fa157c0ba92511f0201c2013c00100de00ba00cc0010006113c11a806f00fe094c13e8053003200dc02f822f0112000402040198006094c03e80010026003c006800300a6113c11a806f00fe094c620827d050e30cc6e18c6b004a025c02083e701261ecc11e883b0129) (q (ReplayFast.packedGroup 2 0x1c036800300be023c4a680608007003c008802d00120064001945701020f9c00d40078002001c00680250f8e0ee400ac0070022003400080250166005495080fa8027005c00f802d000200a400980770fce207c3f48fd90042013402a807112ba157c00e8125090d008600c8005267a38ca009c01902ae) (ReplayFast.packedGroup 1 0x2d000a004c0b1800102ea000c6358014800700b400c800518ea004a000c0010032001400981630016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33211 : (runProg 6 (evenMask 217) (s33211,get4 s33211 0) p33211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h36 h38 h44 h72 h82 h85 h94 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s33211 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z803 u8 8),(R Z4716 u120 120),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6030,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2694 u120 120),Z7339,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3668,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6466 u44 44) u108 108),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z2863,(R (R Z7825 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3978 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5043 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,Z6820,Z2345,Z2345⟩,Z3089⟩,⟨⟨Z702,Z4256,Z702,Z702⟩,⟨(R u94 Z1534 94),(R (R Z5713 u36 36) u120 120),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u57 Z2490 57),Z7048,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z878 u82 82) u85 85),(R (R Z4750 u8 8) u72 72),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1854,Z6106,Z1854,Z1854⟩,⟨(R u101 Z2734 101),Z7429,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z350 u72 72),Z3754,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z4855 u8 8) u72 72) u120 120),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u34 Z2134 34),(R (R Z6639 u44 44) u108 108),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2932 121),Z7850,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4012 u8 8) u36 36) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1382 91),Z5101,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2376,(R (R Z6894 u44 44) u108 108),Z2376,Z2376⟩,(R u121 Z3137 121)⟩,⟨⟨Z719,(R Z4356 u120 120),Z719,Z719⟩,⟨(R u94 Z1550 94),(R Z5774 u36 36),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z7116,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z971 91),(R (R Z4771 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),Z6217,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2784,Z7485,Z2784,Z2784⟩⟩,⟨⟨Z462,Z3816,Z462,Z462⟩,⟨(R Z1196 u85 85),(R (R Z4888 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2214,Z6664,Z2214,Z2214⟩,(R u57 Z2948 57)⟩,⟨⟨Z621,Z4052,Z621,Z621⟩,⟨(R u27 Z1399 27),Z5184,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2411,Z6930,Z2411,Z2411⟩,(R u94 Z3188 94)⟩,⟨⟨Z753,(R Z4500 u120 120),Z753,Z753⟩,⟨(R u91 Z1590 91),(R Z5848 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2626,Z7193,Z2626,Z2626⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z183,Z3620,Z183,Z183⟩,⟨Z1021,(R (R Z4797 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u37 Z1972 37),Z6285,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2824,Z7683,Z2824,Z2824⟩⟩,⟨⟨Z501,Z3861,Z501,Z501⟩,⟨Z1223,Z4947,Z1223,Z1223⟩,⟨(R u101 Z2304 101),Z6732,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z670,Z4160,Z670,Z670⟩,⟨Z1446,(R Z5408 u120 120),Z1446,Z1446⟩,⟨Z2438,(R (R Z7019 u44 44) u108 108),Z2438,Z2438⟩,Z3219⟩,⟨⟨Z774,Z4632,Z774,Z774⟩,⟨Z1642,(R (R Z5926 u44 44) u108 108),Z1642,Z1642⟩,⟨Z2656,Z7279,Z2656,Z2656⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,(R (R Z4733 u8 8) u72 72),Z810,Z810⟩,⟨(R (R Z1786 u33 33) u36 36),Z6068,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2698 u120 120),(R (R Z7377 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z300,Z3716,Z300,Z300⟩,⟨(R u21 Z1099 21),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R Z6573 u44 44) u108 108),(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨Z2870,(R (R Z7829 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3988 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1307,(R Z5052 u120 120),Z1307,Z1307⟩,⟨(R Z2353 u38 38),(R (R Z6863 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨Z706,(R Z4300 u120 120),Z706,Z706⟩,⟨(R u94 Z1538 94),Z5723,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u121 Z2529 121),Z7067,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3269⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3496,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 Z901 18),(R (R Z4755 u8 8) u72 72),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u37 Z1880 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,Z7458,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z411 1),Z3764,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1152 21),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2162,(R (R Z6643 u44 44) u108 108),Z2162,Z2162⟩,(R u121 Z2936 121)⟩,⟨⟨Z593,(R (R Z4022 u8 8) u72 72),Z593,Z593⟩,⟨(R u91 Z1387 91),Z5139,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2380,(R (R Z6910 u44 44) u108 108),Z2380,Z2380⟩,(R u121 Z3144 121)⟩,⟨⟨Z728,Z4366,Z728,Z728⟩,⟨(R u27 Z1554 27),(R (R Z5783 u36 36) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2588 u98 98),(R (R Z7154 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),(R (R Z4781 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),Z6231,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2800 u120 120),(R (R Z7653 u44 44) u108 108),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z475,Z3824,Z475,Z475⟩,⟨(R Z1200 u85 85),(R (R (R Z4898 u8 8) u72 72) u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2221 u108 108),Z6676,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z640 u5 5),Z4088,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1403 27),(R Z5212 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2416,Z6940,Z2416,Z2416⟩,Z3195⟩,⟨⟨Z758,Z4536,Z758,Z758⟩,⟨(R u91 Z1597 91),Z5852,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,Z7200,Z2639,Z2639⟩,Z3319⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3637,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1034,(R (R Z4801 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z6323 u44 44) u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2845,(R (R Z7779 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,⟨Z1228,Z4965,Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z6744,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z675,Z4178,Z675,Z675⟩,⟨(R u21 Z1467 21),(R Z5414 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2460 u40 40) u44 44),Z7024,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,Z3239⟩,⟨⟨Z780,(R Z4660 u120 120),Z780,Z780⟩,⟨(R u94 Z1646 94),Z5964,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2665,Z7287,Z2665,Z2665⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3445,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z819,(R (R Z4737 u8 8) u72 72),Z819,Z819⟩,⟨Z1799,(R (R Z6076 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u37 Z2706 37),(R (R Z7381 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3742,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u18 Z1107 18),(R (R Z4833 u8 8) u72 72),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u121 Z2096 121),Z6585,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2880 u40 40),Z7837,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z565,(R (R Z3996 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1357 u82 82),(R Z5084 u120 120),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2358,(R (R Z6867 u44 44) u108 108),Z2358,Z2358⟩,(R u57 Z3106 57)⟩,⟨⟨Z710,Z4320,Z710,Z710⟩,⟨(R u94 Z1542 94),Z5736,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u34 Z2547 34),Z7077,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 (R Z909 u2 2) 18),(R (R Z4762 u8 8) u72 72),(R u18 (R Z909 u2 2) 18),(R u18 (R Z909 u2 2) 18)⟩,⟨(R u101 Z1890 101),Z6176,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2766,(R (R Z7470 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z434 65),Z3789,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1180,(R (R (R Z4872 u8 8) u72 72) u120 120),Z1180,Z1180⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6648 u44 44) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z605,(R (R Z4032 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1391 91),(R Z5161 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2388,Z6916,Z2388,Z2388⟩,Z3169⟩,⟨⟨Z733,Z4428,Z733,Z733⟩,⟨(R u27 Z1565 27),(R Z5803 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7159,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3297⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3579,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 Z992 18),(R (R Z4788 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6265 u44 44) u108 108),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2804,(R (R Z7669 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R Z484 u2 2),Z3830,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1206,(R (R Z4902 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z2281 37),Z6696,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z645,Z4124,Z645,Z645⟩,⟨(R u91 Z1423 91),Z5367,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z6979,Z2427,Z2427⟩,(R u94 Z3199 94)⟩,⟨⟨Z763,Z4544,Z763,Z763⟩,⟨Z1626,(R Z5863 u120 120),Z1626,Z1626⟩,⟨Z2645,Z7259,Z2645,Z2645⟩,Z3327⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3644,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1039 u82 82),(R (R Z4806 u8 8) u72 72),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1996 101),Z6333,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2853 u120 120),Z7786,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨(R (R Z1250 u72 72) u120 120),Z4990,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u101 Z2322 101),Z6749,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z682,Z4194,Z682,Z682⟩,⟨(R Z1499 u85 85),(R Z5467 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u104 Z2469 104),Z7031,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3251⟩,⟨⟨Z789,(R Z4680 u120 120),Z789,Z789⟩,⟨Z1650,Z5981,Z1650,Z1650⟩,⟨Z2676,Z7291,Z2676,Z2676⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z826,(R (R Z4745 u8 8) u72 72),Z826,Z826⟩,⟨Z1814,Z6086,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7386,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z346,Z3747,Z346,Z346⟩,⟨(R u94 Z1135 94),(R (R (R Z4845 u8 8) u72 72) u120 120),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2112,(R (R Z6634 u44 44) u108 108),Z2112,Z2112⟩,⟨(R u57 Z2915 57),Z7841,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z576,(R (R Z4004 u8 8) u72 72),Z576,Z576⟩,⟨(R u91 Z1378 91),Z5091,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2368,Z6879,Z2368,Z2368⟩,(R u57 Z3118 57)⟩,⟨⟨(R u94 Z714 94),Z4338,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1546 94),(R Z5749 u120 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u18 Z2554 18),(R (R Z7111 u44 44) u108 108),(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z954 27),(R (R Z4766 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1894 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2776 u38 38),Z7475,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1184,(R (R (R Z4879 u8 8) u72 72) u120 120),Z1184,Z1184⟩,⟨Z2188,(R (R Z6652 u44 44) u108 108),Z2188,Z2188⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z615 u108 108),(R (R Z4042 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1395 27),Z5176,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2395,(R (R Z6925 u44 44) u108 108),Z2395,Z2395⟩,(R Z3180 u30 30)⟩,⟨⟨Z747,(R Z4456 u120 120),Z747,Z747⟩,⟨(R u27 Z1572 27),(R Z5813 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2616,Z7176,Z2616,Z2616⟩,Z3306⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3614,(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u18 Z1005 18),(R (R Z4793 u8 8) u72 72),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨Z1958,Z6274,Z1958,Z1958⟩,⟨Z2811,Z7678,Z2811,Z2811⟩⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,⟨Z1214,Z4912,Z1214,Z1214⟩,⟨(R u37 Z2290 37),Z6728,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z665,Z4140,Z665,Z665⟩,⟨(R u91 Z1427 91),(R Z5404 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z7008,Z2432,Z2432⟩,(R u94 Z3203 94)⟩,⟨⟨Z770,Z4592,Z770,Z770⟩,⟨(R u94 Z1635 94),Z5890,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2649,(R (R Z7274 u44 44) u108 108),Z2649,Z2649⟩,Z3351⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3661,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4810 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z2000 101),Z6346,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2857 u120 120),(R (R Z7821 u44 44) u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3881,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1254,Z5023,Z1254,Z1254⟩,⟨Z2335,Z6760,Z2335,Z2335⟩,(R Z3073 u44 44)⟩,⟨⟨Z698,Z4210,Z698,Z698⟩,⟨(R u94 Z1530 94),Z5475,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u104 Z2476 104),Z7037,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3260⟩,⟨⟨(R Z798 u8 8),(R Z4696 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6005,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2687,Z7305,Z2687,Z2687⟩,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3420,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z804,(R Z4720 u120 120),Z804,Z804⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),Z6038,(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2695 u120 120),Z7340,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3670,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1095,(R (R Z4817 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R Z6468 u44 44) u108 108),(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨Z2864,(R (R Z7826 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3980 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5047 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2348,(R (R Z6822 u44 44) u108 108),Z2348,Z2348⟩,Z3096⟩,⟨⟨(R u94 Z703 94),Z4264,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1535 94),(R Z5714 u36 36),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u57 Z2493 57),Z7056,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3266⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z894 18),(R (R Z4751 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u104 Z1863 104),(R (R Z6141 u44 44) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u101 Z2738 101),Z7431,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z352,Z3756,Z352,Z352⟩,⟨Z1148,(R (R Z4856 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u34 Z2135 34),(R (R Z6640 u44 44) u108 108),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z589 u44 44),(R (R Z4014 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1383 91),Z5106,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2377,Z6901,Z2377,Z2377⟩,(R u121 Z3138 121)⟩,⟨⟨Z724,Z4358,Z724,Z724⟩,⟨(R u94 Z1551 94),(R (R Z5775 u36 36) u120 120),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u34 (R u18 Z2561 18) 34),(R (R Z7138 u44 44) u108 108),(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z973 91),(R (R Z4773 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),Z6218,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2786,Z7486,Z2786,Z2786⟩⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,⟨(R Z1197 u85 85),(R (R (R Z4890 u8 8) u72 72) u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2217 u108 108),Z6665,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z624,Z4054,Z624,Z624⟩,⟨(R u27 Z1400 27),(R Z5187 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2412,Z6931,Z2412,Z2412⟩,Z3192⟩,⟨⟨Z754,Z4512,Z754,Z754⟩,⟨(R u91 Z1591 91),(R Z5849 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2627,(R (R Z7195 u44 44) u108 108),Z2627,Z2627⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨Z187,Z3632,Z187,Z187⟩,⟨Z1022,(R (R Z4798 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u37 Z1973 37),Z6313,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2827,(R (R Z7776 u44 44) u108 108),Z2827,Z2827⟩⟩,⟨⟨Z503,Z3862,Z503,Z503⟩,⟨(R Z1224 u8 8),(R Z4948 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2307 101),(R (R Z6741 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨Z2439,(R (R Z7020 u44 44) u108 108),Z2439,Z2439⟩,Z3233⟩,⟨⟨Z775,(R Z4636 u120 120),Z775,Z775⟩,⟨(R u94 Z1643 94),Z5930,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2658,Z7280,Z2658,Z2658⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z813,(R (R Z4734 u8 8) u72 72),Z813,Z813⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6073 u44 44) u108 108),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2699 u120 120),(R (R Z7378 u44 44) u108 108),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z319,Z3718,Z319,Z319⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4829 u8 8) u72 72),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u57 Z2067 57),(R (R Z6574 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2872,(R (R Z7830 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3990 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1330 u30 30),Z5073,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2354 u38 38),(R (R Z6864 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u94 Z707 94),Z4304,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1539 94),Z5724,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2532 121),Z7070,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3270⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R (R Z4757 u8 8) u72 72),(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R u37 Z1885 37),Z6145,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,Z7460,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z417 1),Z3784,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1154,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1154,Z1154⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6644 u44 44) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨Z596,(R (R Z4024 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1388 91),(R Z5148 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2381,Z6911,Z2381,Z2381⟩,Z3155⟩,⟨⟨Z729,Z4400,Z729,Z729⟩,⟨(R u27 Z1558 27),(R (R Z5785 u36 36) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2589 u82 82),(R (R Z7155 u44 44) u108 108),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z982 91),(R (R Z4784 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1904 101),Z6233,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2801 u120 120),Z7654,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z478,Z3825,Z478,Z478⟩,⟨Z1201,(R (R (R Z4899 u8 8) u72 72) u120 120),Z1201,Z1201⟩,⟨Z2222,Z6690,Z2222,Z2222⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z642 u5 5),Z4104,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1404 27),Z5217,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z6942,Z2418,Z2418⟩,Z3196⟩,⟨⟨Z759,(R Z4538 u120 120),Z759,Z759⟩,⟨(R u91 Z1598 91),(R Z5853 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2641,(R (R Z7231 u44 44) u108 108),Z2641,Z2641⟩,Z3321⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3639,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1036 u82 82),(R (R Z4802 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R Z6324 u44 44) u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2847,(R (R Z7780 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨Z1229,Z4980,Z1229,Z1229⟩,⟨(R u101 Z2316 101),Z6746,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z676,Z4180,Z676,Z676⟩,⟨(R Z1470 u30 30),Z5431,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2463 104),Z7025,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3245⟩,⟨⟨Z783,Z4662,Z783,Z783⟩,⟨(R u94 Z1647 94),Z5965,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2670 u36 36),Z7288,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3446,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z822,(R (R Z4738 u8 8) u72 72),Z822,Z822⟩,⟨Z1811,Z6078,Z1811,Z1811⟩,⟨(R u37 Z2708 37),(R (R Z7382 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3743,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u18 Z1108 18),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u121 Z2100 121),(R (R Z6629 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2881,Z7838,Z2881,Z2881⟩⟩,⟨⟨Z566,(R (R Z3998 u8 8) u72 72),Z566,Z566⟩,⟨(R u27 Z1365 27),Z5085,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2359,(R (R Z6868 u44 44) u108 108),Z2359,Z2359⟩,(R u57 Z3110 57)⟩,⟨⟨(R u94 Z711 94),Z4322,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1543 94),Z5737,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u18 Z2548 18),Z7078,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3521,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,(R (R Z4763 u8 8) u72 72),Z936,Z936⟩,⟨(R u101 Z1891 101),Z6185,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2768,(R (R Z7471 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),Z3792,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1181,(R (R Z4873 u8 8) u72 72),Z1181,Z1181⟩,⟨(R Z2168 u98 98),(R (R Z6649 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2941 121)⟩,⟨⟨Z608,(R (R (R Z4036 u8 8) u72 72) u120 120),Z608,Z608⟩,⟨(R u91 Z1392 91),Z5162,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2389,Z6917,Z2389,Z2389⟩,Z3170⟩,⟨⟨Z734,Z4436,Z734,Z734⟩,⟨(R u27 Z1566 27),Z5805,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2593 u82 82) u98 98),Z7161,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3300⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3589,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z995,(R (R (R Z4789 u8 8) u36 36) u72 72),Z995,Z995⟩,⟨(R u101 Z1939 101),(R (R Z6266 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2805 u120 120),(R (R Z7670 u44 44) u108 108),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z485 u2 2),Z3833,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1208,(R (R Z4903 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u37 Z2284 37),Z6697,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z647,Z4128,Z647,Z647⟩,⟨(R u91 Z1424 91),(R Z5376 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R (R Z7002 u44 44) u108 108),Z2429,Z2429⟩,(R u94 Z3200 94)⟩,⟨⟨Z764,Z4548,Z764,Z764⟩,⟨(R Z1628 u30 30),(R Z5869 u120 120),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2646,Z7264,Z2646,Z2646⟩,Z3337⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3645,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1041 u82 82),(R (R Z4807 u8 8) u72 72),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1997 101),Z6337,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2854 u120 120),(R (R Z7818 u44 44) u108 108),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3876,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5003,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2325,(R (R Z6757 u44 44) u108 108),Z2325,Z2325⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z684,Z4198,Z684,Z684⟩,⟨(R u94 Z1527 94),(R (R Z5469 u36 36) u120 120),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u104 Z2470 104),Z7032,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3257⟩,⟨⟨Z790,Z4684,Z790,Z790⟩,⟨Z1651,(R (R Z6001 u44 44) u108 108),Z1651,Z1651⟩,⟨Z2677,Z7292,Z2677,Z2677⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3469,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z827 u72 72),(R (R (R Z4747 u8 8) u72 72) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1817,Z6088,Z1817,Z1817⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7394,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z347 u72 72),Z3749,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u94 Z1136 94),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2117,(R (R Z6636 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2929 57),Z7842,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z577,(R (R Z4006 u8 8) u72 72),Z577,Z577⟩,⟨(R u91 Z1379 91),Z5093,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2369,Z6880,Z2369,Z2369⟩,(R u57 Z3123 57)⟩,⟨⟨Z715,Z4342,Z715,Z715⟩,⟨(R u94 Z1547 94),Z5750,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u34 Z2555 34),Z7113,(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z964 91),(R (R Z4767 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1895 101),(R (R Z6207 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2777 u38 38),Z7476,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1193,(R (R (R Z4885 u8 8) u72 72) u120 120),Z1193,Z1193⟩,⟨(R Z2193 u44 44),Z6657,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z616 u108 108),(R (R Z4044 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1396 27),Z5177,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,(R Z3181 u30 30)⟩,⟨⟨Z749,Z4460,Z749,Z749⟩,⟨(R u91 Z1584 91),Z5816,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2618,(R (R Z7181 u44 44) u108 108),Z2618,Z2618⟩,Z3309⟩⟩,⟨⟨⟨Z175,Z3615,Z175,Z175⟩,⟨Z1006,(R (R Z4794 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1969 37),Z6277,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z7679,Z2813,Z2813⟩⟩,⟨⟨Z497,Z3858,Z497,Z497⟩,⟨Z1216,Z4920,Z1216,Z1216⟩,⟨(R u37 Z2291 37),Z6729,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z666,Z4146,Z666,Z666⟩,⟨(R u91 Z1428 91),Z5405,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,(R (R Z7016 u44 44) u108 108),Z2433,Z2433⟩,(R u94 Z3204 94)⟩,⟨⟨Z771,Z4604,Z771,Z771⟩,⟨(R u94 Z1636 94),Z5894,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2651,(R (R Z7275 u44 44) u108 108),Z2651,Z2651⟩,Z3352⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3663,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z4811 u8 8) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u104 Z2042 104),Z6348,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2858,(R (R Z7822 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z534,Z3883,Z534,Z534⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5025 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2336,(R (R Z6772 u44 44) u108 108),Z2336,Z2336⟩,Z3074⟩,⟨⟨Z699,Z4220,Z699,Z699⟩,⟨(R u94 Z1531 94),(R Z5477 u120 120),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2477,Z7038,Z2477,Z2477⟩,Z3262⟩,⟨⟨(R Z799 u8 8),Z4700,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6009,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2688,Z7334,Z2688,Z2688⟩,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3425,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,Z4724,Z807,Z807⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z6040,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R Z2696 u120 120),(R (R Z7363 u44 44) u108 108),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3708,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),Z6469,(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨Z2866,(R (R Z7827 u44 44) u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3982 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5048,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2350 u38 38),Z6823,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨Z704,Z4292,Z704,Z704⟩,⟨(R u94 Z1536 94),(R Z5716 u36 36),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2516 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z896 18),(R (R Z4752 u8 8) u72 72),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6142 u44 44) u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2740 101),(R (R Z7454 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z3757,Z406,Z406⟩,⟨(R u21 Z1149 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2140 u44 44),(R (R Z6641 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z591 u44 44),(R (R Z4016 u8 8) u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1384 91),Z5115,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2378,Z6902,Z2378,Z2378⟩,(R u121 Z3142 121)⟩,⟨⟨Z726,Z4362,Z726,Z726⟩,⟨(R u94 Z1552 94),(R Z5776 u36 36),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2568,(R (R Z7152 u44 44) u108 108),Z2568,Z2568⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),(R (R Z4778 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),Z6220,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2788,Z7487,Z2788,Z2788⟩⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,⟨(R Z1198 u85 85),(R (R Z4891 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2219 u108 108),Z6673,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z630,Z4062,Z630,Z630⟩,⟨(R u27 Z1401 27),(R Z5189 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,Z6934,Z2414,Z2414⟩,(R u94 Z3193 94)⟩,⟨⟨Z755,Z4526,Z755,Z755⟩,⟨(R u91 Z1592 91),Z5850,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2630,Z7196,Z2630,Z2630⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3633,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1032,(R (R Z4799 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1974 37),(R (R Z6321 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2829,(R (R Z7777 u44 44) u108 108),Z2829,Z2829⟩⟩,⟨⟨Z506,Z3863,Z506,Z506⟩,⟨(R Z1225 u8 8),Z4951,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2310 101),Z6742,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z2998⟩,⟨⟨Z672,(R Z4174 u120 120),Z672,Z672⟩,⟨(R u21 Z1461 21),(R Z5412 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2445,(R (R Z7021 u44 44) u108 108),Z2445,Z2445⟩,Z3234⟩,⟨⟨Z776,Z4652,Z776,Z776⟩,⟨(R u94 Z1644 94),Z5938,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2660,Z7282,Z2660,Z2660⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z815,(R (R Z4735 u8 8) u72 72),Z815,Z815⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6074 u44 44) u108 108),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2700,(R (R Z7379 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3721,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z4831 u8 8) u72 72),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u57 Z2074 57),(R (R Z6576 u44 44) u108 108),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2874,(R (R Z7831 u44 44) u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3992 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1345 94),Z5079,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2355 u38 38),(R (R Z6865 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3103 u108 108)⟩,⟨⟨Z708,Z4308,Z708,Z708⟩,⟨(R u94 Z1540 94),(R Z5734 u120 120),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2541,(R (R Z7075 u44 44) u108 108),Z2541,Z2541⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 (R (R Z906 u2 2) u17 17) 18),(R (R Z4759 u8 8) u72 72),(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6146,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2760,(R (R Z7468 u44 44) u108 108),Z2760,Z2760⟩⟩,⟨⟨(R u1 Z424 1),Z3786,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1158,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1158,Z1158⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6645 u44 44) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z602,(R (R Z4026 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1389 91),Z5159,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2382,Z6913,Z2382,Z2382⟩,Z3158⟩,⟨⟨Z731,Z4402,Z731,Z731⟩,⟨(R u27 Z1559 27),(R Z5787 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z7156 u44 44) u108 108),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3294⟩⟩,⟨⟨⟨Z139,Z3577,Z139,Z139⟩,⟨Z985,(R (R Z4785 u8 8) u72 72),Z985,Z985⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6245,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2802 u120 120),(R (R Z7667 u44 44) u108 108),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z480 u2 2),Z3828,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1202,(R (R (R Z4900 u8 8) u72 72) u120 120),Z1202,Z1202⟩,⟨Z2276,Z6693,Z2276,Z2276⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z643 u5 5),(R Z4108 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1421 91),Z5321,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,(R (R Z6975 u44 44) u108 108),Z2420,Z2420⟩,(R u94 Z3197 94)⟩,⟨⟨Z760,(R Z4540 u120 120),Z760,Z760⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨Z2642,Z7232,Z2642,Z2642⟩,Z3322⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3641,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1037 u82 82),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6325,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2850,(R (R Z7781 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z510,Z3873,Z510,Z510⟩,⟨Z1232,Z4986,Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z6747,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z678,Z4182,Z678,Z678⟩,⟨(R u94 Z1476 94),(R Z5454 u36 36),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2464,Z7026,Z2464,Z2464⟩,Z3246⟩,⟨⟨Z784,Z4668,Z784,Z784⟩,⟨(R u94 Z1648 94),Z5968,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R Z2671 u36 36),Z7289,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3449,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z824 u72 72),(R (R Z4740 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1812,Z6082,Z1812,Z1812⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7384,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z326 u5 5),Z3745,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1111,(R (R Z4835 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u121 Z2102 121),(R (R Z6630 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2884 u40 40),Z7839,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z567,(R (R Z4000 u8 8) u72 72),Z567,Z567⟩,⟨(R u27 Z1371 27),Z5089,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2361,Z6872,Z2361,Z2361⟩,(R u57 Z3111 57)⟩,⟨⟨Z712,Z4326,Z712,Z712⟩,⟨(R u94 Z1544 94),(R Z5747 u120 120),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z7079,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z941 27),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),Z6197,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2771,(R (R Z7472 u44 44) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),Z3794,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1182,(R (R Z4874 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6650 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z613 u108 108),(R (R Z4038 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1393 91),Z5172,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z6920,Z2392,Z2392⟩,Z3172⟩,⟨⟨Z738,Z4448,Z738,Z738⟩,⟨(R u27 Z1570 27),(R Z5807 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,Z7169,Z2594,Z2594⟩,Z3302⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3591,(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u18 Z1001 18),(R (R Z4790 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1940 101),(R (R Z6268 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2806,(R (R Z7671 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,⟨Z1210,Z4904,Z1210,Z1210⟩,⟨(R u37 Z2285 37),(R (R Z6724 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z648,Z4130,Z648,Z648⟩,⟨(R u91 Z1425 91),Z5397,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z7003,Z2430,Z2430⟩,Z3201⟩,⟨⟨Z765,(R (R Z4576 u36 36) u120 120),Z765,Z765⟩,⟨(R Z1629 u30 30),(R Z5870 u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2647,(R (R Z7272 u44 44) u108 108),Z2647,Z2647⟩,Z3339⟩⟩,⟨⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R u21 Z1044 21),(R (R Z4808 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1998 101),Z6339,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2855 u120 120),(R (R Z7819 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3879,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5008 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2329,Z6758,Z2329,Z2329⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z686,Z4204,Z686,Z686⟩,⟨(R u94 Z1528 94),(R Z5470 u36 36),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2471,Z7033,Z2471,Z2471⟩,Z3258⟩,⟨⟨Z793,Z4688,Z793,Z793⟩,⟨Z1652,(R (R Z6002 u44 44) u108 108),Z1652,Z1652⟩,⟨Z2681,(R (R Z7300 u44 44) u108 108),Z2681,Z2681⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z828 u72 72),(R (R Z4748 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u104 Z1850 104),Z6094,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u101 Z2729 101),(R (R Z7427 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z348 u72 72),Z3750,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1137,(R (R Z4850 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u34 Z2122 34),(R (R Z6637 u44 44) u108 108),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2930 121),Z7843,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z582,(R (R Z4008 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1380 91),Z5097,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2371,Z6882,Z2371,Z2371⟩,(R u121 Z3132 121)⟩,⟨⟨(R u94 Z716 94),Z4348,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1548 94),(R Z5755 u36 36),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z7114,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z967 91),(R (R Z4768 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),(R (R Z6208 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2778 u38 38),Z7477,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,⟨Z1194,(R (R Z4886 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2207,Z6660,Z2207,Z2207⟩,Z2946⟩,⟨⟨(R Z617 u108 108),(R (R Z4046 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1397 27),Z5181,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2406,Z6927,Z2406,Z2406⟩,Z3186⟩,⟨⟨Z751,Z4464,Z751,Z751⟩,⟨(R u91 Z1585 91),Z5841,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2621,Z7182,Z2621,Z2621⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z177,Z3616,Z177,Z177⟩,⟨Z1008,(R (R (R Z4795 u8 8) u72 72) u120 120),Z1008,Z1008⟩,⟨(R u37 Z1970 37),Z6278,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z7680,Z2815,Z2815⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨Z1219,Z4928,Z1219,Z1219⟩,⟨(R u37 Z2294 37),Z6730,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z668,Z4154,Z668,Z668⟩,⟨(R u91 Z1429 91),Z5406,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R (R Z7017 u44 44) u108 108),Z2434,Z2434⟩,Z3205⟩,⟨⟨Z772,(R Z4608 u120 120),Z772,Z772⟩,⟨Z1640,Z5906,Z1640,Z1640⟩,⟨Z2652,(R (R Z7276 u44 44) u108 108),Z2652,Z2652⟩,Z3353⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3665,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4812 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u104 Z2048 104),Z6457,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨Z2860,(R (R Z7823 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z541 91),Z3884,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5026,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,Z6778,Z2341,Z2341⟩,(R Z3075 u44 44)⟩,⟨⟨(R u94 Z700 94),(R Z4238 u120 120),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1532 94),(R Z5555 u120 120),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u104 Z2481 104),Z7041,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3263⟩,⟨⟨(R Z801 u8 8),(R Z4710 u120 120),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6016,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2689,(R (R Z7336 u44 44) u108 108),Z2689,Z2689⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z809,Z4732,Z809,Z809⟩,⟨Z1765,Z6066,Z1765,Z1765⟩,⟨Z2697,Z7365,Z2697,Z2697⟩⟩,⟨⟨Z298,Z3713,Z298,Z298⟩,⟨(R u21 Z1098 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z6477,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨Z2868,(R (R Z7828 u44 44) u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3984 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5051 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z6849 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3100⟩,⟨⟨(R u94 Z705 94),Z4296,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1537 94),(R Z5721 u120 120),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2525 121),Z7063,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z898 18),(R (R Z4753 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1879 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),Z7455,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1151 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2150,(R (R Z6642 u44 44) u108 108),Z2150,Z2150⟩,(R u121 Z2935 121)⟩,⟨⟨Z592,(R (R Z4020 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1385 91),Z5116,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2379,Z6905,Z2379,Z2379⟩,(R u121 Z3143 121)⟩,⟨⟨Z727,Z4364,Z727,Z727⟩,⟨Z1553,(R Z5782 u36 36),Z1553,Z1553⟩,⟨Z2578,(R (R Z7153 u44 44) u108 108),Z2578,Z2578⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1902 101),Z6225,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2797,Z7488,Z2797,Z2797⟩⟩,⟨⟨Z472,Z3823,Z472,Z472⟩,⟨Z1199,(R (R (R Z4894 u8 8) u72 72) u120 120),Z1199,Z1199⟩,⟨(R Z2220 u108 108),Z6674,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z639 u5 5),Z4072,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1402 27),Z5190,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2415,(R (R Z6939 u44 44) u108 108),Z2415,Z2415⟩,(R u94 Z3194 94)⟩,⟨⟨Z757,Z4532,Z757,Z757⟩,⟨(R u91 Z1596 91),Z5851,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2632,Z7198,Z2632,Z2632⟩,Z3317⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3635,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1033,(R (R Z4800 u8 8) u72 72),Z1033,Z1033⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z6322 u44 44) u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2830,(R (R Z7778 u44 44) u108 108),Z2830,Z2830⟩⟩,⟨⟨Z507,Z3864,Z507,Z507⟩,⟨(R Z1227 u8 8),Z4957,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2311 101),Z6743,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z673,(R Z4176 u120 120),Z673,Z673⟩,⟨Z1463,(R Z5413 u120 120),Z1463,Z1463⟩,⟨Z2451,Z7023,Z2451,Z2451⟩,Z3236⟩,⟨⟨Z777,(R Z4658 u120 120),Z777,Z777⟩,⟨(R u94 Z1645 94),Z5946,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2662,Z7283,Z2662,Z2662⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3443,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z816,(R (R Z4736 u8 8) u72 72),Z816,Z816⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6075 u44 44) u108 108),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u37 Z2703 37),(R (R Z7380 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3722,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1105 21),(R (R Z4832 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2093 121),Z6577,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2877,(R (R Z7832 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨Z560,(R (R Z3994 u8 8) u72 72),Z560,Z560⟩,⟨(R u94 Z1352 94),Z5083,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2356,(R (R Z6866 u44 44) u108 108),Z2356,Z2356⟩,Z3105⟩,⟨⟨(R u94 Z709 94),Z4312,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1541 94),Z5735,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u34 Z2544 34),Z7076,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 (R (R Z908 u2 2) u17 17) 18),(R (R Z4761 u8 8) u72 72),(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨(R u101 Z1889 101),Z6154,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2764,(R (R Z7469 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z429,Z3787,Z429,Z429⟩,⟨(R u21 Z1164 21),(R (R Z4869 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2166 u108 108),(R (R Z6646 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z603,(R (R Z4028 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1390 91),Z5160,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2383,Z6915,Z2383,Z2383⟩,Z3161⟩,⟨⟨Z732,Z4404,Z732,Z732⟩,⟨(R u27 Z1560 27),Z5796,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z7157 u44 44) u108 108),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3296⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨Z989,(R (R Z4786 u8 8) u72 72),Z989,Z989⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6257,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2803 u120 120),(R (R Z7668 u44 44) u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z481 u2 2),Z3829,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1205,(R (R Z4901 u8 8) u72 72),Z1205,Z1205⟩,⟨(R u37 Z2278 37),Z6694,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z644 u5 5),Z4122,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1422 91),(R Z5323 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2421,Z6976,Z2421,Z2421⟩,Z3198⟩,⟨⟨Z761,Z4542,Z761,Z761⟩,⟨Z1623,(R Z5857 u120 120),Z1623,Z1623⟩,⟨Z2644,(R (R Z7258 u44 44) u108 108),Z2644,Z2644⟩,Z3326⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3642,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1038 u82 82),(R (R Z4804 u8 8) u72 72),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1995 101),Z6328,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2852,Z7784,Z2852,Z2852⟩⟩,⟨⟨Z511,Z3874,Z511,Z511⟩,⟨(R Z1249 u120 120),(R Z4987 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2320 101),Z6748,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z680,Z4184,Z680,Z680⟩,⟨(R u94 Z1483 94),Z5461,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2465,Z7030,Z2465,Z2465⟩,Z3247⟩,⟨⟨Z787,Z4676,Z787,Z787⟩,⟨Z1649,Z5969,Z1649,Z1649⟩,⟨Z2675,Z7290,Z2675,Z2675⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z825 u72 72),(R (R Z4742 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1813,Z6084,Z1813,Z1813⟩,⟨(R u37 Z2712 37),Z7385,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z343,Z3746,Z343,Z343⟩,⟨(R u18 Z1114 18),(R (R Z4837 u8 8) u72 72),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u121 Z2106 121),(R (R Z6632 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2885 u40 40),Z7840,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z570,(R (R Z4002 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1377 27),Z5090,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z6874,Z2367,Z2367⟩,(R u57 Z3112 57)⟩,⟨⟨(R u94 Z713 94),Z4334,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1545 94),(R Z5748 u120 120),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u34 Z2553 34),Z7081,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u27 Z945 27),(R (R Z4765 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1893 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2774 u38 38),(R (R Z7473 u44 44) u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z443 65),Z3799,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1183,(R (R Z4875 u8 8) u72 72),Z1183,Z1183⟩,⟨Z2170,(R (R Z6651 u44 44) u108 108),Z2170,Z2170⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z614 u108 108),(R (R Z4040 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1394,(R Z5174 u120 120),Z1394,Z1394⟩,⟨Z2394,Z6923,Z2394,Z2394⟩,Z3175⟩,⟨⟨Z739,Z4452,Z739,Z739⟩,⟨(R u27 Z1571 27),(R Z5812 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,Z7173,Z2600,Z2600⟩,Z3303⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3613,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u18 Z1002 18),(R (R Z4792 u8 8) u72 72),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1941 101),Z6269,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2807,(R (R Z7672 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨Z488,Z3840,Z488,Z488⟩,⟨Z1212,Z4910,Z1212,Z1212⟩,⟨(R u37 Z2287 37),Z6727,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z660,Z4134,Z660,Z660⟩,⟨(R u91 Z1426 91),Z5403,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z7005,Z2431,Z2431⟩,(R u94 Z3202 94)⟩,⟨⟨Z768,(R Z4584 u36 36),Z768,Z768⟩,⟨(R u94 Z1634 94),(R Z5871 u120 120),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2648,(R (R Z7273 u44 44) u108 108),Z2648,Z2648⟩,Z3341⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3651,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1046 21),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1999 101),Z6341,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2856 u120 120),(R (R Z7820 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3880,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5022,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2332,Z6759,Z2332,Z2332⟩,Z3052⟩,⟨⟨Z689,Z4206,Z689,Z689⟩,⟨(R u94 Z1529 94),(R Z5472 u36 36),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u104 Z2475 104),Z7036,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3259⟩,⟨⟨Z796,Z4692,Z796,Z796⟩,⟨Z1657,(R (R Z6004 u44 44) u108 108),Z1657,Z1657⟩,⟨Z2683,Z7301,Z2683,Z2683⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z829 u72 72),(R (R Z4749 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u104 Z1851 104),Z6096,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2732 101),Z7428,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z349 u72 72),Z3752,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u94 Z1141 94),(R (R Z4852 u8 8) u72 72),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u34 Z2126 34),(R (R Z6638 u44 44) u108 108),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2931 121),Z7849,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4010 u8 8) u36 36) u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1381 91),(R Z5098 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2374,Z6883,Z2374,Z2374⟩,(R u121 Z3136 121)⟩,⟨⟨(R u94 Z717 94),(R Z4354 u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1549 94),(R (R Z5757 u36 36) u120 120),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u34 Z2558 34),Z7115,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z970 91),(R (R Z4770 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1897 101),Z6209,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2779 u38 38),Z7483,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z459,Z3814,Z459,Z459⟩,⟨(R Z1195 u85 85),(R (R Z4887 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2211,Z6662,Z2211,Z2211⟩,(R u57 Z2947 57)⟩,⟨⟨Z618,(R (R Z4048 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1398 27),(R Z5183 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2409,Z6928,Z2409,Z2409⟩,Z3187⟩,⟨⟨Z752,Z4468,Z752,Z752⟩,⟨(R u91 Z1586 91),(R Z5847 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2623,Z7187,Z2623,Z2623⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨Z181,Z3619,Z181,Z181⟩,⟨Z1014,(R (R Z4796 u8 8) u72 72),Z1014,Z1014⟩,⟨(R u37 Z1971 37),Z6280,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2816,Z7682,Z2816,Z2816⟩⟩,⟨⟨Z500,Z3860,Z500,Z500⟩,⟨(R Z1222 u8 8),Z4946,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2296 37),Z6731,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z669,Z4156,Z669,Z669⟩,⟨(R u91 Z1430 91),Z5407,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,(R (R Z7018 u44 44) u108 108),Z2435,Z2435⟩,Z3211⟩,⟨⟨Z773,Z4614,Z773,Z773⟩,⟨Z1641,Z5918,Z1641,Z1641⟩,⟨Z2654,(R (R Z7277 u44 44) u108 108),Z2654,Z2654⟩,Z3359⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3666,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z4815 u8 8) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R u104 Z2058 104) u120 120),(R (R Z6465 u44 44) u108 108),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨Z2861,(R (R Z7824 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3974 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5042,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2342,(R (R Z6786 u44 44) u108 108),Z2342,Z2342⟩,(R Z3076 u44 44)⟩,⟨⟨Z701,Z4242,Z701,Z701⟩,⟨(R u94 Z1533 94),Z5599,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R Z2484 u108 108),(R (R Z7046 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3264⟩,⟨⟨(R Z802 u8 8),(R Z4712 u120 120),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6021,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2693,Z7338,Z2693,Z2693⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33211 ok33211)
