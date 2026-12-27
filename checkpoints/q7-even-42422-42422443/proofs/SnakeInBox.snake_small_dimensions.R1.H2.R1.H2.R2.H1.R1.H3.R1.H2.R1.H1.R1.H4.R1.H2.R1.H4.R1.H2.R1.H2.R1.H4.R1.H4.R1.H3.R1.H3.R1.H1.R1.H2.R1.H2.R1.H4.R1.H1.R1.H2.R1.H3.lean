import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s24878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98961147199493) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 8265105214304626065460) (lf 3825541159) (lf 3825541159)) (node (lf 5839151123) (lf 82472901722126) (lf 5839151123) (lf 5839151123)) (lf 16712114357)) (node (node (lf 1646761) (lf 1026938371710943318) (lf 1646761) (lf 1646761)) (node (lf 11216124826914795094032) (lf 123153758814284) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 8560117995003019984918) (lf 1810525) (lf 1810525)) (lf 3162383)) (node (node (lf 3422740499) (lf 123151745237020) (lf 3422740499) (lf 3422740499)) (node (lf 1450145) (lf 1022413881966198798) (lf 1450145) (lf 1450145)) (node (lf 135805189808295) (lf 96768029491236) (lf 135805189808295) (lf 135805189808295)) (lf 3260743)) (node (node (lf 10805797015) (lf 1035922480751755308) (lf 10805797015) (lf 10805797015)) (node (lf 13893198019) (lf 124809066807384) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 127557845188696) (lf 7584194605) (lf 7584194605)) (lf 3473789))) (node (node (node (lf 1335435) (lf 9060319290) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 1080962875072053300) (lf 15637815465) (lf 15637815465)) (node (lf 52232775721031) (lf 8560172033800502018062) (lf 52232775721031) (lf 52232775721031)) (lf 16712130775)) (node (node (lf 13624369291) (lf 123154228822112) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 8486511193479468286030) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 96767358402586) (lf 53332690018337) (lf 53332690018337)) (lf 3326231)) (node (node (lf 12147957909) (lf 1035941170838618140) (lf 12147957909) (lf 12147957909)) (node (lf 15369543875) (lf 124807187447830) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738601) (lf 118758396592166) (lf 66527500738601) (lf 66527500738601)) (lf 3211609)) (node (node (lf 1297089471455658008) (lf 126450682773550) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 100344827939109294114897932) (lf 1859678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449927759) (lf 8925954076))) (node (node (node (lf 188423) (lf 136348368306234) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 1008923970718318650) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777753) (lf 84672327663636) (lf 1777753) (lf 1777753)) (lf 1121531563521933496)) (node (node (lf 81605370723237347941498886) (lf 136348502573176) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 1080981566769725526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709823844512) (lf 6789140497428692369440) (lf 123709823844512) (lf 123709823844512)) (lf 3375405)) (node (node (lf 3825475609) (lf 125352782102556) (lf 3825475609) (lf 3825475609)) (node (lf 127007486173379) (lf 1022424878290599968) (lf 127007486173379) (lf 127007486173379)) (node (lf 136905372803273) (lf 11811930160) (lf 136905372803273) (lf 136905372803273)) (lf 3457381)) (node (node (lf 12013838499) (lf 117656200593454) (lf 12013838499) (lf 12013838499)) (node (lf 1071971074416656582) (lf 6493947545257412608012) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132506789224625) (lf 136347495137285))) (node (node (node (lf 598057) (lf 9060728908) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 126452293746746) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709622509769) (lf 107762072190996) (lf 123709622509769) (lf 123709622509769)) (lf 3195139)) (node (node (lf 9731956877) (lf 131948911902748) (lf 9731956877) (lf 9731956877)) (node (lf 136901614280857) (lf 1022395190134030348) (lf 136901614280857) (lf 136901614280857)) (node (lf 107598678076771388835266596) (lf 8560172043696106668064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309881)) (node (node (lf 1270030489893355530) (lf 1026915279751823404) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 5973352521) (lf 1022425978204897318) (lf 5973352521) (lf 5973352521)) (node (lf 13355938164704931299370) (lf 108864805060676) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3457393)) (node (node (lf 125906229502117) (lf 1008905279020417076) (lf 125906229502117) (lf 125906229502117)) (node (lf 101553901283135817486237712) (lf 101164465455116) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023669) (lf 1116987274514333740)))) (node (node (node (node (lf 155655) (lf 1026919677798285317) (lf 155655) (lf 155655)) (node (lf 7046766629) (lf 963869284760207412) (lf 7046766629) (lf 7046766629)) (node (lf 16443449541) (lf 6789122473134578204686) (lf 16443449541) (lf 16443449541)) (lf 2023543)) (node (node (lf 1812045835) (lf 1117010364258517078) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 1080990361923141708) (lf 16174686381) (lf 16174686381)) (node (lf 6241755165) (lf 114359276273686) (lf 6241755165) (lf 6241755165)) (lf 3293455)) (node (node (lf 12013707411) (lf 136347495383068) (lf 12013707411) (lf 12013707411)) (node (lf 12416589985) (lf 1022401787740766228) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 107763145932836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3457357)) (node (node (lf 1319063) (lf 963869282075574318) (lf 1319063) (lf 1319063)) (node (lf 1663115) (lf 1022438074980466758) (lf 1663115) (lf 1663115)) (lf 893005) (lf 3383707))) (node (node (node (lf 1597603) (lf 123151745236997) (lf 1597603) (lf 1597603)) (node (lf 3154485291) (lf 123151745384506) (lf 3154485291) (lf 3154485291)) (node (lf 52232641372183) (lf 114358739402766) (lf 52232641372183) (lf 52232641372183)) (lf 66527500640313)) (node (node (lf 42334217805837) (lf 1117018060839911524) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447603) (lf 8855473096552094679118) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332555735073) (lf 990895282450038810) (lf 53332555735073) (lf 53332555735073)) (lf 3490077)) (node (node (lf 10256777027746147745798) (lf 1008923970718318620) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 47834058006599) (lf 124804636852246) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404901) (lf 8560118009296671146032) (lf 132506789404901) (lf 132506789404901)) (lf 3162463)) (node (node (lf 1319065) (lf 113254932774958) (lf 1319065) (lf 1319065)) (node (lf 44535523106831) (lf 6789041407241773760524) (lf 44535523106831) (lf 44535523106831)) (lf 7449731119) (lf 9060319260))) (node (node (node (lf 1237127) (lf 9060728890) (lf 1237127) (lf 1237127)) (node (lf 103915460059301) (lf 117656200593466) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769417) (lf 846764700808249364) (lf 66526963769417) (lf 66526963769417)) (lf 1121530463204868280)) (node (node (lf 927820697673220230) (lf 1008900880973791260) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3825623063) (lf 1026943868799320160) (lf 3825623063) (lf 3825623063)) (node (lf 827491) (lf 6789194540624220913696) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 10805780631) (lf 1117024657037197340) (lf 10805780631) (lf 10805780631)) (node (lf 8486430125394151096454) (lf 1022438072430329888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 114361557975096) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 123153758814254) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1071971074416623758) (lf 84671790792716) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1085498367919390896) (lf 94566925844524))) (node (node (node (lf 1253511) (lf 1035941170838618117) (lf 1253511) (lf 1253511)) (node (lf 26941189349391) (lf 963883575726948428) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711950553) (lf 120956211920916) (lf 16711950553) (lf 16711950553)) (lf 3383707)) (node (node (lf 10805715085) (lf 98961147199516) (lf 10805715085) (lf 10805715085)) (node (lf 172627285393450) (lf 1022405085738827788) (lf 172627285393450) (lf 172627285393450)) (node (lf 9003074085041039229092) (lf 108862389141536) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473723)) (node (node (lf 18143888236557) (lf 927836086473424940) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027399367) (lf 124807187660848) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 13154107460) (lf 1941675) (lf 1941675)) (lf 3424627)) (node (node (lf 1368103) (lf 98964502691892) (lf 1368103) (lf 1368103)) (node (lf 132506252353743) (lf 107761535320076) (lf 132506252353743) (lf 132506252353743)) (lf 2023603) (lf 8925954094)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080962874132037637) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 8486529193584326639668) (lf 11342766245) (lf 11342766245)) (node (lf 16443285653) (lf 90169483231246) (lf 16443285653) (lf 16443285653)) (lf 991351)) (node (node (lf 9597722763) (lf 117656200593415) (lf 9597722763) (lf 9597722763)) (node (lf 1080961228892078224) (lf 131949851967564) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 69825498701903) (lf 127553416003606) (lf 69825498701903) (lf 69825498701903)) (lf 3277077)) (node (node (lf 1220629) (lf 123151745384476) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 1022438071625023508) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 11006623780) (lf 66527500755045) (lf 66527500755045)) (lf 3440975)) (node (node (lf 1269903) (lf 1080962874132037678) (lf 1269903) (lf 1269903)) (node (lf 44535388872717) (lf 124808529166416) (lf 44535388872717) (lf 44535388872717)) (lf 16175177901) (lf 3506559))) (node (node (node (lf 303109) (lf 125353251864634) (lf 303109) (lf 303109)) (node (lf 3959775243) (lf 136347495530554) (lf 3959775243) (lf 3959775243)) (node (lf 119311441649815) (lf 127552879132686) (lf 119311441649815) (lf 119311441649815)) (lf 136905775456473)) (node (node (lf 95117487743115) (lf 126452293746693) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915996995733) (lf 1117005965742243918) (lf 103915996995733) (lf 103915996995733)) (node (lf 12986944728738600452128) (lf 108861986488346) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3277089)) (node (node (lf 1253401) (lf 1026943867054456860) (lf 1253401) (lf 1253401)) (node (lf 98530627489893313900199942) (lf 1022431474957811738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 8560172052492199690288) (lf 132506789404841) (lf 132506789404841)) (lf 3342687)) (node (node (lf 15100813465) (lf 136347495530542) (lf 15100813465) (lf 15100813465)) (node (lf 100949364644900102929465414) (lf 6051198665889813790732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1974385) (lf 117656804573212))) (node (node (node (lf 204807) (lf 123154362794060) (lf 204807) (lf 204807)) (node (lf 130304007577765) (lf 1117015860944044090) (lf 130304007577765) (lf 130304007577765)) (node (lf 12691900407449987498008) (lf 91269397528596) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 25502253148)) (node (node (lf 3288473615) (lf 98959536537628) (lf 3288473615) (lf 3288473615)) (node (lf 1396180759026647062) (lf 1117015861346893920) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1876195) (lf 96767761055776) (lf 1876195) (lf 1876195)) (lf 3309873)) (node (node (lf 12416393365) (lf 1008900880973807660) (lf 12416393365) (lf 12416393365)) (node (lf 1646665) (lf 1022413883442593828) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 127555697705016) (lf 909421) (lf 909421)) (lf 3359083)) (node (node (lf 88253503491431971867082756) (lf 1080990361923141678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843434573) (lf 7674566187574735667212) (lf 62127843434573) (lf 62127843434573)) (lf 958563) (lf 94566926090284))) (node (node (node (lf 1253509) (lf 1117005965339246597) (lf 1253509) (lf 1253509)) (node (lf 11142328842320922066958) (lf 113258154016844) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 136904298930377) (lf 6125039690877872898070) (lf 136904298930377) (lf 136904298930377)) (lf 3260681)) (node (node (lf 14027071633) (lf 1026919677798285340) (lf 14027071633) (lf 14027071633)) (node (lf 1414162721943142426) (lf 124807187365900) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 120957017227296) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 51129237069837) (lf 8265069181109560524844) (lf 51129237069837) (lf 51129237069837)) (node (lf 14564270277) (lf 1022438073504071728) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 13288325190) (lf 1859787) (lf 1859787)) (lf 3424633)) (node (node (lf 92370185240710) (lf 1026919677798481972) (lf 92370185240710) (lf 92370185240710)) (node (lf 132506252353681) (lf 120955675049996) (lf 132506252353681) (lf 132506252353681)) (lf 991349) (lf 123154362794030)))) (node (node (node (node (lf 1138823) (lf 98965107228724) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 8855473082258443518004) (lf 11879653541) (lf 11879653541)) (node (lf 134154915709076) (lf 96766553096206) (lf 134154915709076) (lf 134154915709076)) (lf 7986798679)) (node (node (lf 10403045515) (lf 1035951066443415557) (lf 10403045515) (lf 10403045515)) (node (lf 483379) (lf 8486466157483194499150) (lf 483379) (lf 483379)) (node (lf 53332690051161) (lf 7674566195271317061658) (lf 53332690051161) (lf 53332690051161)) (lf 3211543)) (node (node (lf 10182728842672787832836) (lf 136347495530524) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1613893) (lf 1022405086409916438) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 8560118003799113007142) (lf 66528037642341) (lf 66528037642341)) (lf 3260753)) (node (node (lf 53328528777241) (lf 113254932627502) (lf 53328528777241) (lf 53328528777241)) (node (lf 100344237589254090412032012) (lf 124809066037336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523751535) (lf 8925855772))) (node (node (node (lf 1351813) (lf 126450682773511) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 1035941170838618170) (lf 1417261) (lf 1417261)) (node (lf 118761685827734) (lf 6493947549655459119124) (lf 118761685827734) (lf 118761685827734)) (lf 136905641238713)) (node (node (lf 94567664820356) (lf 131950456062064) (lf 94567664820356) (lf 94567664820356)) (node (lf 134702591025317) (lf 1026938371241181270) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890896033) (lf 120956614574106) (lf 123709890896033) (lf 123709890896033)) (lf 3195173)) (node (node (lf 5972893719) (lf 123153758814236) (lf 5972893719) (lf 5972893719)) (node (lf 113812943986883) (lf 1022408385615937568) (lf 113812943986883) (lf 113812943986883)) (node (lf 132506789388489) (lf 108863462883376) (lf 132506789388489) (lf 132506789388489)) (lf 3490145)) (node (node (lf 2885984291) (lf 113258154016814) (lf 2885984291) (lf 2885984291)) (node (lf 114912858300559) (lf 7231790286609372577804) (lf 114912858300559) (lf 114912858300559)) (lf 13577312605488510992432) (lf 125351036682245))) (node (node (node (lf 204817) (lf 131950321729612) (lf 204817) (lf 204817)) (node (lf 130304812884133) (lf 1117018059967332410) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101272279) (lf 8117396136133673811988) (lf 15101272279) (lf 15101272279)) (lf 210015244697694)) (node (node (lf 5435957261) (lf 117653515911196) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 9150666050922397696102) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 972880884343177248) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 14564139161) (lf 810742499382820908) (lf 14564139161) (lf 14564139161)) (node (lf 7047028807) (lf 1022431475628900388) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 14497054808) (lf 909411) (lf 909411)) (lf 3285391)) (node (node (lf 99517413499043) (lf 136347898544174) (lf 99517413499043) (lf 99517413499043)) (node (lf 62127843418185) (lf 7674638245168773726220) (lf 62127843418185) (lf 62127843418185)) (lf 974899) (lf 1026915281966759980))) (node (node (node (lf 1384593) (lf 113258624172110) (lf 1384593) (lf 1384593)) (node (lf 62125695688745) (lf 117656200593484) (lf 62125695688745) (lf 62125695688745)) (node (lf 1802442) (lf 91269531746326) (lf 1802442) (lf 1802442)) (lf 3195149)) (node (node (lf 1812111379) (lf 98964502642716) (lf 1812111379) (lf 1812111379)) (node (lf 1548465) (lf 124803965763596) (lf 1548465) (lf 1548465)) (node (lf 108203214782563297027211302) (lf 91270471270436) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661)) (node (node (lf 51129237020685) (lf 8855446056262632734764) (lf 51129237020685) (lf 51129237020685)) (node (lf 15638143177) (lf 124807187726392) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 13959413840) (lf 1941613) (lf 1941613)) (lf 3375485)) (node (node (lf 126455045701766) (lf 98964502839348) (lf 126455045701766) (lf 126455045701766)) (node (lf 1080987069898670224) (lf 81373390077966) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 958517) (lf 136347495284743))))) (node (node (node (node (node (lf 155653) (lf 98964972601396) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 8412679166894570913844) (lf 7046766631) (lf 7046766631)) (node (lf 14832836805) (lf 84671925010446) (lf 14832836805) (lf 14832836805)) (lf 2007269)) (node (node (lf 7379454317793767374980) (lf 1026938371845161046) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914660876304) (lf 1035953265466703948) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6510321741) (lf 101165136543766) (lf 6510321741) (lf 6510321741)) (lf 3211535)) (node (node (lf 5570224147) (lf 125351036928028) (lf 5570224147) (lf 5570224147)) (node (lf 12685090993) (lf 1022431474152505358) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394310) (lf 8117396144929766834212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 10805797007) (lf 1116987274044571692) (lf 10805797007) (lf 10805797007)) (node (lf 1695947) (lf 1859772) (lf 1695947) (lf 1695947)) (node (lf 893029) (lf 14764720220) (lf 893029) (lf 893029)) (lf 3506557))) (node (node (node (lf 1597579) (lf 113258623778874) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 1116991672091082804) (lf 15637881001) (lf 15637881001)) (node (lf 52232775720983) (lf 107761669537806) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 1155085) (lf 123154363039840) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 8855446074954330406990) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332689952801) (lf 7969822186842263846938) (lf 53332689952801) (lf 53332689952801)) (lf 3162395)) (node (node (lf 810731505810817156) (lf 1080977167783411740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15369576645) (lf 1022425977131155478) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642281) (lf 11140841510) (lf 66528037642281) (lf 66528037642281)) (lf 3227993)) (node (node (lf 1297089471455658000) (lf 131948912001070) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1695823) (lf 15571116136) (lf 1695823) (lf 1695823)) (lf 7449927727) (lf 3892543495))) (node (node (node (lf 319495) (lf 136347495383047) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 1035945568885194810) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287348809) (lf 6125039689778361270292) (lf 53332287348809) (lf 53332287348809)) (lf 1121531563521802424)) (node (node (lf 9961593105863934074886) (lf 94561087356956) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 9002839869819446395028) (lf 1117010363788755030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709823778976) (lf 90170691190816) (lf 123709823778976) (lf 123709823778976)) (lf 3457325)) (node (node (lf 5972959257) (lf 1080990361923141660) (lf 5972959257) (lf 5972959257)) (node (lf 127008023044291) (lf 1022425977802244128) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803241) (lf 127555160834096) (lf 136905372803241) (lf 136905372803241)) (lf 3359079)) (node (node (lf 11476983971) (lf 1026943867054456878) (lf 11476983971) (lf 11476983971)) (node (lf 936862535504150670) (lf 6789095450437302304780) (lf 936862535504150670) (lf 936862535504150670)) (lf 1085498367919587536) (lf 136347495137287))) (node (node (node (lf 79791760605869320014184452) (lf 963883579015348302) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 1117024657037197370) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 136904298930391) (lf 108861583835156) (lf 136904298930391) (lf 136904298930391)) (lf 3416479)) (node (node (lf 10805715087) (lf 136347495284764) (lf 10805715087) (lf 10805715087)) (node (lf 16711622825) (lf 1022398488668962828) (lf 16711622825) (lf 16711622825)) (node (lf 130307766132933) (lf 107762877497376) (lf 130307766132933) (lf 130307766132933)) (lf 3359035)) (node (node (lf 1269907) (lf 1035922479140782124) (lf 1269907) (lf 1269907)) (node (lf 7047094345) (lf 1022435873809694758) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 114362363281476) (lf 1958125) (lf 1958125)) (lf 3482023)) (node (node (lf 6641602578041397330052) (lf 1035926877187293236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101553901350691461298454544) (lf 972880883000999948) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007267) (lf 94566926499884)))) (node (node (node (node (lf 155659) (lf 1026919680013271092) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 8412724202890844700724) (lf 3825606697) (lf 3825606697)) (node (lf 14564237461) (lf 7674566188674247294990) (lf 14564237461) (lf 14564237461)) (lf 8523817079)) (node (node (lf 1812062219) (lf 1117010364392734806) (lf 1812062219) (lf 1812062219)) (node (lf 132503030833297) (lf 1117019159478976588) (lf 132503030833297) (lf 132503030833297)) (node (lf 1843421) (lf 118757322850326) (lf 1843421) (lf 1843421)) (lf 3326223)) (node (node (lf 10403111059) (lf 8456192028) (lf 10403111059) (lf 10403111059)) (node (lf 103366442483872) (lf 1022405086275698708) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870067985174806694) (lf 114360215797796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125)) (node (node (lf 1319055) (lf 1008905279020367918) (lf 1319055) (lf 1319055)) (node (lf 51132727140427) (lf 124807858077766) (lf 51132727140427) (lf 51132727140427)) (lf 892973) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 123154228576314) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959791659) (lf 125351037075514) (lf 3959791659) (lf 3959791659)) (node (lf 65427317907479) (lf 118756785979406) (lf 65427317907479) (lf 65427317907479)) (lf 13872496543863466164312)) (node (node (lf 80999653353768227677749252) (lf 1117018059967332359) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 1035941172449427534) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287299617) (lf 103364428546074) (lf 53332287299617) (lf 53332287299617)) (lf 3178785)) (node (node (lf 14429659287) (lf 1035945568885194780) (lf 14429659287) (lf 14429659287)) (node (lf 56630151028807) (lf 15234940950) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835916005) (lf 101166881374256) (lf 136904835916005) (lf 136904835916005)) (lf 3244383)) (node (node (lf 1319057) (lf 117653516156974) (lf 1319057) (lf 1319057)) (node (lf 52232238784527) (lf 5534689831825006821388) (lf 52232238784527) (lf 52232238784527)) (lf 16175194343) (lf 113258757996572))) (node (node (node (lf 1368199) (lf 113258623778892) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 1026943867054456890) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769369) (lf 7674566191972782178324) (lf 66526963769369) (lf 66526963769369)) (lf 208914994790492)) (node (node (lf 1187857) (lf 1080958476085461020) (lf 1187857) (lf 1187857)) (node (lf 3825524759) (lf 8855473106447699329120) (lf 3825524759) (lf 3825524759)) (node (lf 843875) (lf 7674638256163890004000) (lf 843875) (lf 843875)) (lf 3178801)) (node (node (lf 12416393367) (lf 131949851967516) (lf 12416393367) (lf 12416393367)) (node (lf 8486466154191170060422) (lf 124805307940896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 118759604551736) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228009)) (node (node (lf 1351717) (lf 1035953265466703918) (lf 1351717) (lf 1351717)) (node (lf 1071970524325265550) (lf 6493974566855176880140) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1085498367650955440) (lf 94566925942828))) (node (node (node (lf 1384583) (lf 1035941173053407310) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 1008919572671742028) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101272217) (lf 9932881940) (lf 15101272217) (lf 15101272217)) (lf 3178761)) (node (node (lf 11879456909) (lf 927840484519739420) (lf 11879456909) (lf 11879456909)) (node (lf 172627285393434) (lf 1022407284762116108) (lf 172627285393434) (lf 172627285393434)) (node (lf 8707908163813707907236) (lf 8117504229121800667168) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522875)) (node (node (lf 51129505521691) (lf 1008900880974053420) (lf 51129505521691) (lf 51129505521691)) (node (lf 14564270279) (lf 1022425978875985968) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 127556503011396) (lf 1958115) (lf 1958115)) (lf 3252619)) (node (node (lf 3154436131) (lf 927840484519936052) (lf 3154436131) (lf 3154436131)) (node (lf 123709085573265) (lf 108861046964236) (lf 123709085573265) (lf 123709085573265)) (lf 1859763) (lf 8926101550)))) (node (node (node (node (lf 1138821) (lf 1080962875541815348) (lf 1138821) (lf 1138821)) (node (lf 11879653543) (lf 8855464075059188760628) (lf 11879653543) (lf 11879653543)) (node (lf 134155184308420) (lf 7305658328797149446158) (lf 134155184308420) (lf 134155184308420)) (lf 8523800679)) (node (node (lf 10403029131) (lf 117656804900950) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 136347898544204) (lf 1466419) (lf 1466419)) (node (lf 69825364418639) (lf 6493974574551758274586) (lf 69825364418639) (lf 69825364418639)) (lf 3293461)) (node (node (lf 29139004465171) (lf 125351037075484) (lf 29139004465171) (lf 29139004465171)) (node (lf 13356277955) (lf 124804502634516) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 6789194543922755797030) (lf 66528037642343) (lf 66528037642343)) (lf 3457359)) (node (node (lf 1237135) (lf 1116991671687872558) (lf 1237135) (lf 1237135)) (node (lf 51132727140365) (lf 1044959922079203408) (lf 51132727140365) (lf 51132727140365)) (lf 15906676909) (lf 3539327))) (node (node (node (lf 565253) (lf 125353386082362) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 8456339514) (lf 11611234467) (lf 11611234467)) (node (lf 135804250415255) (lf 5903633724897170210836) (lf 135804250415255) (lf 135804250415255)) (lf 136905775456441)) (node (node (lf 774698310208405636) (lf 126452763705446) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447589) (lf 8486511197877514797142) (lf 103916265447589) (lf 103916265447589)) (node (lf 12986944727638820388896) (lf 114359544709146) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326241)) (node (node (lf 1677910037) (lf 1035951066443415580) (lf 1677910037) (lf 1677910037)) (node (lf 98531217785703672605851654) (lf 1022438072027676698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 107763951239216) (lf 136904835915977) (lf 136904835915977)) (lf 3375457)) (node (node (lf 15100813457) (lf 8456339502) (lf 15100813457) (lf 15100813457)) (node (lf 100949364581849158054887438) (lf 6493920523659648335884) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 62129722499121) (lf 123151744991237))) (node (node (node (lf 335879) (lf 125353251864652) (lf 335879) (lf 335879)) (node (lf 103915728511117) (lf 123153758814266) (lf 103915728511117) (lf 103915728511117)) (node (lf 12691900403601495359512) (lf 8117360107336654782484) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 208914994790492)) (node (node (lf 5435957263) (lf 3892690972) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 1035953267077333092) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 7969822190140798730272) (lf 1892579) (lf 1892579)) (lf 3424565)) (node (node (lf 14563877013) (lf 1026915279751725100) (lf 14563877013) (lf 14563877013)) (node (lf 4899528773) (lf 1022418281489170468) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 13154877508) (lf 893027) (lf 893027)) (lf 3391851)) (node (node (lf 88255274378863047984037892) (lf 1117019159478976558) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843434569) (lf 87970325725196) (lf 62127843434569) (lf 62127843434569)) (lf 958547) (lf 927836086473162757))) (node (node (node (lf 1384581) (lf 1117005966212005966) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 1008923970718318668) (lf 1450033) (lf 1450033)) (node (lf 136904298930329) (lf 6493974572352735019030) (lf 136904298930329) (lf 136904298930329)) (lf 3293449)) (node (node (lf 14027202705) (lf 1035926877187244060) (lf 14027202705) (lf 14027202705)) (node (lf 12685058221) (lf 1022425976460066828) (lf 12685058221) (lf 12685058221)) (node (lf 57731273252903) (lf 10738188320) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 18143888187405) (lf 8265105209906579554348) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638012101) (lf 124806381682736) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 127556637229126) (lf 1859755) (lf 1859755)) (lf 3449251)) (node (node (lf 1035920284480454790) (lf 1035926877187440692) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1080987069898670280) (lf 9396011020) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8121131109) (lf 125353251864622)))) (node (node (node (node (lf 1204359) (lf 5100748805) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 9150620987438333214772) (lf 12416524453) (lf 12416524453)) (node (lf 134155184144532) (lf 101164599672846) (lf 134155184144532) (lf 134155184144532)) (lf 974951)) (node (node (lf 11476787339) (lf 1035951068658057312) (lf 11476787339) (lf 11476787339)) (node (lf 12148170915) (lf 9150548944137946316878) (lf 12148170915) (lf 12148170915)) (node (lf 53332690051153) (lf 87971265249306) (lf 53332690051153) (lf 53332690051153)) (lf 3227927)) (node (node (lf 10182836929063844724740) (lf 8456339484) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 55530505150531) (lf 1022408384944848918) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 101166210285606) (lf 62129454227529) (lf 62129454227529)) (lf 3342673)) (node (node (lf 53328528777233) (lf 117653516009518) (lf 53328528777233) (lf 53328528777233)) (node (lf 100344827885064449117683724) (lf 1044959922616074328) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7584211023) (lf 9060073500))) (node (node (node (lf 1613957) (lf 131948912001029) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 1080977167783411770) (lf 26941055131685) (lf 26941055131685)) (node (lf 135254427492502) (lf 6789095454835348815892) (lf 135254427492502) (lf 135254427492502)) (lf 136905641107641)) (node (node (lf 1171471) (lf 136347898544133) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 9150621006130030886998) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622460577) (lf 10335535130) (lf 123709622460577) (lf 123709622460577)) (lf 3260709)) (node (node (lf 2214797333) (lf 1035953265466703900) (lf 2214797333) (lf 2214797333)) (node (lf 127007486189767) (lf 1022413883174158368) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789388457) (lf 114361021104176) (lf 132506789388457) (lf 132506789388457)) (lf 3514795)) (node (node (lf 87650737709102135901454371) (lf 1008923970718318638) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 131405666967751) (lf 7674512144379207122956) (lf 131405666967751) (lf 131405666967751)) (lf 13577312605488510795824) (lf 125353251864604))) (node (node (node (lf 598033) (lf 136347495530501) (lf 598033) (lf 598033)) (node (lf 130304812884109) (lf 125352782102586) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564384969) (lf 101165002326036) (lf 14564384969) (lf 14564384969)) (lf 210015244632158)) (node (node (lf 3288604689) (lf 123151745138716) (lf 3288604689) (lf 3288604689)) (node (lf 12416622745) (lf 1080990362862747750) (lf 12416622745) (lf 12416622745)) (node (lf 57731139018789) (lf 990895282852692000) (lf 57731139018789) (lf 57731139018789)) (lf 3211577)) (node (node (lf 7969822190145161576596) (lf 94563100737580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5436416069) (lf 1022435873675477028) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 14765490268) (lf 909355) (lf 909355)) (lf 3375473)) (node (node (lf 125905692565667) (lf 98961147248692) (lf 125905692565667) (lf 125905692565667)) (node (lf 62128917192781) (lf 8117360102938608271372) (lf 62128917192781) (lf 62128917192781)) (lf 811091) (lf 1035922481221517356))) (node (node (node (lf 1646737) (lf 113258758389838) (lf 1646737) (lf 1646737)) (node (lf 62125695688721) (lf 1026943867054456908) (lf 62125695688721) (lf 62125695688721)) (node (lf 1802394) (lf 6789194535126662774806) (lf 1802394) (lf 1802394)) (lf 3244301)) (node (node (lf 3422724115) (lf 5100748828) (lf 3422724115) (lf 3422724115)) (node (lf 1548449) (lf 1044959917515800588) (lf 1548449) (lf 1548449)) (node (lf 131407277777095) (lf 6789194542823244169252) (lf 131407277777095) (lf 131407277777095)) (lf 3162439)) (node (node (lf 10478164982626875817996) (lf 1008900882987483180) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8560262142083443769540) (lf 15235219512) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194661) (lf 127557308317776) (lf 7584194661) (lf 7584194661)) (lf 3391869)) (node (node (lf 1384489) (lf 8265069185507607035956) (lf 1384489) (lf 1384489)) (node (lf 8855446076609906933904) (lf 5903633721598635327502) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7852564533) (lf 8926511150))))) (node (node (node (node (node (lf 548869) (lf 927840488210939956) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 8855401024664405458996) (lf 3288670245) (lf 3288670245)) (node (lf 16443482329) (lf 6125039686479826386958) (lf 16443482329) (lf 16443482329)) (lf 16443547829)) (node (node (lf 1138699) (lf 1035945571099918422) (lf 1138699) (lf 1138699)) (node (lf 132503030833321) (lf 1117018059967332428) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332555702301) (lf 12617695254) (lf 53332555702301) (lf 53332555702301)) (lf 3244303)) (node (node (lf 10134659219) (lf 126450682773532) (lf 10134659219) (lf 10134659219)) (node (lf 12685090977) (lf 1044959917650018318) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394278) (lf 8560118002699601379364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375437)) (node (node (lf 1319067) (lf 98959939239982) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 15235317828) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 127558113624156) (lf 7315693645) (lf 7315693645)) (lf 3539325))) (node (node (node (lf 1335443) (lf 113258757996602) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123428) (lf 113254932774970) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 48934106488855) (lf 8560181040999756775438) (lf 48934106488855) (lf 48934106488855)) (lf 136356019618006)) (node (node (lf 42333143932939) (lf 1035953267547095140) (lf 42333143932939) (lf 42333143932939)) (node (lf 11363716797751741530148) (lf 9150593980134220103758) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332555800657) (lf 828747000140202010) (lf 53332555800657) (lf 53332555800657)) (lf 3244315)) (node (node (lf 1237015) (lf 1117005965339246620) (lf 1237015) (lf 1237015)) (node (lf 1026930679425286276) (lf 1022431474689376278) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 127554489745446) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277145)) (node (node (lf 1297089471455625232) (lf 136347495383086) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 44535523139599) (lf 5903597691702104670220) (lf 44535523139599) (lf 44535523139599)) (lf 8523735119) (lf 9060171804))) (node (node (node (lf 581639) (lf 136348502523962) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1080981565829988410) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769431) (lf 6493974571253223391252) (lf 66526963769431) (lf 66526963769431)) (lf 9187586568371679461560)) (node (node (lf 13892722831) (lf 94561892663324) (lf 13892722831) (lf 13892722831)) (node (lf 9002857884217955877012) (lf 8486529217773582450784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709555343520) (lf 6789149504627947126816) (lf 123709555343520) (lf 123709555343520)) (lf 3522861)) (node (node (lf 5973155865) (lf 1117019159478976540) (lf 5973155865) (lf 5973155865)) (node (lf 127008023109831) (lf 1022431475360464928) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 12617973816) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408231)) (node (node (lf 12013854883) (lf 1035951066443415598) (lf 12013854883) (lf 12013854883)) (node (lf 8781587041621250719886) (lf 846761401736445964) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1085498367919587504) (lf 136348502523932))) (node (node (node (lf 1106053) (lf 1008919575289135182) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 131949851967546) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709622509721) (lf 114359142055956) (lf 123709622509721) (lf 123709622509721)) (lf 3482023)) (node (node (lf 11879456911) (lf 8456093724) (lf 11879456911) (lf 11879456911)) (node (lf 16711622809) (lf 1022399588180606988) (lf 16711622809) (lf 16711622809)) (node (lf 128108474179749) (lf 8117459193125526880288) (lf 128108474179749) (lf 128108474179749)) (lf 3391803)) (node (node (lf 1269899) (lf 1116987273641410604) (lf 1269899) (lf 1269899)) (node (lf 7047159881) (lf 15235072038) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 118760409858116) (lf 1941731) (lf 1941731)) (lf 3359091)) (node (node (lf 8412490009117514285188) (lf 1080962874132086836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 101553901350691461164236816) (lf 990895281510514700) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2007219) (lf 98964972404782)))) (node (node (node (node (lf 548875) (lf 1026919677798285319) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 8855446060660679245876) (lf 7046832169) (lf 7046832169)) (node (lf 16443449493) (lf 87970459942926) (lf 16443449493) (lf 16443449493)) (lf 8121147495)) (node (node (lf 5033287691) (lf 117656200593413) (lf 5033287691) (lf 5033287691)) (node (lf 16174686377) (lf 126452293746764) (lf 16174686377) (lf 16174686377)) (node (lf 53332690001999) (lf 120956346138646) (lf 53332690001999) (lf 53332690001999)) (lf 3178773)) (node (node (lf 12013723795) (lf 113254932774940) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 1022413882368851988) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 118758262374436) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 10403111055) (lf 1026919677798285358) (lf 10403111055) (lf 10403111055)) (node (lf 51132458688581) (lf 15235334214) (lf 51132458688581) (lf 51132458688581)) (lf 7315497005) (lf 3441023))) (node (node (node (lf 106501) (lf 123154362794042) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 126450682921018) (lf 3959808043) (lf 3959808043)) (node (lf 103367511432038939215151174) (lf 120955809267726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466164280)) (node (node (lf 81000833945388945089052676) (lf 125353252077668) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 9150666037728258162766) (lf 101716973740181) (lf 101716973740181)) (node (lf 12986944728738600517712) (lf 12617728026) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211553)) (node (node (lf 14429642899) (lf 1117010363385823260) (lf 14429642899) (lf 14429642899)) (node (lf 47834057990211) (lf 1022405086678351898) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803303) (lf 12617908272) (lf 136905372803303) (lf 136905372803303)) (lf 3277151)) (node (node (lf 15100813457) (lf 123151745384494) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 5682263784414951669772) (lf 43435743043599) (lf 43435743043599)) (lf 16175194319) (lf 117653515763717))) (node (node (node (lf 1630343) (lf 117656670355532) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 1035951066443415610) (lf 103915728511141) (lf 103915728511141)) (node (lf 12691900407449987498056) (lf 7969714097152671875092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 25502318700)) (node (node (lf 1140973581) (lf 1116987273641295900) (lf 1140973581) (lf 1140973581)) (node (lf 1396180759429398566) (lf 1035951068054077536) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 811075) (lf 7969786161343779700768) (lf 811075) (lf 811075)) (lf 3211569)) (node (node (lf 14563877015) (lf 136347898544156) (lf 14563877015) (lf 14563877015)) (node (lf 8486466157489772093574) (lf 1044959918857977888) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579047833768) (lf 120958627840056) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260777)) (node (node (lf 55528894308389) (lf 1117018059967332398) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 6789122472035066576908) (lf 1712209) (lf 1712209)) (lf 1085497268139327664) (lf 94567060160556))) (node (node (node (lf 1646727) (lf 1080977169192976462) (lf 1646727) (lf 1646727)) (node (lf 11142328842871013457958) (lf 1026933971449659468) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16711885001) (lf 127553281785876) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 14026940557) (lf 963869282075574300) (lf 14026940557) (lf 14026940557)) (node (lf 172627285327898) (lf 1022408384273760268) (lf 172627285327898) (lf 172627285327898)) (node (lf 9003056068993060733092) (lf 114359947362336) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3350935)) (node (node (lf 15944730714125) (lf 1116987273641558060) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638012103) (lf 1022431476434206768) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 114362497499206) (lf 1958091) (lf 1958091)) (lf 3375481)) (node (node (lf 6912598055) (lf 963869282075770932) (lf 6912598055) (lf 6912598055)) (node (lf 132505178595473) (lf 114358605185036) (lf 132505178595473) (lf 132505178595473)) (lf 135256306630834) (lf 117656670355502)))) (node (node (node (node (lf 1335429) (lf 1116991671687872519) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 9150611980239078457396) (lf 12416524455) (lf 12416524455)) (node (lf 120960776175764) (lf 91268994875406) (lf 120960776175764) (lf 120960776175764)) (lf 8523800663)) (node (node (lf 11476770955) (lf 1026943869269082208) (lf 11476770955) (lf 11476770955)) (node (lf 434227) (lf 8265105228598277226574) (lf 434227) (lf 434227)) (node (lf 1576312652513853518) (lf 6789122479731647971354) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3326229)) (node (node (lf 29139004497941) (lf 126450682920988) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624729795) (lf 9932922900) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243881) (lf 8560081975002093977638) (lf 62129454243881) (lf 62129454243881)) (lf 3178833)) (node (node (lf 87971266216078) (lf 98964502642734) (lf 87971266216078) (lf 87971266216078)) (node (lf 51132458639373) (lf 15235416144) (lf 51132458639373) (lf 51132458639373)) (lf 1957999) (lf 9059926021))) (node (node (node (lf 1155205) (lf 126450682773509) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 963883575726948410) (lf 11611234443) (lf 11611234443)) (node (lf 135804116066455) (lf 6789077440436839301140) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 79174300680324) (lf 126452897923174) (lf 79174300680324) (lf 79174300680324)) (node (lf 103916265447573) (lf 8855446079352376918102) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709890961617) (lf 972862188216320026) (lf 123709890961617) (lf 123709890961617)) (lf 3424547)) (node (node (lf 2214797335) (lf 1080987063388209180) (lf 2214797335) (lf 2214797335)) (node (lf 98531217821732469624815622) (lf 15234973722) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 8117459201921619902512) (lf 136904835915945) (lf 136904835915945)) (lf 3408225)) (node (node (lf 1335331) (lf 1008919572671741998) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929465358) (lf 6789068428839538032652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129454063665) (lf 123151744991239))) (node (node (node (lf 598023) (lf 126450682920965) (lf 598023) (lf 598023)) (node (lf 130304007577741) (lf 1035953265466703930) (lf 130304007577741) (lf 130304007577741)) (node (lf 103972048137830297584074776) (lf 96766955749396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1720444884563640414)) (node (node (lf 2214731789) (lf 5100650524) (lf 2214731789) (lf 2214731789)) (node (lf 8120639541) (lf 1080989263351119972) (lf 8120639541) (lf 8120639541)) (node (lf 1859779) (lf 8117396142730743578656) (lf 1859779) (lf 1859779)) (lf 3522869)) (node (node (lf 12416458905) (lf 1116987273641312300) (lf 12416458905) (lf 12416458905)) (node (lf 5436416071) (lf 124807187562532) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 13289095238) (lf 893003) (lf 893003)) (lf 3457387)) (node (node (lf 88255274414891845003001860) (lf 126452293746734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62128917192783) (lf 6494001588452941152268) (lf 62128917192783) (lf 62128917192783)) (lf 958515) (lf 1008900880973791237))) (node (node (node (lf 1646725) (lf 1117005965339246599) (lf 1646725) (lf 1646725)) (node (lf 26941189365777) (lf 1035945568885194828) (lf 26941189365777) (lf 26941189365777)) (node (lf 9150593986187843141784) (lf 6789122477532624715798) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326217)) (node (node (lf 7674638256168252850316) (lf 1080962874132037660) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685050028) (lf 1022431474018287628) (lf 12685050028) (lf 12685050028)) (node (lf 108203214782563847118798918) (lf 127554087092256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973)) (node (node (lf 51129505521685) (lf 9150548925446248644652) (lf 51129505521685) (lf 51129505521685)) (node (lf 14564335817) (lf 11811971120) (lf 14564335817) (lf 14564335817)) (node (lf 1663147) (lf 118761215164496) (lf 1663147) (lf 1663147)) (lf 3187075)) (node (node (lf 1035920284480454790) (lf 1080962874132234292) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1008921229322158224) (lf 127552744914956) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8121131061) (lf 126450682675205)))) (node (node (node (node (lf 1335431) (lf 8926101562) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 1035926878798266420) (lf 15637749925) (lf 15637749925)) (node (lf 1761367) (lf 12617629710) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 13624270987) (lf 1080987064797626464) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 963883578411368526) (lf 12148170899) (lf 12148170899)) (node (lf 53332690051105) (lf 738675007592628250) (lf 53332690051105) (lf 53332690051105)) (lf 3277079)) (node (node (lf 10182836931263069331460) (lf 963883575726948380) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11953832472922519257092) (lf 1022413882503069718) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454227497) (lf 12617826342) (lf 62129454227497) (lf 62129454227497)) (lf 3424599)) (node (node (lf 1297054836503805968) (lf 123151745237038) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 100344827939109294114947084) (lf 15235481688) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584210991) (lf 98965106622492))) (node (node (node (lf 1105927) (lf 131950321729594) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1117005965339246650) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108004270018969750) (lf 846761402273316884) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 136904835801273)) (node (node (lf 9961448974183116652550) (lf 136348368355448) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 1035945570495938646) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709823844560) (lf 127553684439066) (lf 123709823844560) (lf 123709823844560)) (lf 3309861)) (node (node (lf 3825410069) (lf 1080989262411497500) (lf 3825410069) (lf 3825410069)) (node (lf 127008023060679) (lf 1022418281220735008) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 118759067680816) (lf 136904835899593) (lf 136904835899593)) (lf 3375461)) (node (node (lf 11208532131) (lf 1080981565829988398) (lf 11208532131) (lf 11208532131)) (node (lf 114912858267791) (lf 81373255860236) (lf 114912858267791) (lf 114912858267791)) (lf 132507192074449) (lf 126452897726492))) (node (node (node (lf 335897) (lf 136348368306252) (lf 335897) (lf 335897)) (node (lf 6936768500368374268044) (lf 1080990361923141690) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711885015) (lf 990895282047385620) (lf 16711885015) (lf 16711885015)) (lf 1720444884563640414)) (node (node (lf 5436088337) (lf 125351036829724) (lf 5436088337) (lf 5436088337)) (node (lf 16711622837) (lf 1117019159881777254) (lf 16711622837) (lf 16711622837)) (node (lf 107598678076773038304280644) (lf 12617777184) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227961)) (node (node (lf 1269787) (lf 963864884029112364) (lf 1269787) (lf 1269787)) (node (lf 5973286981) (lf 15235055652) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1540190) (lf 811051) (lf 811051)) (lf 3408241)) (node (node (lf 125906229436579) (lf 927840484519788596) (lf 125906229436579) (lf 125906229436579)) (node (lf 62127843418129) (lf 96766418878476) (lf 62127843418129) (lf 62127843418129)) (lf 811059) (lf 1080958476085460997))) (node (node (node (lf 1384601) (lf 1008923973201428566) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 1080987063388209228) (lf 62125695672361) (lf 62125695672361)) (node (lf 14765605018) (lf 96767089967126) (lf 14765605018) (lf 14765605018)) (lf 3260685)) (node (node (lf 5570207763) (lf 113254932627484) (lf 5570207763) (lf 5570207763)) (node (lf 1515697) (lf 15234859020) (lf 1515697) (lf 1515697)) (node (lf 131407277777063) (lf 8117360116132747804708) (lf 131407277777063) (lf 131407277777063)) (lf 3211591)) (node (node (lf 10478164980977407000588) (lf 8855464070661142249516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663051) (lf 124807724630084) (lf 1663051) (lf 1663051)) (node (lf 925805) (lf 120960775323736) (lf 925805) (lf 925805)) (lf 3416479)) (node (node (lf 2751782949) (lf 9150512901047276126260) (lf 2751782949) (lf 2751782949)) (node (lf 1080987069898621072) (lf 6124994650483552600078) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16712114405) (lf 9060728878))))) (node (node (node (node (node (lf 90119) (lf 1008905279020367877) (lf 90119) (lf 90119)) (node (lf 3825541157) (lf 9150548929844295155764) (lf 3825541157) (lf 3825541157)) (node (lf 14832836757) (lf 6493974567954688507918) (lf 14832836757) (lf 14832836757)) (lf 2007221)) (node (node (lf 1006739467) (lf 1080981567239487574) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 125352782102604) (lf 11879686289) (lf 11879686289)) (node (lf 6510321693) (lf 107762206408726) (lf 6510321693) (lf 6510321693)) (lf 3260687)) (node (node (lf 10403094675) (lf 131948912001052) (lf 10403094675) (lf 10403094675)) (node (lf 12685025441) (lf 15234875406) (lf 12685025441) (lf 12685025441)) (node (lf 8781695141208057757862) (lf 12617809956) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391821)) (node (node (lf 10805764239) (lf 98961147199534) (lf 10805764239) (lf 10805764239)) (node (lf 1663171) (lf 1022435875957178438) (lf 1663171) (lf 1663171)) (node (lf 7315693613) (lf 15570108510) (lf 7315693613) (lf 7315693613)) (lf 3359103))) (node (node (node (lf 1597587) (lf 117656804573242) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 117653516156986) (lf 1400875) (lf 1400875)) (node (lf 52232641470487) (lf 108861181181966) (lf 52232641470487) (lf 52232641470487)) (lf 2039929)) (node (node (lf 42333143965709) (lf 1080989263820882020) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716796102272647188) (lf 1008919574685155406) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332555800609) (lf 972880883940524058) (lf 53332555800609) (lf 53332555800609)) (lf 3277083)) (node (node (lf 5838675991) (lf 113258154016796) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 1022435872735952918) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 8117396151526836600880) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342681)) (node (node (lf 10625756950164750401552) (lf 8456192046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 52232238784583) (lf 6493893502061884063756) (lf 52232238784583) (lf 52232238784583)) (lf 8523735087) (lf 5100503045))) (node (node (node (lf 1171591) (lf 8926511162) (lf 1171591) (lf 1171591)) (node (lf 97318390292621) (lf 1117010363385823290) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348761) (lf 6789122476433113088020) (lf 53332287348761) (lf 53332287348761)) (lf 1121531562716496056)) (node (node (lf 13892706443) (lf 94563100622876) (lf 13892706443) (lf 13892706443)) (node (lf 9002857885867424645268) (lf 8855464099248444571744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1013430876934635680) (lf 91270202834976) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408175)) (node (node (lf 10268893333) (lf 126452293746716) (lf 10268893333) (lf 10268893333)) (node (lf 7896134315035445444742) (lf 1022435873407041568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063144) (lf 8117459206319666413624) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424615)) (node (node (lf 12013887651) (lf 1080987063388209198) (lf 12013887651) (lf 12013887651)) (node (lf 1071971074416656526) (lf 7674539165976971395084) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8892402629997261095088) (lf 9060728860))) (node (node (node (lf 1187975) (lf 1026933973664432206) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 136347898544186) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272265) (lf 118757188632596) (lf 15101272265) (lf 15101272265)) (lf 3514795)) (node (node (lf 14026940559) (lf 98959939239964) (lf 14026940559) (lf 14026940559)) (node (lf 1116994424494424216) (lf 1022401787203895308) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9003074085041039229124) (lf 8560181050895361425440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440955)) (node (node (lf 18143888236565) (lf 94566456180780) (lf 18143888236565) (lf 18143888236565)) (node (lf 13490512069) (lf 1022418282294476848) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 120959433146436) (lf 1941707) (lf 1941707)) (lf 3391859)) (node (node (lf 8412526037914533249156) (lf 1116991671687921716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 132505178595529) (lf 12617613324) (lf 132505178595529) (lf 132505178595529)) (lf 2023651) (lf 3892690949)))) (node (node (node (node (lf 548883) (lf 1035926879268028468) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 1008905281033994292) (lf 7046897705) (lf 7046897705)) (node (lf 14832672917) (lf 6125057700878335901710) (lf 14832672917) (lf 14832672917)) (lf 8121147479)) (node (node (lf 5033385995) (lf 117656670683222) (lf 5033385995) (lf 5033385995)) (node (lf 16174686353) (lf 1117024657037197388) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701911) (lf 10067099670) (lf 69825498701911) (lf 69825498701911)) (lf 3195157)) (node (node (lf 801725406134829203) (lf 117653516156956) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4765294659) (lf 124807187431444) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 120957285662756) (lf 62129454243941) (lf 62129454243941)) (lf 3408207)) (node (node (lf 1269911) (lf 1035926877187244078) (lf 1269911) (lf 1269911)) (node (lf 51132727140421) (lf 1022435876628267088) (lf 51132727140421) (lf 51132727140421)) (lf 16175177957) (lf 3473791))) (node (node (node (lf 172037) (lf 125351036928005) (lf 172037) (lf 172037)) (node (lf 3959775267) (lf 131948912148538) (lf 3959775267) (lf 3959775267)) (node (lf 135804250415303) (lf 9530228750) (lf 135804250415303) (lf 135804250415303)) (lf 13872496543863466033208)) (node (node (lf 81000834017446539126980612) (lf 125353386295396) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996995749) (lf 1080977168723214414) (lf 103915996995749) (lf 103915996995749)) (node (lf 12986944728738600517664) (lf 107762474844186) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244321)) (node (node (lf 963853893275631750) (lf 117656200593436) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 56630687948871) (lf 124807187480602) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404873) (lf 7305793455477668479024) (lf 132506789404873) (lf 132506789404873)) (lf 3318163)) (node (node (lf 1843361) (lf 126450682921006) (lf 1843361) (lf 1843361)) (node (lf 52232104501263) (lf 5903624713299868942348) (lf 52232104501263) (lf 52232104501263)) (lf 16040911055) (lf 117653515763719))) (node (node (node (lf 139271) (lf 123154228576332) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 1080987063388209210) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691792317210438467608) (lf 87970862596116) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 25502318684)) (node (node (lf 2214731791) (lf 94566456066076) (lf 2214731791) (lf 2214731791)) (node (lf 1396180759429398550) (lf 1080987064327864416) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 811043) (lf 8117360113933724549152) (lf 811043) (lf 811043)) (lf 3260721)) (node (node (lf 10805780629) (lf 94561892679724) (lf 10805780629) (lf 10805780629)) (node (lf 8486466157489704943750) (lf 15235022880) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052578913616040) (lf 12348801080) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309929)) (node (node (lf 55528894341157) (lf 125352782102574) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412365) (lf 846764700271378444) (lf 53331750412365) (lf 53331750412365)) (lf 974965) (lf 94563100622853))) (node (node (node (lf 1187973) (lf 1080977169327194190) (lf 1187973) (lf 1187973)) (node (lf 11142328842871013457934) (lf 1117005965339246668) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16711884953) (lf 84672461881366) (lf 16711884953) (lf 16711884953)) (lf 3227913)) (node (node (lf 11879587985) (lf 1008905279020367900) (lf 11879587985) (lf 11879587985)) (node (lf 1414162721943142426) (lf 1022418279878557708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074083391570215076) (lf 118757993938976) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 51129237069845) (lf 94566456328236) (lf 51129237069845) (lf 51129237069845)) (node (lf 14027399365) (lf 1022435874480783408) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 120959567364166) (lf 1958059) (lf 1958059)) (lf 3408249)) (node (node (lf 127004935774371) (lf 1008905279020564532) (lf 127004935774371) (lf 127004935774371)) (node (lf 132506252353737) (lf 118756651761676) (lf 132506252353737) (lf 132506252353737)) (lf 2007157) (lf 123154228576302)))) (node (node (node (node (lf 1597573) (lf 98964973010996) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 1026919679543509044) (lf 15637749927) (lf 15637749927)) (node (lf 134155184308372) (lf 7674638246268285353998) (lf 134155184308372) (lf 134155184308372)) (lf 1040503)) (node (node (lf 13624254603) (lf 1026943869403299936) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 8412679181188222074958) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 846764701210902554) (lf 1843297) (lf 1843297)) (lf 3162391)) (node (node (lf 83417800140907063963435012) (lf 131948912148508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1017924579749298371) (lf 15234924564) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 66527500754985) (lf 96768163708966) (lf 66527500754985) (lf 66527500754985)) (lf 3244369)) (node (node (lf 1318945) (lf 5100748846) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947140) (lf 1022438076188426328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584211047) (lf 136348368306183))) (node (node (node (lf 1220741) (lf 126452763508794) (lf 1220741) (lf 1220741)) (node (lf 94569476931722) (lf 1008919572671742010) (lf 94569476931722) (lf 94569476931722)) (node (lf 135254427492550) (lf 82473304375316) (lf 135254427492550) (lf 135254427492550)) (lf 136905641238745)) (node (node (lf 94567463469188) (lf 131950321844336) (lf 94567463469188) (lf 94567463469188)) (node (lf 101716973625493) (lf 8486529212276024311894) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709890961569) (lf 118757591285786) (lf 123709890961569) (lf 123709890961569)) (lf 3178789)) (node (node (lf 3825410071) (lf 1117015860944044060) (lf 3825410071) (lf 3825410071)) (node (lf 98531217821735768226848774) (lf 1022407286104293408) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803301) (lf 8560181059691454447664) (lf 136905372803301) (lf 136905372803301)) (lf 3473761)) (node (node (lf 2617548835) (lf 1117005965339246638) (lf 2617548835) (lf 2617548835)) (node (lf 114912858300615) (lf 846758103201513484) (lf 114912858300615) (lf 114912858300615)) (lf 13577312605488510992464) (lf 123154362794012))) (node (node (node (lf 139269) (lf 126452763508812) (lf 139269) (lf 139269)) (node (lf 103915460010125) (lf 1080989262411497530) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691900407449987383320) (lf 7969822183543728963604) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 210015244697710)) (node (node (lf 3288473613) (lf 113254932529180) (lf 3288473613) (lf 3288473613)) (node (lf 11511308765289616048152) (lf 1117018060370149476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859747) (lf 101165807632416) (lf 1859747) (lf 1859747)) (lf 3408183)) (node (node (lf 14563942553) (lf 94566456082476) (lf 14563942553) (lf 14563942553)) (node (lf 5973286983) (lf 1022424878559035428) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 13960183888) (lf 892971) (lf 892971)) (lf 3506539)) (node (node (lf 99517145063587) (lf 131949851967534) (lf 99517145063587) (lf 99517145063587)) (node (lf 62127843434513) (lf 91268860657676) (lf 62127843434513) (lf 62127843434513)) (lf 974947) (lf 1026915279751708677))) (node (node (node (lf 1253521) (lf 1117005966346223694) (lf 1253521) (lf 1253521)) (node (lf 62125695688749) (lf 1117010363385823308) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832722075) (lf 87970996813846) (lf 14832722075) (lf 14832722075)) (lf 3178765)) (node (node (lf 1543675923) (lf 1116991671687872540) (lf 1543675923) (lf 1543675923)) (node (lf 1548473) (lf 1022438071088152588) (lf 1548473) (lf 1548473)) (node (lf 108203214782563847118798886) (lf 7305658340891777351716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260741)) (node (node (lf 51129505521677) (lf 963864886713696300) (lf 51129505521677) (lf 51129505521677)) (node (lf 15638077641) (lf 15235153968) (lf 15638077641) (lf 15638077641)) (node (lf 1071986468854513834) (lf 120960238452816) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3219847)) (node (node (lf 126455112851590) (lf 1116991671688069172) (lf 126455112851590) (lf 126455112851590)) (node (lf 1080978823360086160) (lf 6789068429939049660430) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 958565) (lf 131950321729582)))) (node (node (node (node (lf 1204363) (lf 5100748807) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 9150666023434607001652) (lf 12416589993) (lf 12416589993)) (node (lf 48934106587207) (lf 7305793436785970806798) (lf 48934106587207) (lf 48934106587207)) (lf 16712130791)) (node (node (lf 11476885643) (lf 1117015860944044039) (lf 11476885643) (lf 11476885643)) (node (lf 98968060313746) (lf 8412724217184495861838) (lf 98968060313746) (lf 98968060313746)) (node (lf 53332690018385) (lf 792718203121172506) (lf 53332690018385) (lf 53332690018385)) (lf 3293463)) (node (node (lf 12147925139) (lf 1008919572671741980) (lf 12147925139) (lf 12147925139)) (node (lf 11953940559313576148996) (lf 1022418280549646358) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738633) (lf 114360350015526) (lf 66527500738633) (lf 66527500738633)) (lf 3178841)) (node (node (lf 10625756950164750401552) (lf 125351036928046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 100344827939107644646129676) (lf 127558583386206) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8523735143) (lf 3892543493))) (node (node (node (lf 122887) (lf 131950455947322) (lf 122887) (lf 122887)) (node (lf 26941055082509) (lf 113258154016826) (lf 26941055082509) (lf 26941055082509)) (node (lf 135254360244374) (lf 7674539170375017906196) (lf 135254360244374) (lf 135254360244374)) (lf 1121531563521933528)) (node (node (lf 9961593089371192508422) (lf 136347898544135) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002857885867424759972) (lf 9150666042126304673878) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1013430876934635680) (lf 6493992592248802672672) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3326245)) (node (node (lf 5972893717) (lf 1117018059967332380) (lf 5972893717) (lf 5972893717)) (node (lf 118211393151171) (lf 124807187529760) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899561) (lf 120958090969136) (lf 136904835899561) (lf 136904835899561)) (lf 3424613)) (node (node (lf 11476967587) (lf 1117010363385823278) (lf 11476967587) (lf 11476967587)) (node (lf 131405666967695) (lf 82472767504396) (lf 131405666967695) (lf 131405666967695)) (lf 132507057856721) (lf 131950455947292))) (node (node (node (lf 598041) (lf 8926511180) (lf 598041) (lf 598041)) (node (lf 8707709976289488486564) (lf 1117019159478976570) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564384921) (lf 12617678868) (lf 14564384921) (lf 14564384921)) (lf 3162371)) (node (node (lf 5436219409) (lf 126450682675228) (lf 5436219409) (lf 5436219409)) (node (lf 136901614280873) (lf 1117024657439916144) (lf 136901614280873) (lf 136901614280873)) (node (lf 107598678076773038304280612) (lf 7305793446681575456800) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277113)) (node (node (lf 10404224881745549475850) (lf 1008900880973905964) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 7047028805) (lf 124807187578918) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 15570796648) (lf 614443) (lf 614443)) (lf 3441009)) (node (node (lf 125905692598437) (lf 963869282075623476) (lf 125905692598437) (lf 125905692598437)) (node (lf 101553310987325458780586000) (lf 8117396131735627300876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13651122103079349665842) (lf 1080958477495304236))) (node (node (node (lf 1646745) (lf 1008923973335646294) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 1117015860944044108) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1654938) (lf 7674674279463350894614) (lf 1654938) (lf 1654938)) (lf 3326221)) (node (node (lf 1812127763) (lf 117653516009500) (lf 1812127763) (lf 1812127763)) (node (lf 1515681) (lf 1022405085873045518) (lf 1515681) (lf 1515681)) (node (lf 128108608413863) (lf 8560081973902582349860) (lf 128108608413863) (lf 128108608413863)) (lf 3227975)) (node (node (lf 10478164982626875768844) (lf 1026915281496997932) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5302231115) (lf 124808529936464) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 14496284760) (lf 7584194637) (lf 7584194637)) (lf 3441021)) (node (node (lf 3288670247) (lf 927840487741177908) (lf 3288670247) (lf 3288670247)) (node (lf 5839151171) (lf 7305586271203111387150) (lf 5839151171) (lf 5839151171)) (lf 2040053) (lf 98964972453940))))))
set_option maxRecDepth 524288 in
private def p24878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f243f4828904c2089c3cc82e90dc61e243bc865309121faa363c5830bf20194039801503e23acc01a80391d4e3b1c1448261044e15bc2e4882b07d21b1c6ce86e30f121de432984811d751b1e2d38617106e207441181ed06fe1b1a415c5a70b0617e43c3882a9d9b07b427b482b906e20ac3d084870c953b2e14482669d93169c3c34ebb806e00ec75d4ec78bf200ec3a387c90f961f646ce85830cd13a9e01d8747115a1f8c1448cf71d56143475388b29d8b194c2408ec38bfe106a760c5f70b061932759c4d31d653afe264873d0d82137c1208ebd8a1a09cc2e246c38ec61b0a75dc46908293ae60b68b2c9927324c622816d17953ade2d683e9079136761168d9c9d6b313c0b68bd29d6714b430f8c0e9d63313c757cbd302da326a756c5ad07d21722755c52d1bef16ac2e247878c9a37dc3c347138ec61c4a754cea9179e05b464b4ea982ce05cc5e24ea78b0613242fc88471d4e1fec116829705d21b8c3c4873d0ef21374329838d10bd19a633486e29d4f211c3fd822d052e0ba42d18e009d3300dc01c8e989d4b0a7c2f64ea3845a0ba2750c22b1bfd33e60f68cf89d3f13dc73782e89d3b15bc2e44e9b9bea1ba2741ce8300c533de01a80390b8a15bc13043ad8452161c0e783ac981f16ac28243ad8c2616940f68c0f19ee0eb4363474789a23a6a388c7470ee61c4274dc5fd0a6e139a74cc2dd05853a5e22e84368e831d8c3a04e9588d21062340c03f0eea1a0405f4e938d620692748c59f09e919be3b5866f00c5397e72f80628e7f1cfc3b9877e9d1f052c0414e8d9cd639a43214e8b8e3e1a5e3ba869688e711cc0414e6982aa39a23b3c77d0ece177a744c19f1ce339c434d4e878e421a3e3bb868e9d0b0d7422b4e839cda19b2740c6af034d1a26368872f0d1137be07b81288cf337bc33c4e7f88e639f61f880828db31dcc36c4e7b8bf61da63b987690bbd39e634287238ed61c8a73bc6ab1ceb1dd43404e738e4639c63b586ae9cdf39443744e6d8eee19e2735c1571cd303bc0414e6786ea18fa732c0f10105225e33c87770d31225644a889701051b5e6d086d69cc7115c338c0630ce21c9272fce5f0cdd39863918e5f8ed61c5a457c8ad115e020a72ec0e70105396e0ac80829cb30a3c14680829caf08ac11781d08e3b1dcc38e4e5582b2087c07980829ca71bbc3754e518ec61d22700c5611c021ba23c3c7870dc6393e32b85d905d139366e587789c971df439a470d8f121c32701c4cb1c053926309859f0ca9391e19784f49c8b12142c680a91b7d390e35586a38eea1a8a720c6b11c7f19c403146dd8ed61b7271ec37901051b8639786e09c77116421d4e3989fe152a71bc5990ca91d563aa85609c6b16441c18e288cc7198c3bd4e3387a216ea718c5ad0b851ce630b86588ccf199c39c4df380c637cc16b4db78b3236da717c58b1c461952716c5a71c57185c32b4e298b5a15da1c2c385070200aa325c64b1c4f1b94712c6130b3e195a27cc4cb09f1388e37286509c43085c10884e89c3f194c3a8c5610ef21e243a84e1d87120e1c0154e1b891611ea70cc50f09ed385e702878c9c2b135426b802a9c27185424986548e131d8c3844e118b020f441bf80a90739383e2dc8e0d8ef61df43ae4e0b869e1d6a704c5990cad381e13b85ba8dcb37dc3c346c7899615843a986630d8e1d143c5827109f20ebc32e46698cd21de4326466589961b9437486630cca1b1c3a2875504e213e41d685609c0b1dcc3a34e03865e13e2700c7630ea937fe14c82e89bfb155c2af85bb04d20ed26fdc22d1b1137e62be864c9bef1e243bc4df58ec61b226f9c6df0ce31d6433844fd86260d220f9c04b09fa07ca163c039042206f40f342bd857a179416340b3806a094c0594df18d1e37be3bb86ac9bdb03540ce4109821217b26f5c36907760fda6f4c5e9086d379e01b81510105339e27f836d1bb933860de81e499bf337c673835319c1337e1ac835f19bd37960e182369bbb012c6ee4de3809608540414de1820e048a6efc10702a2048a6eec1f500520d2a6edc04d06da020a6ecccf50b6a33b26ebc03501651ae63bb86b89bab084402581bd03e9001e025821303ed000600680070002018c198866b0df71dd437d4dd385c60b940414dd186ee020a554caa90ca61de433486e30eca0ba42ae85de9553154c2ab85df05d21da43b986e69513122c23484c08eaf122c6d5470b8e161584333875693a32b6c24b8a5d13a2169c1168dc702ba363c5448aa89b9f058c0b2802a9b9b363c23f83870691372e3c486e29b93169c1168dc78532185c1788dc59b46195a544c3f31512370e1e784911af10fe66d684ac87e70fcc03d83f89b8316946db4dbf879e0dfc1ce4dbd8aea11fa6ddc33f0055367e2c68d9e9b73169c116865b1b460bb26cdc4c90bf6161c6cd4db78c2e19526dac4d109cd36ce0e58273048136c616e82c09b5f0dc431f4dad869e1cca6d5c38308f136a6240847c9b4f17e46d2c58b0c99365e17585d51b2d368e3c58da18efa1b926cfc0a90485367614b82e89b37073c2704d99879e12b26cbc2ed0aae19326cac3730a99364e16a862e9b231a043ba87149b1f0e0c23f4d8d8b4e08a432b85610f161df43a94d8b8be216243264d8985320bba1a7c7890f0d0c5618a834e8a8f12341bf832f076115162a280810a8d) (q (ReplayFast.packedGroup 6 0x17b278cc5af0c460d142814f1786f2153a78ac1cf0bf6137a789c60d0ed13c462ea8f0f8aae0bba786c5570ca525f62c1858b12f90e161c285769e17194c784c6e50cb13c1e2318efa9e0b188c2f645098bfa142277fc5f91dfd3c0e2c48a7c9e0302440154eff8b16194a77ec61f1de93bee3108ef49df317e43294ef78c2e184456f4ef58c020b743214ef383c213a2778ce170d913bbe2fc864e8bbf177c3bc4eed9c820672775c5f11c8d36c63008db09dd315d41314ee785320baa772c07707f9096612c85769dc70784770c59309dd3b7e14b82ee9cbf08ac17643e19cbe0f8276ec78b0cc6194a76dc5830bee194a76cc1d904bd142630f8508895f3b442574ed78a5618fa76ac6e50ca93b4e16e86409da31cd43998663069e194c2a886549d9f143431f45098a56140c28485631d93388476481f09d9b1b943264ecb8382078a764c1bd09d13b1e18983469b9b120c72383cf1b9a1e0a762c64d1c9a0baa75fc21703e13af60e281f08df30c7437c80629d4f0dac1b6863e8a7b0b7432344e78a7a139a74fc6630edd3a661bf880e9d2b056423a4e918446152273fc151024539a608481228eb3083c10087589caf180c6da471d88d2191a216c6190f1e1e34728871d0e9e10b428684410c8d391e2418e1f8b12194a2a3c3cf0a8d37f611686531bdf39341764dcd8cce12b2452c48b08f1203e1168e1e8f1308842a446bd8cda1af4141477d8b12120c3254777888a18aa178c22d05e10f0e2b683c28eeb0c4c1a547738cbe1982332c5a90cc91dc62d48dfc8ed71344407476587de39fa273c4d109cd1d8e30c8e468ec301346e645478b42151a3acc4cb11491d560208dee8e9f132c748474d8b223b2a3a5c21f1cd11d0e0188e5689bb132426e4117805e045a27ac4cb09e9074e01881d283ab00c40ea41d18062074218ec03306390c7e019831e815f00b405740ab805a02aa056c02d015904a60208128823700bc08d40bd807e02f2060c03f018102fe01f80be818700fc061411d805e047208cc02f02310cce0228332866b011419a4331808a0cc219bc045066d13de26584f68e0f1df438345df8f12177a39dc7890e851bde3ac86f68d771d6435d467d8eb219f2398c7590e991b3e3ac86ce8d0f1d6434347198eb21c62380c7590e011bfe3b5874a8deb1dac37a469b8ed61a6a377c76b0dfd1b5637786d48d8b1bbc36246a98e761aa2397c7630ea91ca63b1876083771dcc0dd47278ee61dc2369c7730da51bb637687308df31bb437c471b8dda1c9a381c6ed0e351bce37687028da31cbc3a746bd8e5e1b4235ac72f0d7900463bb80108ceb1ddc379465f8eea197a339c7750e51177e3b285de83771ad40dd40638cea018a336c67300c519ae33680628cc319ac03140118cc20042375c6eb0dde1e4c32e4e198b2e132c70c44df8992137a270c4c909c120162c88804981f134c60741f3842607ca059c0eb016538862688e2089fb013427e4e138b4a384a670c21119c1379604f8de49bbf00dc6ef4ce7842e339a6f0c0371bc107c602581f083eb012c0fa41f9809607e21a5c04d06950d260268348868f01341a3434d809a0d3218ac04d062907de02581f683cb00e40f240b7806a02da05ac0350169072626b81c8862f135418b4123806e048a064c0470191142e269850a825f012409740b9806a02e2274c4d109d113b626884ec8a13134c284450789a6141a282c4d30a09140e269850283c700e40f141e78072079a192c03b064913ae26884ea89df1344277474980721d223a3c58f0e8d392e23484c68cbf197c0084daf8bfe190204ec09d0aed33e66a18d3d0c5234aa67bccdd1aae12ac6ac48a58b3e13da42bc5e30bce18fa41bc5fd105714dc31f4823809a10e2407c4d70ae6079c130480585161b1a273c5fd1b5e139a3ffcca102d22f723edc6210bfe1174321477b8c4210ea324c5ff1d29191e32385e10c9111ce23884728ea717fc2f6474980d600740f346e38bfe11b431f46c78b5a0fb42e4438d8b5a15041f385c280cb060c23f401780761d1c01b8065002a00e403980170c020b7474c82bd052617a40f882f30c823acc286803700761b1c2c5838d04560ba437186e90f121d8c3bc87490ef61d4c3f9477b8ef62294364c4cb0d911dee01b803b0ea717dc329873d8902106a364c5a30c363b321c6c58b10621fa441b84c90bee08a40f685a30c3613dc3a187450f121df439e87790ea60e3426e46c78fb61f243e584cb0b46186c0f6822d1d3d15862fb822d1d910e363298561071a2072360c4b3075b392c3bd401780761d1c032801500e607c475980170fca202c3ff880f0992160c116829905d207b430d85a30dd219943b183ad1009005e0328073002a07c4759803b0e8e1b1c2c580170fe620c445282291b3a132c0f6861b0b461ba4332876310ce0eb636487490b5a09b475e84f6802f1b1c2c582950bf200dc01d80170fd208ac17486e30f121de476240178d8e073c26480150026162c2fc806500e607c4759806f002e00e403a82291046367437187890e7a1b043bc8ebf09c2090c32985ad072a03241a4885710960eb442f4823839e3acc01c8cf9106d1b1e0328073002a07c4759803b0e8e1b1c3f988310fb222946ce8289099607b430d85a30dd233dc3b1850d0e9213da363c2950bf200d401c85830d8e) (ReplayFast.packedGroup 6 0x7d401281c50e4210d46ee812e8e4301146138043182a052c0fa80250d2a30ac6ea8c11001217fc3018f9118361044618836d0a95104630185ff115618a4611881508220a8c5fc4695829a3d920a5c043182a37546088045184e020403e814b185610c41a58027025d052e0218c15042a306c10b8c3100fa002422086290c8e20541518bf9009f04140914009808630540228c27160e181c0048435038a07e40228c270012010c60a8431185630bc34a84ff068a30c40278215183618a44218875117e1fe411684910b4a371c44f805182ba386a027c045184e002430380510862013c6068fef183606ac3cb4051808630545838045184e181c0048435038a10c403e814903ea013c6064009808630540228c2700123d240a5814d1bba306c61584ff0c5230c2004c2a1001201447a481211fc22fe4390868f02353d267a48607008630540228c27160e3fc27f0c05100aa05240a68c0d18563f8422b46959e92181c1508043182a0114613800900a22c1c3138ff317f2046c34a871b1fea339c7f8814b029a191a7fac045184e014402a841d0862114c6154ff3820a051c0978fe38c0e10d415687da9e933f8c0228c2706d60d9c7a44fe380fe181c0228c27160e04147f98c1b055a3f8a7f9c045184e0dac040807f00f6181c3cb4e39842e38e2455c62909b622aa37bc6f70e49203615184db10193fc609780271f3214041a54fef860a30727f6c383078d1e5e0218c15008a309c583879703ea00940e28fe3886a04ba3cbcc2b008630540228c2700922c1c27f85011fc630c47cc8629025e1e5c19e8082886b10d42f6404f808a309c58384350bda10746158fe10086305427f8fe31862013c3148c1b1f220aa460e404f809e014402a84551fd71c8c7f4c6af0349377603f807d1bb93f9e10a81f49fcb04140a3812e9fc713fc280863e9fc312846174fdf80ee0fd27eec14702962fe41518c1a9fb706f40f1498d8bf217dc4c64fd9829e048a7ebc50b1d7e140a7eac4ef043a36d27e9c3db07aa26a27e8c1531bc13f3e2e583090c8d3f366e980830a86191a7e5c45d1df53f2626986231e351a9e34386a68b9b39642e5c5cd0ac6172a3b1c4cb0ec53a7e3298e9f0c551cee39d87789f8f1e0439485b69d0319bc7404fc586fe0ec27e1cecd0ca93f0628c862a91bf1e34393862a91bb0d3c72448d58cae156c174475f8e4e1d7a191c3230bee2372216c37306490c8e26888d511b617bc2f888e308d2122c3ab841311ae0c8c7e0842c91b314ac322442d91aa236c2f888e308d2174c32387db0a56236446f832f11ca124c2168e129f83235c2f788d511b617c447184690826105c2fc88d1055a0ad42f686210c3e236476388df065e35527dfc58f0a6e13a415b86469f7b0c641cb48d591aa23927ddc5990afe0f6c2db48e184560ba246ac8d50906162471188e09d93198c32848e18bee237426885f911a217c447185cf0bde3eec7248e3711be2384295858f1d923aca7ddc7990f36123c24888d911ae188422e8d8f02ca1d4c14d8dba918708ac4614fb98a1a09cc2dc428784be099414380b49f4f0e1c19249b18aea11e24d7cfa70afa194432684890ba617c42fc8987135a26c43ab846905ba26a47838efd135626bc709832f092610b27dbc57d0ca13ed60f0859304bd3d2e7a5878c9f670d3c32b4fa79f4e15f47d8c4830ca13ebe24386509f4f15f47d34fad869e19527d5c5f90c993e9e7d386509f53382c32a4fa7890e2352779c5931de53e962408daa93a327445654ebd8a6a3af428540178a86005c0414fa387e60ff407383ca821b04347d0c6370c6217b27cfc2a303a13e760a5863b0c6a3e6e0978f99821a17b2345c6f30d153e5e07b811a8d271b84349401d844600727cac60303b63e4e2c984e89f23052c10a82e689c7138c1924e3d8d1e3e3a00ec01d002a056471e45bf86ee0ff42dec5bf0b7a15da7c7c17302313e3607c81670231018631e83790a963e34277405d8cea1a3c030805d0232047400781cd063d3e3631e8f770b1e152a7c5c60509dd0f2637986a087870f0c1e44f89895635fa7c3c07d08e93e1669c83af18313e0e07983fc9f0301dc23a4f7f86da0d327bec5e1082d3dee0ab84749ef316d46c34f778c7a1532340c08b0d01383e2be8e0e9eeb0d643374f73840e00c402081371c7d3dc623a85ff0c3e17b2204c4090bd93dbe1de80c89edb03dc08c4f6b82323ccc3aa4f698382079a7b3c21103e13d96218812e9ec718f41734f618cfa04627afc09301693d761a4852907ed3d6e04380bf015a3d6673686829eaf045c79981288183021c06046a581fe0584094869b0d4919de0b086a30ced393e1a78dcb1c9d3d5632b8f539b460ba27a8c0951e9f03b405a4dbb887610dc0968dba9e9b08640f34e0f9c1e194a7a5c7270c593d2630384189e8f154432b4f4581a2033c6654f43811602fa7a0c0dd01a6301a79fcb8716c613cc5cd4f3d8cda1b442934f3b8c26389470b874e84df08b4137477586ce1dd2127c24f03c93ce62fb864a9b5b36b42584f378b1619426cfc6c31b3d3cd607480b89e671a3c34c4f3181c202e2797c5a70cb93cb61048e3e9e5717c4327467d8cfa1a42792ce3f1e493ca62d389c69e4f182c32c4f258e4a114a791c5890ca13c8651d83cf145d3c7e2208ece9e3b182c7854f1b8c0e))) (q (q (ReplayFast.packedGroup 6 0x18063008fbe80c3088c030476b8aca1daa821c5991c55408e09e9076829301240a4500f827a403a80ac0d320293f6e0698fda86670d7c1995011827240425c5c59117153e3e09d8f8e9eb703347ad4f9f82723e5a7bbc2071f3d133e1118f768377133c0dd4451829a1142271c37709c513ee1b684faa02f055c8114f6384463d8a7fec373202d3fd610b90429fbb05a47fe47638b421d8a060c0cd0181093e10c824e9e8b034c7a24f4181be3d023acc6130eb125f62be897c8eab04cc3aa474f8c261d3a365c0d105023f743654009807e0022771c0e11fe918163028ee29d8f0d9c76344fd86ce13f2670c03919c137166e28dfe9dbb3b747155067853a419a848cecd1c55423e72987850c9d42362a885571ea9396e10f8e5a88a310cc097444d889a017c228508b81da02e2844c60309d9014e029844ea10f010409c866ea10b080c26d81b703a502762fe84e881370394064809b0139420e2b383c6a1030514337507f8b22171a83ec0eb20a941ee06680870756128c7ed8d9107bd41e62e08f82a0ef0a8c08e507581da3d7a839c3951eb5097e2b1856f04bd41c6141906f8d9e1ac25cfc621087d02861108b9e813f028404f8576a0db180c368506b81e608842e08290a0d303c41fe44fb89f60eec1a45067853600aa7b3c1bd1ecd399607383f48293052473246d785320b4436b82e88def1bdc18e506586fe0e5a831ce0d0b75418677c82950bbd417e1b48348a0bb105420986071bc13e0603d8f80a0b71e2c6d08ee6a0b3076c0e450578f021d0427050558126375a829c57d1f5541462f88fc2a09f1ccc1a78e12a09b0584351868ca04f0d6c18783a7204d3db60998f6c9f933f2409144559c7e1c9422a46d18b1e13a2292c6d10a49412e1c98179010e0334056504989361252823c03306b638fa33cc679015940ee1b58082a02b022c80a4e8786d20ef41a3445382323a1c2294267811240ea12ec25d0ad2099a822c3c906691bde37b844e9ec705647b1504389fe07d2820c16d2071078e0f1872103cd40fe07480b4a07b37c40ce503b81b20e440565039811202b2801c13b200540de1c790129d1304d47448128a06b088c0415033810e033405f50318a6e40be2c785c4a05b0dac1a3500381ee400a815c10b025d40a604880e10169409e21483309bb708746ed5025820a1a5238bc3df0e2e1c5437a8e75063a003405f502386ea12ec23a4f75808a3dd20e0c1c1053d0ae6009801901050aae15c82ab0bd91a4e349811ca0430e54056501f801602b2084c1230bfe042280ec6210c3e0d2a37cc045061e1be280dc5af0a093e3609d8f8ca0330ad46ef4095812a025c2bb501789ca0c927edc3ab017d08461088fdaa02b0ea405f500184d602f2615c02f20010cce18784f306650efe2c88c2a87730ee41df8576a0270d4c1878331063a19d437e5011884a04a2807c0f90546045a806c07d00fe13fc2a64e73833e39cc2274f2d806204e402083651e59402e01180c8a013088c10d84e8a00f11742ff8418a00b04cc07b816f1ed500163808e3f000a0cc244fc0db113d026e04d80c8a00705d46e8c19f1be204625cfc0f31ba12e6e019835d1c7d2c3e5cd84a1173d2a2e5878b78942b033c5814a138a1e2a2a508c4d109a6284450a85131425400671f869102313ffe71f86290dbe0b5a7fec0d5011202aa7a6c4d109ae3d327fdc0df01a22c0a50fc1370d79286e50f8a1a961f2c3c1518b549ff3039c04880b495eb035406e8af49fef006403380b4856f0adc3984ff5812203227f9c69d02513fc639786e905dd3fbe0948e8b089d3fa628985191275287e2878a1e9fc3033471f4f9d82d23e72027c147009d3f7673a80bc9f3b035404480ab0cf319e40cf473189a2135c3984acb9f3a2b1428c8aca9f3b14442898ac69f23007c05a4b4189b62d027b2c13502513d26022804116453c3e06d86bc9de702d400f81229d4f179c21d4e67973a18a45bd4e399b463672062c0c5078d377626884d7043a079a615c28b0b911b46368866c98232e745ca84ab169d2e661b7832497170a1411185c496670b2c58c4501806e1402594c93f1292143c4a24b1186de22aa57bcda105d51b3600886cc917f22fc5a48af702e605a45888fd1166522fe45f8ae902d605d45738fd115c522fe0bb817102f22cb47e88b0a915703b41fe489f8cde3fa243ac0ed07e9210e2f385e306ee399a40ac5e70bc63a9a406c16502c63852398c21b03cd19c65c58b99084a2ca2280c10701263852208c7810ef21ca46e58f0f0b6d10262cc860b0cad0b1e3028ef282970db471c40098082002460040558ce2113a029c7010e49002658380450086309c60a814b09fe140420480090c7e19042188f9c80132c1c0218c15008a309c0a5850108123e6400486951855002616384d90012010c60a8f9118362c1c0228c27029614042048f9909fe30c4278805500a618a429287310e4a3fd47f0812e858f00240218c151f22306c5838045184e052c28084091f3213fc61882c7182210446158629102a3f74151812317f11fe60e2829e8823010c60a8b07008a309c0a5850108123e6434a4409808a309c0218c15029613fc618850100122c1c2f285ff0c063e441638c1b182210446158409081a308c4068bf88f2f0b1c7ed87218b2636d20a5c043182a01146138b070296) (ReplayFast.packedGroup 6 0xe8c20984fd087211e423d8fa703020dbc25f4707945a298476e919109221c1c52f860b1daa3baa383c6211dba12441e7837f0b12464422e8905086e1c1c19391829dbb28e48cc8a5d1dba2984526919d14be188422e843b031e363a8ceca2d0be2120c892519b8c0613a28ccca610c2e46448cc878b0cad466651c86631f4a3b6c52a882b232f297c2f88e1f145920ae301862108ba20aa783c15701060dac1ba83c29dbb258c52e8a6123223c1c4f185f91db93c1e52e8a6123223b742f88f0714bd46563bc9065869e38b24b1ca2d09122412383c4830e0e198c8328e451dde3b6c18c8962a327117421d496392c6295430289e2a32326842d38a60817b021c05e518f84a641f28c6c48b08f612fc8c5c14f1bc12f365e68179188d46262228dcc8207040c78951879fde000c02a51859be2047285fc173217d3efe0688fbe9e8f163c7a351118c26444278ac5871e29133e1bc84cea0c317e483051838e1e0ec28c0c51115a91d9e3b38ee683470a640d1916e9c0308b4700916ea1930dd41fa48c3845a230a332c1ed0cc93ed672890c89ea307847da825f1ea21d328bfd0a5016e0e2423f470b86fe1c2a8bec3cf20c91d7e2bd85191f821d7c8bc517b9c9a45ba8bcc59b07aa16da8bbc5970b6d45d628c8940a2e7022c35251719db61cec84c516f85323a8a8b6c57d15213d5e07b8f569c6715fc71950cd8b360f5486651418c46450239fc73f0ca541fe28683cd20fd45ae11981f0a2d30c4c19251678c061c82703c3db1c0d45962cc85b6a1f305746c74fc5879e3f127a3c5ab21f11dbe2c4858312251db63b7876d0cc60d3c7a35163a0de06721c2c5ad070941de2f890769fdf04e47f75161808601041684fb9858e3ee47da5157882e106c2338324a1bf162486f4585899216148ab515f85323d528aec3250835456e14491598b223ab28abc5a7045a1cba898c5f305320b540e788e122621b9a849c5f521253f062f98fc094db0f541ed8a6ca2ab0f6c4f5515381b63bb28a8c3e90985453e8148194a28b0dc420d4f519ea2428a242c3cf090a45146df514d8876452e31184fca29318442f8913aa28f144c3b1514582d212c28a1c15d08f536662488d98a2830d1421f452f845614ba89fd0a30b8a14c473e513b853244e6846864d227244ea297c5991b89141e2b3856d0b89094603c807705cd091612282510aed140e7638506867b14bc31185ab067a140a89ecee3032943a631585b7088243a21a1c6231e0a0d0c21b513ba11a3b3289cc7790ab644de6e58dfea26b08b487f4f0589a63c12899c6ab034144662c885c4a1ff0ba43b3ce4d0ca515662d591188aa71d9c2a9855921fe194a83bc59920ed44c636982a4a25f15f432945df8992177c76d512d867e0c5a895c5990b4a2a8a1a1c29b1c3a0d0c6e75129845637120d1c1ed0dce1b6416641a1834201640d14f0d9b42198c78682e8a233163c88c512786ee0fd2892c5991db9432686486c8a247085c0fb47678ece1da43c5877f1e8d43163058e368b0308ac2c090c4a243024c81f511f852e0a9a88ec2970c163d562d3822d1ea9446e13b85b8a23314a42e251178ade098a7d9c5a71f6544562c78db49e8f3d1c329509fa13a427c23c51138b22098a888c59f09f137be6f7864ea21f0a5c1784ac58a322b12885c57b0e5d426e265909a93df442c4f7510d9ab2357c3148d44a21728341e889faa213132c2d08750855f0abc2f650ef8876063c877847ea20f169c32b5105869e102287ec5a721f9440e2cc857d1d9944062d390ff9f661de287ec5a51369423e8478d9c815f021c06680aea1f733c4634817317e143e629485c6a1ef162453d50f5a1623f5a385c70b20c943ce0de82609e27132c7894db38b1e171c6d984e8a1e314342e346d58daa1e12877ce1d21db15c42f6445586ca1152862d0c505dd387614d8e1ca1d7419c2f650e9879a12fa873c4630ef543961b1866ea1c7187c28150e18bca17a432250df86fe1cba74cc5890b523a6286ec04b009a142a86dc57504c142f62cb90bca1b314341638a5889ef165c289860d09ed435e73b819e8cf3022406a81690cf1435607c81168c5b144c306862c8d671bb43594ea5804e00a475250d387a24192868c4cb0b421cba867c59b219543362bd85190b6d432e1e885b6a193143416341d9853608cc0ec50c7807200d412e50c58bba1cba861c623181d43061bf839e98bb31745f2817319b542fe0bc8cda9c67166c71950bd8a2616e285dc095016942e607580b8a16f14ac85ac61f0a09018e1b080630e060f7a859c50d039613a2858c04d068600aa857c56d08fd42b60769054a157144c56950a99faa15346da50a79c4213a46ca84eea14b024c05b50a3851216442e44ed984663b6226fc5830bee137a70ec29d1c3a11fa850c3410781427e1c4802aa13b0e1c23c41d983b207227a5cf4b0811426e11685a31fe1426628886c8850f008411982868d8b1b143c24ecd9d9a195a73ec3ef1cf9425e7d58e4d1b39425628786c891c30a5c470509385aa184431640178a82005a7b8c4d31ee13b762be8edca0ef15f484846f786ba1bda71ec13b1c79374609d8dd088a704fc22946f986a61be2002c04500093af62f48ebc9ebb0da47ae4dc58c2e3712839c0cd20e53a2607f8e88a0a3182c8285001893a400a7dfc08b2001)) (q (ReplayFast.packedGroup 6 0x471e2b58565060617228e2c56b0aca17225becaf116fa0e445bf51c383ca0acc1314eb9842e07d2585ceb9161547062fb8dfc96a72d9c5a9823f15dd46fe103820b16a146f637d8330a377179c2f18642a3730bcc18551b78416036c14151b589a61354218834aa36716247d851b1930614444c04b4196822cda39fc73f09b946be2cb859b155546b614b82a4a3572d745bd82a3162d466626884d3231b01ec03c8548a157134c85585190a1e2b72855c4d109a642ac56b51838b6a2dda126c4d109ae093489dc21903c9442e32183790f1143b61bc8548a1d70dd41fd50b79446285c2888a1c8adf15a42b785c4a107035409d81730339417682e8c9b02e22f4a82ec16b02ee2f22827d04f189e05dc5de504f82ea413a72ec3751cb9330e6618bd3047e3342827c17917a53ade6788d770946360a6cccd3b1a1608fc5f64c2f8ac6420a52ec5930a56027241fc45d0c7d209e2c485f10a263f1c70f48218a82150c04143c590420f14416875710492086413883f1042019c03683a307a20fdc6bc804d008e278e61483af1ad921162f88a5c904f21244108845008e01341e2882d1d6e20944138047009a3adc41288dd9af235c41d48c2e908b011c02683c5105a3adc41284b5109221146c184890f4921161e2882d104f124c22c8826878b01340248849078a10fc31186210a4a21142f8877d10410f16424849700d201b4220882708ea18542478821090623744128383078923768278d98878b20b4033804d0096011c03688210906278c1e283cd07fa12b4759873311ba14924f1c5950b5a19544f1883e9dab169476a503b86d60dd41e04f99a13a373c23d4f538a5a438a713ceef0daa0a9a6edc0391bb537ae1b586950862009c1a342878b26076c1434dc38092013421f49b19c36122c45284591362159c2b88deb082e10543018dc2897f299425f8a4f091e12445228a3b1b56120471386510b1228ba713c3831b1e465c71385249c070d3c71244bf891612fa274c6c90a4912fe41f883d14ca1d5c51d8493148a12fc84e847b1b9e11e41c485710aea159c22c86030826105c6f588e120ce0d0c0ee86210392460c2744deb88b2013c6f0918d087201dc1db44bf88f611e441f883d08b212fc6e18413233241726e1c45908f63e9c03f83671bc244ec20b44bf88b211ec23c86070686104c7d384fd06de10e40c084be95bf42dc2c9852b1ece027256cc421084a323a55fc0b50172164404a43b786d237ac1fb83b70aed2ab6026903a951f082c787494995be298c24b8949151e121c7018779069e2afc55683f31b852afe55f8adf0706363c8cb8e2515b12afe56f8a63157e123c547848315be1ce43728e0294c7298c49b4f1589fa10e274dc5a31d353bde1158e2b8b4e1e1a531c48b08f6298c56f8ef7114a057414c8383155a169432b8af70f15380e3288589151d37fe1b4834a95a314343b14aa98c32380a470c6070ae20e24875461ba1da11fa0d1c61b0345142e4708da31c250d162698623068a16bc8a085ed0a163e643fc4aa584ee38ca3a8c4c92215177626485830ea23b022edc7790ca1175e33482ee8743176c2e885d70bba2aa21ccc3a10aaa0e6253fc4d309a2152a49bc9370b1229fa528c7411e2924de5688a51126e156c2d28aa51bfe394c3c28fa50ca124de56889370ef20d3c71547878f0e46ac2ea8f52a357195c2e78786926f46ac49b48d58c2e23528d5c651091229fa8d4c5d505dd3a6e8b781ed1d3609b28d3c21d03c9380e2d08e02a34b0e1c18b51a38912162477c4f398b063ce28d0c3831b5611fc240815d0ca63934177519f890e43fa3bbc60f0eed432e2cd90ca8477168c27a41b9840a08ec0dc81d0837f06fc11b519d9a66136c68051998bc21194095843aa32f16bc1a29141031a0f2a865c5192195464612180d7048144fe2d285a7133144ee2f08436a18f16ac2c890c7227d444e30a892ca06b1b9432d48e39c5a238a74cc48f1ab939562448e9886830d047eb4a618c2e44ea52fce5109e92976306857d0a263a7a52ac57d09ee1cec3294a4d8b3616744dc4a4388d217fc3214a39851214dc2e54a2da18a278e1ed83f893430dac1a549638c421912482c2892225139e2c78537206220dc27385c31caa190241cc4890ca120d61bb90348e0f123c30a8e368a4b258c4828a4d14c21c1c5218615091e20e441a919108821114221844714be26844f18a5d1c6e1e3c3c587910e52198c3338edb0a4a12c24f1c905149a29843838a430c2a123c4f18a550bee160c78549e38a6e191c51682dd0b12278c2fc8f0a8a4b16642be85bb0b6e083406d85249343241452689a10ef23b6c52a8a39232e29728c8c905149a29843838a430c2a123c8c88a5d1c6e1e4433384ad232f0f6c5165191920a29345308707148618542479191095a26843bc8edb14aa465c51cc58f079a14dc2e185ad14720f3c51649a1920a293453087071486185424789a0a3231ccc4d0c34f0caa169c4d04edd87aa15f425683ad0ca52416530848b120a1d5c51c49058e0e290c2498a2d120a12246c14ed58c161952383c707149a122c3838a4d1dba0e8c23d8ed508b2104c27e8439030213028c1ce211b293b5676a860314a93b563838a4d1dba0e8c22c8ed50bc210dc21d84fd0256122c82e847a9dab1c1c526848b0e0e293422c84d91dba) (ReplayFast.packedGroup 6 0x1e2a15ccf190a49093e3318e4711f502464858091013317fc48440918c06240c03288ff0122241c04c84930eae23f204cc5990b064142048c1af012223f41f49151080a1312048c06511fe180c48185830b4a124c828406588b206bc029c48b0981004e009805320ea2a62029c0650026014c04c892b006a024204cc05300ca004c01a83c1063215ac2f584d10aca135c2f1841902ae024438a824f060e0b0c545809921460a342e183790571026638a84d109a62d642a284dd160a034c5c9405380ca004c04c80cb1f22053c2f584d109ae178c02981230e2a093c18382be81330194009809900a624ae18487159ff62c040698b6c8133004c0658f9080a700d426b84d51e01004e57e801300a6035c0668b010bce17ac2f180b30132186a059c3c10632178c20c405395c6004c7538dff15fa033405983c106321344269878900a62ccc1848b1915fe2d1c5a691811686109455b8b4103220adc584892a80a702cc59983011641004e57e80d9172a014c57e80d7019a032c1ba806502ae29d4580804723a62b941fd871515ce004c06447158bce1c52573c56b0aca20842e24ae5878229d457e80d7019a2c048e98b6b061e2c7402d83a316e610a419890130dfa0e54053868f16e23db42038b0c94eb01940298afd019a29d48e98b0694eb0c243c483750bce178c3208715887e3dea032c0b3169d014e57e80d7019a036405983c109a6014c38a8065097637fc25a8b1916762d0c5a48b4b0f122ccc2148395230229d238acb950bce12ec57f91d3087d014e2f3843b15fa035c05983c10632178c38a8ae315ce014c5728b1895cf0f042698b4716de12e43c48b330ce22e5c79f839514e9014e24b80d70166016402d83c115ce2cec5a1878916660c3c212918100a60cd2573c3c10632178c572c4b908252b8e57e8065819a03640598b4500ca2c0a570c3c10632178c20940658ae2019238ac49715fa033406c805b07820c642f18dff164a2c0c5c78b91085a2cc404c8418885b108c21640b380b60f0406a80cf238602cc57a8ae10f122ccc57d8aed23a62bcc18784f30e2a2b945718ae701fe2dfc19a83c91ec92dfe8e98af308522be2571c3c123a62bcc187809915c62be421490450ea91c5606a80b3019e064c57040b3a38603748ea871501662dfa8eac0cf1ff22c1a8e9c3bd20bf134c26a905e8f130ddc3c451d1861e0cc28e1c0db16ed06860d08f8c96a307ec106820f04122d445b34e6181aa19f67c6867d1cc1460e07c8dd0a1570d6471f41a18d1e1ab40d04b518ae613442b284d716a2470c39850818cd639b4730c16920712e160b38b6181f230aa593c36107be39842274a97834e286e837827e94330d5c7404a15828604d45934a11808a010c5b0471581ba285226ec4d31422286c8558519143110b607f8fee87832e14840842d0e2a15ac5c285e70ae2134426a832506ce10dc1e08b8d172a2e745d083a709b910b638a84bd085a2a5a565d1831745024626b84d50121061e1de84fc8123011c048802b0bd6061c0c1810e9437134c50d8a10952f15942b585c310ae2e8c54b8acb126d1c56201840b0e29472e8a488e68f8b1e948a487c49eaf04cc7ab45618b0e15823ceca8b0f391b2e04386caa103472c5c246a588521a923c4c4d109a61e225c3c35721011e262e087888e2b134426a85e3064a0dc420b468187be1a0438a4b239746460c5ca44dd8842127c26e4a998bce17ac2f1861a8e7f17dc2c1873e952f2e545d0849f173913765c291cb0806120426e46718ce2298e531842108462c8a531cb8708522c9a26ec56b09a215942698a971532160c2fb86530f021d0426e850d0a1e14442e1885714c510b626884d50859473e2b884789eb33d6405551b586d646d28e6c5e723930124026843c9e03011c78051a7860a46ea8cfc15306ea11d2565c4d109a62b2a8b1c2dd1bc144ee24e8177026a067a04cc047013137fe26984d51bfd44c604480d70155442e356868f2045377626884d7234e0bcc6ee4f4d81ba067a126c5eb0bc609341608f4c8167024405950b781b6458c13f50ab8a22143c4a44e678b7238346fc4b598bce134426985e322161902599c4d309ae084c0fa4b2196662cf204cc03709ae135404c8107005522ce2be858315a919a659088b309a2273c2fb858316b20bcc4ca89a70cd20a542f385eb0bc60bac0ae861a96f308ac87f4b599166255c26889cf0b0617dc4d388e5053208ac87f848913652c862f385eb0bc62d64590818f0c352d96355819c96b347345bc84d309ae0b2c0fc8b5e96672ccc59c48b39166134c26b81f9239e2d92459c8b30532134c2688ea30dd2394c72887850d923b045694b578bee160c8cf48b389a6135c0fc8b650bce178c8e6850d0c8242ac2b2856b0b8a0a245ac8b570b8617ac26884d3227607b48e48ad31166399c8988375216e396409082c2a39f14940f689a6a39b0bdc5c151c995ba07b44ec5181a3922d0a855d0ab09a2134c4a4918115b5472e26884d51731472659c84f3169946c68d88ba2a0af160c2fb90571db5471626984d71fcd46c65b284f3171944ee45a81ed0ff93a365d18b8509b62d726ebc2230bce134426985e31d223a348e24b0b860a2e0a15cc0eb0572375a584cb0b02e605a45844b5989a2134c8d8897e96af134426b913a95d72d64575839116ad)))) (q (q (ReplayFast.packedGroup 6 0x8ac8d4864c8587181c161481381164132405c14302d6129c0cf48038a6237da3fdc0151ba51fde00a88348e0300b4840400d8d0e1c0405f800d06610c7e1878353063d1fce1ad803301ba050433547ef805a033433047eb8272126402a47e98c423a5a3ecc07b00f21532388c4f50e220ec23e5ce1b2316105a3ddc5ff082d17ee017802d175d161e241848912710a9e31085ff107d09061158297039e17ec2c387810efe1de43a086c30da6372c6cd82412322090c8d682a705de0d7c105816d027a2d823d0cc5f02e62f9a3ccc0e71edd16761ae831c858b181c14e82c4857b04e4094429187b60f4451b4075981233141358cc880e700540418e5b04421902038c01501e6028472d864080df163c29b809c807704fc211844f1d161d5201cc01500923a3a01ac16d201d005601a80151d821de46e5916f0fb100de3648e6f22dd00d615e8846802b00dc303806f006a005401c803b00e601c43f488311f1613b4302858f03e220743e58291107a09dc03a88410a561e8429280a903da2f5203ac0710fd200ec01b88310c0a1f2c01c8f8b0b1e20f413b859d0c0e13b428685f10f76383a038c037057a01c4037803b00e601d43cc8605115d1f8e8b78e4d1b151e663cc80370fb245bc72987850ca21eee2408b028f3300dc01c803b0af23e2c57244eb8bf244d201bc7eb0f321eec15e807100de01cc03a87fb116e21e42ce85f90afa00dc45083d510be0dfc72387810e5245e42dd84eb04ee22f43f18847110208b43a888ae806f0af43dd88b70f321fbc3bf8727006d13ae15e87fb007200ec2868519115a13ac42f85931c6609dc3f140378bf2122c15e803700763aec53a8415117a223c2208b210c1e18aa3f7c2bd0f7622dc82987988fdb17e489747eb857a1fec423822d0f320a5c3dd88b70afa3eac3bc8dcb21f20bba3e8c57d212d1eee3e88799163a1fcc418916f0f76214c729878523451f4615e87d10ff51f6615e87fa8fa31e6415e88470b06425a3ccc2bd102d1d7e0b9816717811cf61168e9a8ac30a5c7aa454f845a371215ec561057a1de41a78e2d0fd50af62b0854f09020af42be8599225e3b6c2fc873d0f1e1ca401c803b0fd6214c40190890c0a143488d87d08e7b00ec01b8561057a153c240912f0be2217480387990e0e21322b0c54f09020af42be85610f0219422b0c06f00ea1cf415e85b107fa1d7c1ed85610076358c01c8d0b0b32153c24087d90afa1ca42db850d09b6422420488a88ac31d7c15e854f09021f6438380370076401c2b047d98afa388a3afc54f09021cf415e857d006e00ec3af8937200e388c3ccc73d10fa185470482bc8ebf1cf43f7854f09020af42f89195225d153e39e82bd0b6201c4037807300ea1d7c1fe87d9164a180c2a78b490fda1e6449b47ed89060f6c6bb47d9806e00ec761475f806e00ec761873d109e00dc01d841508820af4592885d0c06182c429875f1b56212a3ccc51911291cf65b586030bfe0af401b803b09161d5c20a8a7508821f643bc873d069e1e623ecc5ef1bf11e664448e1310e51cf63bc834f0efe1c9c15e807100de01cc03a860b218a3f0443345619c5a1fb215ec2bd0e7a204c2fc85610f3222747238779069e1f623f2c6151cf51f6671687f68f330af43fb8799110e2dcc53a86030902229c8ca8eda8f330af42b086150eae2dc4436473d8c0e0af43fb85610b1200dc01d8e2d0f16198c39e42bd963a3a9c15e8561163a16242d387990fb220c411487868f33465476042bd84721e6401d860505791e663f287990b4e15842c490908fcb17dc2fc880a8f3315843f285f90b22162401a803905121fa41308297044e1e6424490fe8fbf18542478fc28ac3158442c8803163a214c2c187eb212e20723e4c5ab1ea515862b0803900761f7c7388f8b057b0af41798d9315ca1f243f0c22d1c550af601b803905791f7e2b0803700721f7c17982bd857a0b743f0456190b22c742b08ea78fe61fa42fb8a608ac32c7442985611039202e58e880a9cf7123c32a4e718b221f423f0c03500721f848a48d930f961d3441e4d9385e61f2a3f0c035007225243f082f30e99315e71b8c3d8dca44ba57fc6071da516e62cc85b8910300e401d8afe8e7b1cf4328486790ce22025cbc61f172714b431f4b9182d2059c5de4b7f8bee391a5bcc4410c7d2dce01b803b08b210625b8c49316d617bc2d285891f852dbe245847c96db124c7e14b6b89162c92152c2d5052a0a925a6cb3b0dca3baa5a4c03500762fd46b583911af52d061ed8fc69677124476a4b318b4a3f0a592c0370076106a590c07100de00e401d807300ea143428c9089115d2c7601c803b161b180c584c58f09dd2c162648e7a960700dc01d860708352c062f0841a95ff17f47704afb87b634ea57acbb7189205a461e4aed8282315a572c5830b161f62571c58b16f12ade04380cd1eb202f2433c8af0926219a53ac0370076116420a4a1b94360692495c36722d11df60738369077a402c1a44715805a00fc7f0424f9ce2067204cc40d0bd902462f780911202242c12788fd013223fc1c18d8f232e14943be88fa89bb0e0c8cb8d8e8133024448084dd088a026226ec0990c06240c38a890b0c2a181c47385ef09ba1dfa38ac24f11fa3e9476d44dd8e4e364a127c0990122240448584910b4a17bc3058655049e) (q (ReplayFast.packedGroup 6 0x303e06c86610cde39d433d9033079e02b2602c043007e301257acaf51a4e08146814af5840e082c67e4aa195422bd410681ff1a312bd65508d13040634a2550c201041e082c68a4a6f9a3607fc6954921841e439246bc94907b60f5453748479d522bd2408c81119751d665508a37034626d236bc355074e211a325c64b0dae2fc41c78be88daf0e441c98d668c97358c5f683951aed0c4646e83ab074e309a166c2070416340213ac64b1a5909c68a4894a84db248436488d6811b023470f41bb85ba290a046c90b1c4e1e3c39488d31c3a240c7038907011a143429481039c1e1492046ce1d1206179414d890b1c4e1e3c39488d31c0e241c2c786d70b4e1e3436c8e511bea185c3cf87a30bd20a4c60782c70da2149446281cb099607b436491110b1608a40dd8d8d05a20b34136827106b20c443ac813704ea023479e86610cbe17c40814e078b4e15f4710850d058e23ec70388c49c3b242c713878b0cc6387476d4e278c2e441c4694e1f92021e9470f4e239c3a20a2710cfbb11f5387e14d829d0916295270ec48311f5385e8d2802a82df33c40b78c4e89cf17f427348d59b960d3c14c88d4855f181c1574e158b163bda707cef11c592c860238b20838f229c0e385ec827f04fc0a18145188d3386076836f029e3d3c8458ff70106008c0ef8b988de703b41b783f489cb050c73942458de619fa0f9c1bd03e60dcc2728ce11f4e0912702c0f71ec9114e21280f708a5380e10b81c89bef07140fa4de388de11b46f0915c9baf059c63548119966128c64d412380fe048c4084971804a048a0d4c3db12e1056e0d4815a9ba7316c62882cb186d373e025821701053716635816719e536ee28682a69b5b401c49587e89b373e246bc4d93938e0f444da4d9187b60f3c4914d75926a24441e8891e92e30f444b84cc589b6254a65eca7508fd30f6310919297ab0a447908a4e85230a4451483d514492ebe6508cb30b6a32f25cfc18108fd2e1e25184a11ae92dce30b82cc96e312d48644b6b819206525b0c29513d1258631184d31e360a6c7eb495392a625825a4c5ad1fd92c961ed8dac92ff17e4530495392fe254c11685a71b8922a60d481ab104111c61c38389005506c60d981b11152208423884bb0b9922a60d981b1115220841f78fce95130e1c47043ad89620eb43284a1f86b2287a45dc5ed08260c641e048b1a0b6410a20fc60f1c0a1c9c78984f5083e18aa434c2d50c2218ba10ac1f1042a085c32046d79c4207c227cc6d7085213e242ac07f1dc920ee10e8223058520be2bf83db22ed20a661e87069023451420b480988ba116449b480784664162400c2b5009d097610f821b04b91fd601680d71c7d1f762b3856d012a40fa3ebc0ff02c11f5626885fd0bd902762c9809c8fa7033486b80bc8f9f187c29585fd0c811ee61b483bd1cc91b8e30f85330dc51ece2508d3c818b0fb4062478786ee0ff236ac1ab0352020a121c7870485157e2fc82951c4d0e7e2fc8e26873315f47118706848700b401886d505e6090c3e7881b0b161eca121c02d006200cc3dc858920ae19443c087090d860e645a4839f079a157c12187d70fa614dc2c78e308f7300b401880330b1219443c087090d860e7c2af82430faa21543ee47b384561b1432846d585ea1fd436a85890ca200b401987810efe1d0438486d311620e6442a87b9079a28e441d88110bf221a236ac80710521b543d947b98f7220bc40486d58bf2468c36a88688feb00c401788010fea206a42ac02d00662152458c0310066160c59248878a6e0b1a438c2df1bcd216e1b783f68f9717fc23487cb15111b163628242873700b4019837f0afe0f441cd4763910e1d8a3c3c8990f0e22ec42d858910e2380c38248718eae21c45a484890f8122660d78a8890d300c4017911e90ab0f6c1cc47f58bf20a5c7134787916221542c4889910d21fd42d48525045a1e1a5a4c02d006643023b2c28900de14dc0ef85cb0eca22bc172864691331d5c44c8b490ef2372c292916f0fe92d268d98854964b17dc2704ae781ae07fc7419130802b00545734b21802a397258ec0151bad208600a882091c300544704aad802a2ab2581c0151f31139e00a84e68b9b00542e64ae5802a3c1a1c2c01507092aa600a90f4868700541a14a75802a373a52ac015213d293600a90ee917b005485848b7802a3872457c0151cf9052600a8148915b005483340a1802a0282454c0151f99203600a880c914f00546dd476b802a1daa239c01508e5228600a8e6a8e9700543a54765802a1d9244ec0151cb1225600a8e14911f00546f1402b802a00aa041c015010522260f688888c972f9c11f8d068be7160c2f9864a91132aa4443ce171c25220623184bc8aaf155c2ad90350ca50f7e1d5849b07be3644819487d8512431a01dc3610075205e2c5881689d70a5c275487981aa44ea439c045170d15ee2bd90ca8bbf17dc2ef486d8be2295208bc133022d219e1a991d090bf166452640bd819a02f215fc607057d0b0630382c090bb010464748598bf2423a429c60b1e95213e1bb90788df300cc37c484d8afe434a425c01506f20884735411781ee045a423c13301ee10a40068ff28077127c01d42e98cc6368414b8fab0aae0ba2420d1951c3d20fe22e87ba907b452441248358be220c62448e1e903b01340248b9e902f) (ReplayFast.packedGroup 6 0x364c3f08aa69d87313c6068c7719e633b436b8ce89d372f4474d849d197d358e6b58d631a651f5e04587d69843334472e8ec2983f30841ac8c1e9e432ebc7c68d849e0f12a47a64e0b9ebe3b92664ccf302ee2fca660c1831c3532fe6bc8f791a8132364bd8277139130b680e8313160126a66bb8c69185a35bc69f8c8d1b06034436b43d387b20f4c4d48a71144a38544b44a83998232fc1038cc893a7122450947c58f8a1f1a4e5c9cb0a32143c56e89d30fc214924e5ca830a26272c29287e115a52a0e56b8a590fc22732509ca83142535467048e0b0b71342683781a4995f15f465744719fca06520efc47108f902760ef809c99733ea42dd4caf9272236c3f0890097e32fa46848caf047e3e72542d05d19e22fc40b48cb89427284c54246f99aa21be24f1c3792152151246ec2dd06150c4618889e311b93c0662f817519b93bde0ed84ee9de3034c06f8c189dd33d7c0ca4ee5a09e43ea761cd3f18fa400c62a485586ea2152758c0d701b234ea60bc0d7182d1e863d08cdc9d1f2f645e88d8523062eba620c2a313dd2f267478bd097233ac45c88bc918813aee0138324974f2efc0b98c36974b2e945d34eaf896a0fca754c13b026a30da6b0c35f06b23582753c13b0282316a5e1cbc302d2059c5da4d1f9912347c1658d489d4b0a441168d929d3732a46058bd11b0a400c7394e9797ea05cc6364e8f9bee05cc6c24a6d99ea29b46764d51859a3542745c17317b939f66768bed02e6319261dccf117e235dc61d8c689cd3335c63b82cb198d358e2da8d6282df39f40b78c6902d63102649c16719591d7e3af8c9298a739a46a14c3997a22ebc61c816718a53a0e1668a6e974b036c5d24e7d82de059c0ba8cb882df05bc64d4dd39ba632447574e7b82da2f9a648cdd302ce2f260b98bc88df335446a18d7b1ae635ac648813701be1be2641c1350282320a739cc9118fa16d46444e699a2e13cc69c4d0584660982605cd051815399e8b58f6704c1336e5e28cda9cc3086c7654e43881a02626fbcbdd17ea16d45f64dd980da01a423a4dd59aea2ca46bd4d859b0a315242ac85508e9361663685b518c934a630382b50c8132a66bb8d3f0b6a3612129c253217132668ce8d4295f70dd41fe41619c860582072c0f91cc22bec6e8407381ca01ca629cc550b6a31b2625cced18ca059c6594c3f97b6334261ccbaf17a2059c6324b85970a31525f2c53501052f6e62a816719412f466ec8cd0979713248304bc5978a2f940b48ca8978f37546fb82c297672f2c5ed817702ea2eca3afcc390ebe05a45d94bbb97a22f1c5dd8169187d2f1e0b38173178d2f4664c8bd102da312a5edcbdb02e6314a67dc233160533ae45682c0987705cc6ba4bff80822ffa3f7c29b058513e60f684f884131fbc6758cfb041234a261cc75f18712f0e5e18173187531166988346958b02047c346c1958a15f43608650978b05dc0b58bc48133311404c4ccf8b2642a2622c2b11be12f2e6678bcb188909962b2857304c9364684e915c98bb091c12a85769893159c7744c358ac6445a5dbcc3518ba05d40bb8bb6986b2f3c85f8c48950714642898a82965316c45944c33986a30ca6bac5b11aea36441ea890c96533fa4594425986d60d32124c24904b137c60a98e68979705e45e54cff8992132c5694ab78b3246ba46bc56721b509a646b8936847b08f41348ab6990339646f88f8c98eb05348154c478afa3f1c8294b8582762e12609c045008600fc6094bb9805e00cc0168bb883c7078c7b48cfe97b32f647334bff808a2ffa619cc75186604dc62349ef8b6227bc1ea915498ff07ec0fb8aa098f731ec63f47ef99d61fba63dc135028231ec2da8c8097b3036c5ec4e6797b2037c06b8bd0976300bc018802d176134de698834898ff04d40a08c7e9a6313547524bfd80822ff21a5c3c307020d2a682c0db1ccd302e6058e66952f036c54b4c35827630d2660c20504163302605c0df181533ae106820504161e5c6824c4b9896101c67540c1810e00b433780c10cf609dc0554d2f9a5e34c41a98d369a5f0d7c1ac8d2e9ce3032c1fe8bd88fdf1e5c3f74cff89ae17b23cbc1fb0f2e2a823f7c207041e33fa060c7ef1cea03025fec043007e2ff21c7c38f14f539be0208e6e9b37012c1098082978340cc7a18bc0970f2e1c6cd4e6f807e2fea70fc20f1c3d2bb609f8aec94db16c45368ac5958a24da63ac13d027604cc63a4b7796ee17b2226c4230899332e6658d7b06b235b2665c36306aa35ca60bc0cd01b2305a603cc191eb62f725eccc0701aa03745ec4c07979603646654ba7974e301c0668bca83af075c1614c35828204d461a4e6b808e03840414e679e8a3d0460b4ac58a262b12536c8d70a3229b25d3c0d5019e2e9a732c37908e939762548d3a917b15f42f88e66862f0a6c14e88ad117a0c5a2a4c63106f220ec7b887d50a911a4e105813d0d260b5a6c9c5b11fa6364c4d64c0b81a2302a72dc04d06ce020a72cc13b033938ce26c892a97ff00fc5ff4ba581a2035c5d24e319d8e106a5b2c0bf1cea2d92715cc6d1a4e3242713c13b230a420a710c0452155387e1b28ffe8fe71a3c3f94e1d8b26381e2fe8db49b1b08b42eb4d678276059c81e8f8c9a4f11d420e8d198eaa3ccc7b64d1586d610c4689c14d08e9340e212888499fb0ea480a868b10cd))) (q (q (ReplayFast.packedGroup 6 0xdd420385b111562b2c1e084d109a6178c240844104122e8c57e8b5106be09f4360868b169d09f65958041162e004c1e080331d5205cc77642098b622c8c1ba856b0ae246d47d140e58b62026400084030bc61594269845d13c5000617d800081830f6c4d44001813216c4060845d0002039420284031ebe429403c825b04ae13bc78b419d862e3c12072c0c106f2026422e840708062ee422f8405000216c407284cf0fb215342a289e3199e373c1fe81fb0ac6159c0c78191078e30cc0048d1f1b2639a46ba83d31026227c13b83d507b625a2072c09908061014000815d08ba030428685b10c46063c21f8dc3228211dc2f6816509fe3abc14983171ec60a4468f400181ca453c00040e58b620264060845d0002100c1bc88ab1a2a039420e81930cf903962d880c1013211740008d1506f222ac203819307860c440648c4b04fa24dc5539149146d03264938925229223f2000c0c106f2026422e84070002117c0648c9b189e31dc75a8d2681930004060845d06f202642038403177216c422f848105ee30cc19a80db16c203245e18bbb174e3244105827d00823d9c44f835b17e10326619841d01ca067410486ab0d2e16d41c88c871a4e3182057c47f1b1e0e2406440018182026422e84070866345420180af0002334464d8ce9189e335c5e98ce31d6a03e4022813d0416035c1a98c2a80030304219845d015e000219ac4070b621d7c6508c551ce23202057cf6305523c6a000c3790132101c0a68403177216c42028d150092120420e8193174a0cd407a8dcf0106304c0fd821d1d4e0c440578c2100022eea19acafb07e61f641a285af12c109f62518dd7102100061aa8000815f3a9c5d88ba510be2aa405740bd861e0d4c19a40af9d4e1e5c057827d04f202f2057cbb90012067477686ad1cda2c541a98c23015e2fa258accb118c641045f542af855e07024e5c20b14dd1ace3598494912f2fec1358c70815f1aac3568e751cda02ba409ce8b18a91f76251819e8df3071410a467d981a33b464d824f99c633f467440e5986610741278cd117a6035c072424f8cfa31f45ee8ca101aa093a33ec0db0cfa1be40ce467d81b630dc637867d177d1be635586970eaa04a45f680ff175916d65de8755177d08265ec8c8919da093c65940e5989e2f4c64d889718ed03062d880e506ea41a404c845d01ca16c410484030b620fcc78c83a315f6039c065845f06ea101c45583cd0902110420e857d0fba030421885b50df11f763608cf48b6b3c644e58e968413100c20283751cae42242da85630ace082415745b587e63c6457d807906ea395c8448ccf0ac6159c76585ed041310bc7d140e588ba02642018407041234540c480e520520f0c0c78d8517a22ebc61c8f2101f2204c6ba8c2881cb2f4465f841d17b203940c68311018103965ec8bc91bee36145e8813b005e2ebc74780e5094616d2104c099080e100c202845d083a361473980f702661d5434c868f02360a8460b82090fba448423f4209a05210746c28e730eaa1a5c34e8133005e302c739804105ee082458a4c178132101c6c2813301ee10743aa86990d1e046c15086970d3a117c22d8d27008200bc20184051bee2f240b68baf0306305c6138b15962a358a603cf5f180d31967028c418d2e1aac84145b58b6a35ea618c16d175d309e1828208962b2c54330468b860a1902060cc2701822f7469c8d330d163062613cbf51ae635ac3458c3081832ee46b0820d0182000409d8bbd18c22fe4345c867010e1a2c05f4001801219bc00086610d0a1bec05f8867184503060048c6317d63084613813b018130ee5f4817318c13086631817317d5301e05a88c5812e11fa2dacccb041a16d44628d6c97db1aac35686971cda407c0944b6195f6039c0ca4b15a08e0d7c6bd424f826a03fc1278128912f1d5444b904095db03fc7b249ef84ee259a148c5b113de0a4413482eb0dce1c9c8494aa987b23bb2536c0cf033d295609d8aec949b0a645b040c58b5a0312121c6270485209e2be91788a7f04cc7cb409d8a7e02721c0c38122591fae02087ea8e2304e48c3407186ea01c22d0c5a10e211c0606a87008b2f165c4134a138c462aa24e9c60714990d0e303834293532a9c1e88a8091c32fcc11f8d1081330bdc04c48c5808a3bb242fcc651a92342c8858e588133026423d46f9965238aa344c8cd229223122d9ce2512cd02660c880988693178421f40998b62117c22d845d02c636ac23c909d0ace0df42ba857107e61a247af90a51fee448403c80cb04ae29540c783490816378420680991f1623843118f17062237545368ca913a63d046bd4349a13a16c41f982f310be1be41a485b318d235346878c411aed16ce2d883f302ba3a6c61084ff0392347c73482931aea0a4475285b302ea2c547f846f98b620fcc18889a91d86308479e8f3e8d1336ac2d883f308ba11e42b88567213a117c344840b1bc2103404c864b0576238431184331f16284c2a286f88d1311746d581850d112386026842f11c11a262d883f318763b946ba8ced18ca2fb46a48d79093a389c16a893681870344061868904fd1e5e6a08f85180d02f60ce90b70d56082c73a8be1017a306a104c79704113d163aa86970d563962057c0af04ee02f27a0c4a91aea12245354f3f9af231948008c889e7b16c425485b317aa) (ReplayFast.packedGroup 6 0x98c423827581d6301a12fccad19ba324c0b58c5f080e356a080c0b705f20bf431381a90322063c08082a119ba351460e8c83019e069435786dd05ae08041038d1d1ece341a080c0b705fa2d6417c81a91fa205746188cdd1e02317c6ae8173048632045f38ae5070616bc62e907c816f02dc23781a9020218f431886371b1e11fc23d861b0ada15c41c48387080e3e6c5b5902d227a01e475e81f71ba6098a05bc1a9020218f41858631016e101c7e882b108f215c43a942438afa141432885d50bb21de41a78e09139237f452940b78352040431e830b04860bcc0ae8c3108de059405b85490526413c31d4243820205742378379048636ac240863b052617647b887588487040431b86311a6218f40c7819102ba0de41f9902d10ca203463c8753038a0a4c1218d910f9e09d41f98d1f0afa26a2121c4810c7504060808d8f04bd040612f8c49035204040ae8c310322063c66e80091e0234b46af8c5f1d52356c106802f0806227c1af8d528203057461882f71b5e17a4236818f035206440ae825f069641d43ba82c31ece36bc30f8c7f1b561204201824317fa2e946198e690c7606945d38813113e30ec356810106be1a3c5fa8f8f18d91dd617b8daf0c3e18246d584810eb318ec57287590b3229321a5c2f71b5e187c304819102ba0f0c617834b185a1dd470383c7090216543ac82f3214a2f244e38a4f158e18e48e047598c7618e42ea8ecd149918ee31c85058ca21de41a78dcb05d6294c8218a4e84bf0fcc23781a912fa18d431d82f704c6097c55a8847153244f212fc97d05ee0b7431d863505a606a40c8816302ca219444a846d04be1fec05b80f484bf1d4c69881c10ff240b412f85050eb125f60d4897d154644f41858a0d05ea308c30386410c3e09d45d7cbaf17a205a46fb4a0d941a2ad6203847a954725f431381a90322302c1858aa305ea0a8430386410c3e31fc12c827517a231ec0d286af0dba0b5c3acc3110eb12a8e18582f31fa22a8c30f8dae954730cc6058c7f04b209d45ff8d8517a200bc0d28ccb1c8125f60d4818f1fca0c2c50682f51846181c61c897d0c812836179826318722ad456789c7141a293c5518e391c2531c65208c8714a531262038daa93532f544d487e11b2530c649c88db1b922402572cab5159e274452789c7141a18642b04a958bd6203430d41a985fe06a24bec61f04eb2ad456789c7154622244e841a9860206240c5815703523dec5628dd91f02405c732836b15ca0bec2e58a94835306140d48caf0a5a22a46c7889a835331c417d81ab030a062c0ab8d8f08da219404185ff08fe11ec2b3857107120e1c6358c490902101c2018c2319d63f544be8c31043a355c13a81a892fb293c4e38a0d12fa13aa657c50708fd32a62b58dff0795325e2b3856d0b851d9e2fb87669923294c553d1c115912a5649b8311152a2a9c551860f225617c42be8fc31aaa10a46424865809a0c444324a6b98561d342448a73092629aa160c607058232262f48640990f124c51b4a9995323e6a640cacf156a124c5514c7982ca058c58184031c2d31c61ba9068986336146188df694fb122453e4c6f8eea106a44dc89b10fe228c43288890fe131ae2b3856d217531a6100820b1a2d313e1449118970f0db48068dce8a7714ec5c38c4e8a772e1c67745398a7614e404145c78ace15b42e34c358a5a3ae20f3cc352062079a631c5ad205e2e621b9c3731b9d18e62be8f028c6718e431985ec989f33cc24f8cec8faf03e482690d48d4f1f5c3538f42985730ac49c4c37916e0b02615c9290926247a614c0f71fdd2a5e1058a9692f339dc7a141a992d606a44bc4bcf8b0643da5e2cbc5179e05c464b4c278b263bda612c17719b9308e49c88c9120214bc49a4c1f8912305e514914915012fee3cb89368e9b161c5404263995e24d212ec2970bad079e14485910e9a098c12e823303cd2fe65bf89168d8f03043634b65819e2d925f8c1451c3d1a2e697826b0d150a462c5829097d717041854be98be23c724e6c9cf133e45244e64bc38dce2eee3938868976346343c34b6181822b3a24cc49916c12b2e2ff841280df076c03742e1870633ec56542df85c20b7a438c8711cfd2eb603f8fde974708cc0154b6199e235f42508d8296a3083471f4499893233cc2538d7e8933126424e8cee962b16243f04afb81ce4322565c5911c510676303819c9553159c2b685c894a325bc33e8a32812f3cc405b908b012e0f1a138c2711291278e6358bf302e633ca0ebc29b03ad09c6138890692d346dc06d8d0892c32b248a48a4a89df294c5078acd09de272242fc0e516223b92408cacf2292293a3cbc9390ebf452448046c795220f3c55746c197f209ac628468b983e0d7c1a98c2489fb24ac7a384fc855f0a7c1578d048cfb162c14b85b58456175a2b1cc0104d631e22a6c5ad079515161bc83750b9513be16a81a2899f15c4406847e85173acc39e889a850b0a1414580828953121c77743ad8b12120c1e783ac87a70c643a343458ada0e2446b8f4f0b910cd606285670d8d0b7e16f8082862f368c79742918b06254a120c78104822942039c04700e5030606089a907aa29c213ec57d0fc1000617c80008413128c635817317e5039675b80e519da12746bc40e5893612a467940998afa418c7db4001813200042f380e51646)) (q (ReplayFast.packedGroup 6 0x213470890e90af60c644b3850d22ce296a2ecc50d22cd15263c58663106228ba27cc949147a384c3c5866309f228c229ed053225e12244ed44cd870e122c09191571f4e3f4420943ff8c064452131c4cd07fe1da2098c5970a4901be098890100de232449c8e1511b501be098853d00de098c3db82f305122fec16e85488b6b24e42be87e111b514f60988939125223bc29e85f90c2a24446c7858918562cc448f453d826224442c4815d11de17e43db8901052e203429e85b5119114f609888ef0bf2244448082970b12098c3cb8937026224e449486150f6e01bc2ff8b971266167c1758e530f0a1e4c329865d09020b8461542638262098a069c0d30d01094e6ac8c8508463572098c253133a04c403785d914a638b43c586631d82292c29e89371b16305a29ec5370a791766129899d14a6290430a89e10bf2169c76685891451152636288dc84a7094c4e4916f1ca61e143a68f231501094e37581310a9201bc2ec864b04a51bae098806f0a9214b430f85ff0c7d1b1645486468c973bf48af89c514c2167c2fb91291386221c4a8425385323d5489c85f9131504c6037813114a6094c5668acf0afa272484b864b141e2b244e4916f0e7a1ba47da8c8c84a72b3c2be8a531392425c507864b1592094c49b85f122f637e2325d17b1d8118e640889368c6f15f42f885991bf23f0c3c0877f1ca21c9c289874f084218aa2a4d149126d0d2e2868e0e84a7181c30f8ed6835323543bc41318c2e04c4527915f138d04c62a486170cae1e2c331834b135d030630f85fd11b101be03789370f2e04c4060806f1f0206a41298637051202e44238407178a336a129c13100de18dc1298f811b1e432406081a91722054c2038e65192e11f231bc06f018204c47c08d8f219218e40d4863701722e4231dc3a11ca918e62038aa908f918de0608289026201bc0d486370a8a11d40a9816e8c6f04c403780c105123e046c78b710aa72aa423f413180de3e042a99055026206a4772919f0816192c5408a2912d638544d64553826203040378f81035218dc1798fd11c1504c6098806f1f02415424080c1035211dc0ae89370516154c529897b0be218be1158dee8aa724dc220860b22922904514895f18e217c479580a90b5a40ec3bf84750e4e05343178bbf084e0b242a9413180de03047c08937026218e231bc2890a8a3a54185413180de057449b813114a62a044e485f10b1208b42eb82970c6d04c603780c11f023d7c2038481035224dc3058591047216c45628441051215140808475026205340ac8e670be239a43b689690c5d18e6240815d1ebe24141138c170be237bc52988411339090e14b8d8c818303040378bfa818301bc7c081a9180e0a2c0378f81180e03046d584811b1e057449b8243102103060378855126e06a46408a6b18e217c431c8a61018118e66bb84071cf918de1798a0e850b187414c8768802f20142d685911fee0a1400b91188c37317c6498cdc8bb318543098ab2862f0c5c6ce456f8ffe33421a5c63906961f842448a288a93166479444f98afa20e21a5c6390ca10b8e1d090de852b2f9c6128d5a85272d2c589817315f10a167fb828521710a2e4f18cc9080e360a112cdc51975079e2f38a9483af441c6d18dfa8203204c66840b79e02356a037c0b700de0a3c139846f08da22746cd87f1051620b2037c06f020224e446d890103ae185c2d386eb22dd075e6c78c2a820302dc03781010a8a079c6c7847f1136141c3188a88820306a405b806f08de075c08082f483af1514185863d05c6172c2838b2108e20a540768846820301bc05b847b08061d1c2c8847f0ae2141c1a28fa10a863da2037c15d016e15140d4806f11ba0bcc08089391252236c48086170b4e37ec46186e91ca639443c9865d03ce13e44994101869602dc2a28101080e36ac23c83f51551040605b854503ce06a403788dd05e604046d5889b0525040605b854503ce058c1a581a900de237417982dd08de06440ae8481080611dc3a3810100d6150c0eb8015052615bc0fc8385044a15e40e58549149626744af8a291db608a405486c48a9315243b389c28a9308b46fe8dfb0bee1ba453d8d9f12a50d2e0d480b700de23742a2807900ce0d2c20382bb0562079c0fb850b9606141623c857503910d2e05b833500ce06a403788dd05e61514149c2dd0bfe057405b880d03ce096463c829b05861d4c0ee86091b2212045e78293069632444e4434ba1fa19743c58da10cc6194c76d85d514960bc44e1429398e20a4c1a58493154e27221a5c97313762acc11486651cbd0a4e4da91c1153d079e2ff846f1d66187c37c8f7080df11bc0c880b70a8a06a47e8806f061618d431e82e30b96141c0f390ad052a0cd414989391252240446488ef0a16247a149cbb70902100c3a38292852b223c75981008527057403383350a0a20343a9877905260d2a0f3c63d0a0e172c17185450b22079c75580ed020101be17a8295016e1644755846f0322151403785ad070617142a1810080df226c0374295816e0bd42c88eab00ce0cd4037c259016e16442ff815d101a31e4014823300de378c24084770aee16542828779069e0d2c2ec8a4d052a19744fd8493140114165e78edb1df2282a1a5c34f1b960bac5208a531c2628da080c083155a153444d40b7816e0be40d48101156a) (ReplayFast.packedGroup 6 0x363c6d58185084d071600e81c5149228244e0848714f2162427541c58706071411d8249808e01342a6423b8b220a247558d8f02ba19a471a85ad189e1434818822707060b8424081910a9a0c9c30e8a4d0476269c4c68dee847709242e98def0c9e08ec29242498c76177c42c8a5a838b36ac0e286eb1b1e05940b1815d0cd2007424b85ff0c4a02741248287053e29d41908e170e420ce43198fa10daa0c2c7c1853a849317fc0b28163070602740fb833b0bd2201c53a83211c2e3b84390833904923e8436a83bb0a750cee2ff85ed03823b8420182f70c850716334861f1b1e0cec2d790dd0ea636ac0b1801d053e07bc36a81c5084f357466e84a1094635646ab8407051741d43d041c58c3e16bc6c781630cd21d4c14f81c5070608cc2bb8adf1b5617fc12d84810dca057417d82f7031e190c203828b1cd22e9c21584270aba1dfc7db46eb909222e440c87d10ff918966d584810dca15f430e8a4d0ca21e043bf87791ca215746e585d30c4a3b144d3852503da3862372c8b30c951b1629282f113a9189652d82f1139d1576526863b0aba1892325ca65144213ac4eb455d9f6e17e43bc8dcb0c3a1da4582855d05de296a31dc5df142d18de31b8c5919aa05cc5ef4637979a05d40bb8bb484771cec11d40978b5a025a315c4b50a9118964598bcb15a918362f885f9140d18062fc85f7140517660fe8e628bab17c489745a39dfe468c4b745818e1e198c8d144db9e6e3cac791896c883f072c2be859b07a2107c4268c47157a136c52e8ab88af717e451145499dca3f44542453599ba2f9c0b48cac867716bc19d853321c507be30f853503de406a29ec5f10c5500760378757003913d616e87ce899b20ec87641238d021b1414b8a04803b048c00e806e88cf452454d441194b64264292432b8bee43fa00ec01d114a15d42b384f50916386c0d784c109860f14233846b07e241d444e84f7115e141c3128223043a2a245f5831584c20bd2176ced505c71b94795401d803a13d417189c1229226fa171c2e3153a29e418a8ac285c706bc70d848b114a057426084c30ace0df46fd846708d60fc472987850f260bb4195888b14ee13dc1718aba8657182c88342ed953620d4534401d803a13d424588a50ace15b417689d9137226cc2f885890912194c3c08e510ffa06bc26084c308ce11ac1f8889d09ee171456889d485db122c70d81af0982130c83a832b09260a2a171c5890996133484d401d913210440d78e1b091622940ae909d0982130c2b3856d08ce11ac1f8907505c629d444e88af09ee171400e821d0c4a0c2c46b8a8905e90b8e11682ed0dd2394c3c98e1310c20b8c18ac5f106291046452837d0a7a10445558ab114e2132c2d185f10b121224407453d835e122c26183f1098211ac23388a50ace13dc27cc87b229221da27bc083113a200a27ac48b08d212f484e87bb15961f2c3008b98899b175472a4411845a18542d391071c9e1e2c3bc8da100a2365a195c9b9229226da18ac4890c7507260ed81c8824701bc091831508222b044468891153a2af455b832b11322b0a20fc3d1109a16dc18c850d0a1e0f5e8b38ab8865715f42f885130c1a37e445e87810efe3944394872709ee13d42db862d0c5607fc19583d7028a01520e4c233214e0722208c315024601bc44c8411148a28d42928a47156e15f42f88513099a20c451344118a7a107c20844cd8ef20d3c72487810e52394430984f5074e459220fc6131c3605743254411a2922aea18ac06f0246104420f8aaf15b60cbc24588a5062a2a442448d6e883f107c51f85251132299c2f891470e8a198c4188a32883f2264266841f1c360574452837d0afa13e43c08df90baa17c484d89d889f339448689147045a2762266c57d156e2b7430785f10c9a1e043bf87790e4e372c0d78729116a386c24588a502ba2c0c874837d0b02143428c89811f2a2b4a20fc57d156e2aac55885f10a2619343bf8299083d10462088123099a13e451d89491c2617c42a444f98a4a15ec3b1851309f115ee29286150c6e28f2266c4cd0a7b45244a444cd8c2a1a02208c89900dd048e03781230a7a2b0452484cd158615f42f8864d0ef2372c3c087290e122a742cd8e1b114a05741be8a790b020a6424483d10af621344bb841115720c642ec453d8a7a29148a484cd129114f6266853d148e17c45138489224914f6266853d091206a4791453da29229da091c12300dd133630f853d0999192e2be85991c123b343c585d515ed17be0f08a5c8a7b22942b690dd1511133623485ff1c36122c45281630f7613346ef80c08247048c29e8a650c3a28fc0d788990c96299a29ec1230bde14f2171c9d9152608b42d4848905c517be0dd82991c3605747738e530f0a17bc2c4916c8bdf3b1432885f109122a4a29ec1231132386c0ae8ee71ca61e1429e85f11b1637e4548453d9446414c4a441238dd644fc09186eb0a7a268c0dd8949145e17c424488408a7b1854375913f0cae1e2c33181bb09f217c46fc41238c2a195c3c58663024627948d18a2e824714f470d848b114a17bc2f88163213a133427c8123068e1422375c61522921bac34089490377187c0dd46eb85321854362c68122723d542fc89908d0315f470487e10cbb1e2c33189ae8c9717c42cd857d091628cc24488310f021dfc38487290e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fdc0b98c08827b295409f813c816333640eb8ca6814f0ef4053409d862624ac7fb809d050e396c058802a827b334c09e8141189908ee85a853317c9089e49b8a0f229227820b6c26902da45245ea41d782d22f8a0b6c6c716c1048e0eb8948822b3bbc3bc8dcb221e14948b88a568227013c203843a81eb0d8402a40a786d20fea052c48f164a1c1a04cc0a5013228244f6858913be1f844c440998246007424380a50132029c24681131c261e2c33180f505da27da089c48d13f2288c2f89188814f121c4ff89eb13fa123c2c48be88133007424380a70132384c3c586631db603d44f881130e8e3b1c3e48987111227ca089c01d014e0264709878b0cc603d4243839913e903d62438f22813327e42c480a706fe0074243809901ea0a242c889e9132a3aac328822d2212287207ac48712b2097479b409993f21624053837f003a0f3c40c848d090e125c51083f30b3617fc1d686510132065c3c0878304e61c2438987290cce36fc8be85471f8a0ed441384ad01460c6450e83270176143422080f50c3e0dec3fd8644814f00744ff89eb0b1227740d48fae814b048c05280a7022600742548779069e04542338a34822700742548a9d14921e043948709090e29e41e7837f0b1239141ce839712ee0c64089859113820a5c25487791b961e0424385a9045a0bc42ee90d102da2ae455e839f0a52072c8cd4113953a2b0c5608827219a14341eb40a7803a029c30a848f1e1212a2053c123003a12a43bf8727014a029c24685f9047612a43c186670ef2372c3c0870914ce0a5c1758a930b121212053c5f909521dfc393823b1561029605380a5024600742548779069e044c08ac4911b81044e2fc8a611469029e091801d014a121c2fc88290952123c3bc834f1c92384c2fc8a611476109c29240a5824600741138a9d1492029455e84cb0bf229e472a89c0814b121c44988910c3e029456085ab0a5a139c6278ab9048225da052c123153a29e42cd83d5188e143482987810e521c242438099041a15f414b888d11220dfc8be8dbf1c8a0c641af80a7014a25dc70e841f15720e7c3a8831b022604541178772844f048c00e829f05de109c19d82970bf2121c11385a30f021c24389827d15c625ba113c297091a17e4243822723463be476d8a8d0aa21554543832f14720f341d88f0d0e1d089e3c08709052e17e42158227071a26ca215c487151a27542c4917d1caa0c643a38cfe86770cec00e44278bfe187c3e486e318890e363bc8dcb1d450bbe14f801d05de0cec24b838d13a2089c548438da0a61e0c33387791b961e0438987090afa0a5c2468487071a151c24286c4871b21644d9433b8a4a089c51942ef853e187c2ff801d090e0bbc5488589090e192a177c48d0bf2166c1ea8edd1e3e311a120c2411db50a7e0918a3f003a121c42c89b884fb151c722898084bb1e043848e448487121c17642278b02151a0ebc9e5132245bc7268f2a838b182c2f88c5682470714113824304ba048c0eb827d05ea3e946c7815d053e17d417780a90cfa289a177c09717cd0a7e52385f90c5d09f64ba914912b9097650485f912ee162c524829704564682121c243044e0bd474c801c8487089c0e28d8f02ba090c4f48a2312b208ac2c585f1149a175a121c2f51b1e42940ae82430bea2f9c52880a912ce162414b8ec48487299c4c1822b0485089e12e8123038a00741c18d8f1f4a09240ae880d1c6a089c13e829f13be18346f7429f9b1e057414f860b0bea0bbc14b8561135616242eb42ef8bea3e94215429f948e29dc58a89be84fb0e0c124880d1c6a08cc65e815d051216b430a827d071a0a7c222848f0c2a16b42f882ef1da236e472484ad131e0f34850429f891e18544c285f10b4e0bbc32a427d891e18541c18249101a38d4113815d051216442d6829f04f90bbe222878d0f221c9c333877720fe12b214fc5f5088a123c30a8eef1da21dfc2568727079a43c43bb427d9dde1de41a78dcb0caa169c76f89a484bb048c0e2825d141229e452489c10c1a162414b822d2341097600e86691c6a363c0ae833b044e090c22285f504ba0a5c5e182ee84bb17d45198d8b17761dfa121ca930af6299c2c4825c83af281c8a489de8247090c0e28d8f02ba0a7c7d281d7140e277c305812283af1574305827d148a075c4de427d884e26ac13e8a26884f45242fa84268abb2524523827d137d0a7e00e8d8f02ba36ac240829f0ab90e364f381d713250b862fa88688487071400e8d8f02ba0b843068a09158229244e0857d04850b86170833b93d2288c4fc87e313290b862438eef0bf21dfc3bc87271b960b8414b82f104762762170c5f914ce08ee2228868838b00740e2823b0675030e13580c284770e346c7823b07060924406815d0b5a164414482e11c6a313c8188eab0902089c28681910a9a0c9c3008f3b1bde14921c6cd8f04760e0c124880d091e03142d685911c6a313c1c68233186a1fec0c785d39a46353c1658c8e8b5f121c1cc433b838a007419d85af140a277c13e89888b5f363c0ae84870abb18541cc89e503ae264219dc1c5003a0cec24385f91dde1de446a842b944e109e420899a867700746c7815d053d0ce62208644853f123c30a84870bf23bbc4148779069e372c32a855b0b4e3b7c4d141c5838a0a7a11dc2f504750a7e17a801d0477) (q (ReplayFast.packedGroup 6 0x43b214fc2830c7a15ac2f584d10aca134c003883b058643b412685c88497054414f91c704950a7e0768ff70fed0a0e2f38ef5000d0a06247849110c509d6234848b15c109761e083190c91096e5a381391631094602180411635093e2b585650b92092e8cc80b4848301b403383fc846715ac2f58565060a0b0c6ee85c4844f01b40358a7e8407080c59e81371631080e09a8141163d07e67b387ef03e1076e799853e83933d9c3f78ebe838305040a28ccc82eb0f54677416d837e1fbc11b412d8dbe1b3c140411398d229ba04ec26b1a3500660108019003e08d41c240999ab635642528d56812b01e403e8ef28037007c73f8094800f001c17f801a80ff40a4774401b8132006c22e807f009e05b404e818d172102760b6809d031e01fe00d807f0226152203fc07f0036101c0c88226822740a403fc00704a20bdc0ca8ddf180e1e8200dc00700fe377c00d82f70f4101fe04c801b022601fc5c84113803602640968621022504b600d8b910036027404c8007009e39fc0a88439003e0b9c17e82230f322ebc2e5853b0c710276003819505ee0a7a00dd02922fe05b40038099003602740c7877a813b0b940ca82f7025a401c04e87e882db001c1288c0682cf41d4178401b800e013c6ef8e7f032a006c070831a827b080c710411381322a140898b90815f00bc0198c6080ff013c057407799ba35742518d56800f01dc04c8007136101de03f830100fe0be403b807f04ea1e82091c17318cd01fe04c87db00fe0bec0c281af000e363c1f9816d1aad04064f789a68187422c29d408583ee07e403e897080ff001c04c841d00fe125c042818f0322439c1198c3302462e940618439020204f40d286ab0d2e09040048ba70eaa316c63382cb0416097462881d718d904f604c841d000e01fc24b8085031e064487382330246030c21c8101174a30cc2fd8e6f19de39a466b81d70416097467a40c38186048c315807e8247021483a80c2822b315466881751a7d030e03f809908b2131205fcc9b049e3032042c1150326013c04c807f092e0c2c17a800708b2131405982391722092c12b825b01da02141db8436810b2e447a78085004203b461f813d0bc2188c20c81f910b63a0c1d180c301b6286c0d286c10d56059c73a80bf1805030e60680c3198d045603f8099015f065422c8e3b08721314311877c80ff02bc0b1809900ee001c185818f187a057417a807f000225244088115009a10bc26781231dca41d407241238902101420185ed0ff207042e98ee1097e452437241159292204404c845b069210fc31189d1022a217c20d4115929212042018123199e1b9479c8115139901fe21c8297087610642f4862312560bb42c981c880ef001c04c80af031e30f46f08fd100fe01dc21d86090c460ff40ed40af800e02643ed80af17220bc46258d8f02d9089e8a78b90815f02640278195015e2ad421d86090c461df40edc53b126e089c40884ef0bea440a057c099009e2ad421c406985963482003c0af031e026403481db0096001c311833d113a117c21d41db80d202bc17c818f0387351464282cb1a3901a60578191031e06142d8809906160bd411c81c300d2125c0ed823318662e947348101034a272c83842339fa2014a0edc18f030a0c2c17a81c303220d146198257092e08e42d8841d1ebe41d40658e690ba63a0c68f81a50d561ac433986cf092a0a0c1d58c18838716442139075038501a6057818506160bd41c680690b22063c04c81630466076c269862308760abc78284051dc908ce0c885ad16920e0c19a854d04920cfc62784cf14ea08cc2df41db813202bc0c2818f071a0c2c17a80690fb60bbc2a282eb00f2019c19d84791606141c0ed88d686770bac0338079013202bc0c7818506160bd41c680690fb60bbc2a28191047216c419d840507ae31e4613854b15420dea175c099015e063c0c2830b05ea0e3403487db05de110486485cb1552143423c848108aa0baa1bdcbb918662ff4734810118420fec61d42ef86f60e7a034c185013204446f08fd1073201fc03e806900ee1dac1d68481081e0bbc1fa8e35070208cc53a42ef8b22121429d82ef04c10e36057818506160bd40c7809904ae301c03d807900ce01dc19a80ed0b9a0efc2d58c3d0a962c345548099071a11e222ace690ba6128c68f43459bc201dc60340af868a0a3c057834506020d1414490b905f2211c0278194868b0d140d781ab08a912162b48e9c88cf16b461785c888ab11fc6c7842b9552449c2834345868a11ea177c1cb05dd109e21385c8838716440e144278b9616ac89143d7885e34da1a2c345080e0f5c2a9441fa2fe2e421a2c09906160bd420f804f0b2211fc1a282571721107e0ca84390876188c3be855287f70d4c78741c38386399c40181f887af0bc45c843d5996e05a45f741c3838643ca1e7c8bb0826452c21c43ad9b56013c6f08fd1175a10e414b84fd08250e7e14b84168733013c61e439787222c9a0edc1db0a950e3620184fd08710dee19d829708310cee2018f14863711fc2678c6a812b02cc04a42f1918a3d3a177c55f044d0bae49b822709de182c17542ed809a0c4c53a42eb8bea1db429e429f809e211a14bc5e108750a1e1d58f4284fb010438840a781ce029a12ec62908a90906017802d000604a45d541d7970e13fc3ec413f9752) (ReplayFast.packedGroup 6 0x30541658c0087ab116402943c7880e03920edc1db0ea90f06024882285571f542fe84ed0e4243841558e60877f188412e43b9951211fa1dbc3b7092e007448743b794f229cc51386170532243c24383ada11a23542ed439f9c9227421c6c62104c90c8e47288d3064629821c3c48b1c950e162318052866b0b7419a41cf839e24bc307894c846b08d45d14381827203dc7b5437b88c2119444e43498be23a7a1a2c5ad078d0cf62f8850d1d3d0ae628685130571093612688fa85170a2c30d433ba20a1d6a19ac28923710c561bf87091f79006631086070c860aa412e40138026006217ec0130b790bc60098e4285df004c85d42e780263e6a15fc0131be107ce00981f2838f004c0e342b780262afa04fc013013d026e009809a855f004c1dc410980260422155c01305550a7e00984348527004c7f1428380263c6a086c0130219099e0098fa084cb004c3a94261802615da12ec0130bd9056e2be9164825704ac09082db02b5018e06f806284b7181c0ee8b0884a315f4127c589122d09368a4891881eb03d4292424b8b9e44ba119c38708fd089e8a48a2e81eb17c4897877f0e4e1e04394857d108a21b42cb90bd0c5a010c0ff83dd01e9080e52c860512c903d60a280f483fb260c3028ad683cf125c00e41e3842e2f1a0e7c60b222507362cc85a51245055663185ca803f0e4c00f40b382d23d6a039c03f181d01c621187ea803f03641ef401b82822a5a00bc48b0f9500563af89368027473c00985e7099e01b400a8017096e370c7bd4015899e122c00a4017899e47340098227009a012c02484d3173a2cac8d88d03171900560098227009a012c02485e709a2134c6e18dd90ce2222c43f8883110a144458791808027473c009801b002a101c0f385eb09a2005c6d8801e80270bec009401f8e921e7200dc5e30bce190c00bcb0b0025005600b8013003e12ec0ab801b01e2179c2b885e300e200540c590eb0fb632a200fd1bb0037004c00b80f100360dd43fd401b8026055400b80f10fee215a00bd1cf003e004c2f385e300e6005c4258640802f006c00f807303ce179c2f584d30bc6190400b850d057e101c54588f311a2383c334407380260c2431e856b0aca170c0f383c106321344591893d05ba1cc4746401f8bc6179c32180130612179c2f1863f00262c7400d81e705ba1cc40e785e700260b742f1863f0ae2093c00f8fd9173e080a00dc57108f2006c03981cd06ea004c0ab80f10106179c2f183070c82087405941cd8bce178c0e6801b0c81073603980130c7a212c00b91cf0167101c0e64073a34e004a00dc3050027004c5c140178bce15ac268856509a6178c2e482af0c81004e8e78013080e179c2f180b300360a4c2f385e3016619046ee80b30bd60b0c009801b096a01cc1ba85730aca11bc18a908b002e21d2039c5e70bc6190400984d109a643b410e81cc803702cc2f385e30c82004c059837903c6006c119918f0026179c2f1846f00e607f2119c013016607340f1c56b09a21594269824d043a1724876401b83ce02cc00981e309a6135422e89a100360f045a78b9516ba2c5c59a8b7b040e1fcc80741fd87822d3c5ca8ba1160e2bf41ad839120f5078e05981cd83ce189c2f385eb0bc62ddc58b8b7b23561a4a059c4d309aa004c22e89a10c7a078c0f383c1063213448e291b11d1a24ea009c0132375006e5998a10802702cc0a891630166004c8e282b70bce178c31f878903ce006c0e6801b056e179c2b985650bc618fc3c48261056a0bd20e6c3c100662e04597828315e22d545b48b5f06ba08fc0218ae680373d3c00f82dd1cfd004e0598013203207f40f3801b18220f0418c81fd03ce073200dc50118221eda009c1e703fa006c608801307820c640e6cb7d1221004e60883c10632006c11980b3056e07f40f384d1056a2004477891112621ed4009825b15d60734128401b81662e0c2f185e70c7e15ac2b282b50036092a0f1c3c10632179c26885e304360acc0f141fda37607f417283cd03ce179c268856509a6178c31f88430a1a1e241118e911d5a0fc4457905f00721ef48e687b10f561ea430c8a63065e0dfc2d041fd8bc6179c0fe864284a30f04019866b1d0239b45a28b2d04ce2ba20fec25d0466125c16e82b70c4e0f0401984d309ae013c009825b1fce09440fe8b47166e176459c41fd83ce189c1e08033034e3a0435787231d0a2d6c0fe8b62839f09941e0831909a22df45aa891311d2073c4634283967e050c5c0425b942a096a119c3c106b60d745c74203902a0d440f38627173a2e3458b84531655079e14180070bd6079c6d8857105d5079e2b881e705d60a0a0f3c1e705060c1c2f385eb09a2134c2f18305000e190411984cc83cf0a0c0f3820305de101c14a42038506079c0a9845d05de0b9c08f812f040509d63358675063d080e0f3828305de0b9c15a820309a6135413a845d13423d2400983c1053e101c17e835305760a8431385e709a234a43c48bb10b620bc45418af5237e05dc57742fd96862bcc0bb8b8885e30f04019866d0dc20b5c5b38b530d790a4e3c4864083cf0bbc149829f0cd20a0c13a845d0ae2178c03781e7091e12440238ca910c50bbe1418275053e0dd484588ab10ea11bc00b429f800e0a7c2f385e31da50a7e1418571053e0bae203847885cf101c45f42af843a))) (q (q (ReplayFast.packedGroup 6 0x334402f8071034e34e469d80dd0446055410d8d01006201e4040807d111e345c02181fb001e09a469f81771cba3a040a1813b1a7a3154205840d1a663264276838e84d307ec03c8f5f194209a40a1813b05a909a606e80310086198473a901504d1069e695830919a201c469d80dd0446017c0aa821b1a0200c403c808100fa223c68b804303f6069c71f866b0d621ae41898f5f19420ccc2078b848667350c6808d33210a08e405c43139a7e05dc78341a7826a050c09d8c7d1a7a409462a407180be020400788751a56017c0d3830919a201e4040800f07fa0e8c10d8223193234cc0aa8d01006201e4040807d111e345c0218d4303f6003c2d885ad171641540388f31194230647a186850dde1bfc33783330a4e04d40a18d390c4e31f468a8d3c834f003c3798b110b5a069a0aacd43001e0d8c1af83591a7634cc69c86f316220c4c0aa405f9a560c24122805f1a81091666888130ade4064696405f9a560c246688bdd01aa086c680803100f2020403e888f1a2e010c1118d4303f60ddc69e805f06be34cc1228373880611ea122c30919a2100c0cb405f83f634ac1118079010201f44478d170086086c6808031061233445ee80d51dda334402f8135028604ec63e8d3d18aa063c0c9810508163504650856f1fca1a5460c8d33083a34e46298373075e091419b437782860d942508e8086e72f7404480d52042101c69f4309860a34b216acd3d059b101c62a42878596345a08dc119023608861508006842f0bec6964187856a34b20c0c19719a1003e245800f19a2014410b4179819e25e4536400f8916003c63e818108f504a61bb8dce820f083c710407181aa033c5ee8f31183101662078d32801f003c2458286801f125c0078d3b00e2328407f8059096e350469e842306c23fba02ccd3f00e2328407f800f1a76125c6a0822117ba041c02c841d2052328460c8ef1003a1a9a083cd3b075609a202cc0ff20921cac396869b0d0e04a402c8f4304d101c60078d3b030630640c38d3f00e2315409980f702f2041a038c18700e234cc007840b0979061e0388d33001e34ec24b84b7081e350469e8c5508460d8461440718306003c69d818700e20d6c24b8c191de21c5a0c3c18318320eac6a0417982f23d8482540718722041a007c497097612e46a08d3d1a7e04e421180711a660d742168ca11fde003c37b8395020f44845ee40719a8212ec69e8423097234fc0388c55200a32848908bdd02f20e02038c2cd0626049403881871d0e188c71d40719a8212ec69e8423027212e40928497183201c465080ff057a45cc35080070dda34b4303849505620e8c1e7801c80e30b34078814f1cb607ec189804d097234fc25d8d3d1a82041c8c5912117ba00b4066807106ca350c2718ddb06e613ec04f802b115a1412166cd41097634f42118139092e34e41ab8cc118323fbc22783af001e46f438f428799a2065c23d405b80b6350a134d02918310886758817101120e4c33b80ac842f065c65041d3832230620cbc0a305ee34b208bc6ad0d1e3db2051cd3f1a8234ac0a081770322306405186af0e4612740c78c7d022e0a8416a82cb1a2e3d9c68082a318aa3f442268d3c822f34ac0a0815d02ee34fc0cb830b032230646a0832301461ab4357868f0dba085c0c78c7d022e074c62a421791ce372447c41d385e60aec16682d70592189c0e981d58d12233a0e9c2290be2162c6d285d70ef2419448541779a7e05ac6508177036f063c63e4177832e34fc0b58ca102ee2f740c88c19024a350424e801d187a11e46d585670ada41d42e48d3b098609a41d58f411021069e07682b680273d3c84588ab10ea164400941159de20a1a051c49d14d9016e110805b1a660e540d3405b844206dc02d81150816028c69e41b782ee069e8148bdc8147129c11082231a56050410e8d010062085c68b804303f640a45ee817701aa28640518e331a71045611082231a56050410e8d01042e345c0db81970902045462a805b20463ddc34782390d5a3cc45ee80d5086a069a02dc2170442345c02182231a56087468081fb00fa01e403584810d761ad4348805b0a72074c205902318a9074e11082231a56050410e8d010062085c68b804303f601e40cb8d3d09821e1c69d836101ba19b202dc6bb0d221afc38d8141006224ac69c902318aa102c1848d3d00b6129c22784211a81028e11082231a56050410e8d01042e345c0db804303f601f403c81d303aa08e415082a31e6231545ee8de101463282184c40b1a7a129c50c41d182d6057411082231a56050410e8d010062085c68b804303f601e405d80cf084e074405c830883a305ac11082231a56050410e8d01042e345c0db8239087607ec7ce819f17ba1ab404a86b90542074221dc221086b12746a04427983232840458c5505461f5a184cbdd072a34cc2058d3d094e202c50c86ab1a7239d4189892b17820e8c7ae40a381aa07ec051802d081634f42538a191a720c246cc836107261c02184c3bd030e14c442d42e597e62f4c2508bee843f1704263414988c618840a491c90c8e087c2e583ef07e21fea10fc4630292191c10f862123920b9424588af0611052624584630a82150c44084c102921dea184c6470612131a20dc45d12c50fee25583df81ba0d841eecfeb089d01ce043803f01aa00b40398e8087af) (ReplayFast.packedGroup 6 0x3b9c37487131b56151c43d4177892e00c40b0c0f90039052e02380490329051e2cc8cb8822f123c383839e822735fc56c8d7082170fe432a404b809601240e140e18596351201ec26b001d00c608b87a50f8e00f43df804b008e01240ca81af06021edc0078323006209ec2b18dc904d6348c24886a6807b1f1c3ca804b007a011c02485b101c21ef4309859f02160bfc18086570226003c3d2832300621e3c2b191291c1e07b40688e512222287c68d411782ba1e943e38dc90f35042e3e38047009206540ae87a51b920c8a07cc4590781038602687c90f8902ee2c580b98fc20c8a059cf7d082e105421b8603125502b630588df081102ae12e808705360d02021c0430c09028e8bd864e810f181c456825c810345ec7d7407d811a0a0a039c4911c8e1de41a78dc080bf09647bf863e80b7001c47b405988720a5c8a6841280ab0dec23284610b9a141c25a847880870c8411a403f844e2a4200cc45d003100ee0b58e88806b17842094031983a00c417b8c1a8063012c02483d6801f003c0188c19007634ec3dc80351a7a00fc6a0821719a21284007843900dd00ee01a803b1a7900d610b8cd1008600d40598d3a806b00c460c80351642054c0ac8d2b18aa00c460c8217001e06446508c3f1a821ee401f8c7d042e334469c84290eaa3d5c34c82a1054639b46968d0100be08441434043807e31f40188c19006a003c0218d3b1642054c62a80550f721d5402d8d3880ab315410b8cd10d321a3c02a8f8d1941015601881d2808700c460c8191007e31f40218c5501ee085c66880dd187e3742021cd41042e33440218ca1080e065a021c153042e334401f8c7d026a010c5ee86790722102c6994043807e31f40188c19042e334401a80e11cd62ab41b88d391a6610a481383c915d900fe0188193183100ee6a0821719a21284007814300de10741fd40318086107410b8cd10062328401f8197080e315401d80cf1a8201547a28c7c80ab00fc021841d0062328410b8cd1032e101c62a803b019e10c42018d391a660ebc1a9800d0d623962021cd41001e01bc0188ca1007e085c6688197080e315401d84a31a7641d45ee8043091a12444974043810e04ec5b2403f9a82085c6688d3d028600ec00784a114da1abc391804306c200fa021c21719a200ec69e8143094229b435787230d5a39b43558e75006232840cb8481019e003c5ba8d3b20ea2f7404380ad01561f4c819858d045216a4385835d007f113c20e806e807700c465081b7000e181c10b8cd102ee00c465080cf001e00ec695824520ea34ec01f8d3d080e315469682a91a821b5c251825d1a7210bc037403f8062328410b8cd1007634ac12290751a7604d4067800f09560d84037841d07b900ee1698125000e00d41658d1703f235040038607042e33440bb800f080e34f4250806f187a10e449b8cf91fea052c0eb840f037a2c22018c0bb042e05740ca803100e6057410b8cd1019e11ec6a08105028e085c6688407081e34f4699812f09420d7420e84e4806301cc10b8cd1019e00fc0078177007601640218407081e3404695806f1a7a07046998031040e10741ae805480e7085c6688c5502ba30fc0678e5918aa085c0ae8c3f01f2022c0b0405f8472095c7ee8bdc80b3061c0034043842e334420387b31a8100ee0ae821719a2001c5ed82bb1a5900d602f8c55008600d469e814500b232840c2818f0322334463e8d411832108c25080cf0076381469d869720ea1aac409819e80bf00d469e8059194207ec0c2818f0322334463e8d41032e306421184a1081e033c699835d04f900d610b80591942010c169807d0102003c66880a3080e315401a8c7d00be11d46938071883a01ae00382a103b5017e22e8cd100b232846a0803518fa010c16980a3080e31540a0800f00de128c69d907517ba204c08b8dec806b0164650803502161a5202cc15d006a010c03c8081001e01ac0048c19042e33440a0805907ea05541d18bdd0ade40cc6a081790d0612742508d3f1a7a101c02f405999a2033c0a0815d03f601e40408d3b00e201cc05c83a31e861a1473a866f0d5600bc019831300b23152039ccd117ba15bc03940b99a7633440a0808b017202d40118347083a060463e84311a8234f429d8fdb1cf2113a0c0c0cf01fe3d9434e8f731a5a095c6804155915621d41dd82b680e30d6c1b08d3306e634f2035c06b03163342035c035001e1ee469d804303f601f403c806b00e202ce2518d4080e340a40ae87ff0282003c3dc8bdd1d6200b469d8679033e1ed41c886af1d02248469983d91a8624ac29c893480bf315407c8e3c806b00d410b8cd080b710a46a0403583f6010c69c805f194205545ee87ff00b6035401680451a8202cc6a1821d1a0201c406a802d02823a0471f84a10d2234f401a82cc8167010c0a0804503f60d64776405b82aa2f7406a802d00be010c0a08ca11a7207ec03c8081001e34fc02d8c19030234ec1fa83a301663d0c3428f7503a2350a02dc15517ba0354016805f0ffe010c0a08ca11a7201140fd8d41093a3bb433c835900b506061898e772029055602f807900d60c6a02fc05f030a060202fc18f1a7201e47af805f030a3342038c35706a634f42018d3280bf2f746a080d5005a31f402181fb0852064460c83af20661a1434d88731c0a0b52021cd2b0612)) (q (ReplayFast.packedGroup 6 0x10740b38d5b094e05ac6568093089e3d3c1b08d5682cf10746ac848b039e113c0b38cf6839f0d441b080131aad07166a282010416083c68e8d2d03e6357a0dfc433050503ce17e86d0817b40441e48425017900e61b780f3007106ce06e87dc8107084c0414187920200542da8934802b24e400a806f0c4e2024059c82b1df60e646d640ab830e16c405582170b3615fc0d981bf0166016c2fc8073126e26c40e78fc28167061c0d980ab047a06fc3e187c1042e07144848257048a185c059893684af23343e187c106fe166c2bf81cf125a19540a3878f0f1a1c4c39483b1076a056c19680d10a1a0834163893f099217dc3a88585050a08c4117827f08021b32122c48b092e202423d818f00b106fe05581bf1c3605744588908847b02ac0d98187042e166c89489088167166c248823d1f5a02ca120c33b22c906ce83b81878156085c4a685f1030e143428c89410c06362c3bf86d303660b1c7c988f903960a920d9c94d0482233c5528322830f02ac4a682170afe090486740ab8156122c05585b108d2130425e81b3048902ae10b859b038a02ac220845d030e01bc24884830216173c6e6418786fe166c2bf89390b0e24bc2468dcd095a174439b872f0e261ca412b40ab8bfe085c0e280ab12720964246892f0c4230f40c3826a84b3161c2ff8269064e09644978621087a3bec135c5870afe23e402787ed08320c543c0426986fe166c2bf83b11d921c3a12cc939064e0cbc4a382590f022dfc284894084b3187c2ff859b0afe1ca476785b68157085c0e280ab083a01bc11ec57f092618540a38e130f1e1ca40ad820d06fe166c38983b501a20ec419480450e120e6c3c586630906042c5bf884d088e09d2055c21701561ebc3d689290922410c1a780b28157085c1bf859b038a15fc31080ab090209643f4832704d21c243898729109a0e741d9815b0b760c64286823d05561d4449842698f1e410a12cc6210b361244125871307620c9c21b424b8f021e3c1258e368157188423c81bd0155095e3b88322848b216c5654217842e0322120c75d0cc6362a10bc899124e07142d883f3123e085c48e848f1af1085e22e892711fa25fc77d88ea838b0f440648d75079a11a40d784c4837f24dc248892482c303741d38004825704ac485815d064637ec72987851dd6246a095cd8f1236015449340c5925e02e61db8589017223fa059c483038a0f6c2bf85990e661d6c25684b10b7616dc1b2814301b6083479240ab80b2013c059407d80fa239a046c08d077d01562f88445091a3732018c0310156267402a899b091e269a018c03100aa266c30780c50ef20d3c32c89a6818b02ac4ce80c5006103d624384ae815701540f3832280ab265c055899d006201544d18eeb09060f6c3bc8597069e149426e89991676269a055c03100aa268c20e87e7092e122c12089970646188c24480f480ab02ac4ce8031134e182c4cb8589035e0c8c244805308820cf402a40ab934e00c4055878b0cc603167758996815700c459d89990b5a363c1c184dd1b56149424080c502ca058c19180070be6267c2c782610c0e010c11b81bf04b61b44201812b042d00c64d289a70062266c22e80ab0ef20d3c19180071c4a065c29240ab8156268c018899b134a0584415899e82c32694018899b0c423b6c2408240815700c44cd89a50c4209144ce89a708ba09941918007135e08ec14d877902ca0d3c0b080ab1b6d090623c8323037a001a018c323000e181c4d289a7048a26742478615090e095c4d182410ef20d3c7248e130caa14944cc85950c3e363c0b2803084833cdc76d824084af19743834245892e09144d28249835e0e12122c01d064509064cf8887129d02ae2488998806300c405540438062010a043c031010d01560188054847700c41dc4235806230da114c0310475089e01886d4844700c427b421b8062142a10bc0310a7108460188870833b00c40ce41df80620b7a0ebc03103bd071e01881c6836300c40d841d3806222a20e8c0310ec9070e018884a838300c441041bd80622a220dbc0311605069e018887c832f00c41a141878062274a0c0c031116d05e601888ae82ef00c445640a1806202820b0c031114d052e0188472810700c4450406d80621d2a033c031113901360188de6805700c4015404b8062020a024c0310ff5011e303826505621062018c067006200740248047009a012c1e18067006201b443185af10f501b602581808093011c026804b07860124188886e80cf012c023804d07860f0440e83c5062213e2025c0490482125c024803100ce01b400e83c1096a36ac1fb404980920bec02482ff00950126018814b00921224243816110a1052e026804701f316b41c183ca8093012424b8031003a03e4024c1770296061c40e8049092220f443b4049809a012421c8809229220b20a5c06d00ce0fd40bb814b009a011c0bc831102ba21dc2f888250aae37ba0bcc06700da0fd440e806f030205dc02687c902960574018886b000e39240bc878a830f0a040374181809a011c18841798062198c79b8edb02f220cc44387cc82f3198c6d08faf1e22193a0bbc8610b1200c40bb88a3090e052c42483a102f211dc124887b06fe1ff42d48e0082f3052c424803110c216240bb88a3090e05740bc88c10be237f43fe4179809a1f2440e88b51126) (ReplayFast.packedGroup 6 0xce27980bc8023000c0068d5701e2053c0028c850082366c10983691aaa0c3c05e801109e200e200fc08b000a321409c869d0d3203fc001800d1aae03c40a78041003e34b40508d5f1e5a341c10c804b06de0da46a98d5500660c3c05e813d002213c468e8039836a07d200fc005190a04e43438003001a355c078814f00823efc68e81291abe0d941068f2d17361c546838d5319c22f9a006c00b001a32b400f80cb000603bc00780e3183a03a45f3802d007235641b08045074601ec1d48d55068e00a403c804f1f7e07c468e404f8006007c0748be70016003465680cb01de003c0718c1d005a00e46ac8361008a0e8c1d48d551d8e354c1c8807b068e0c3434286f50b3901160028c8501fe3d0c342869b210e404410681ff1aaa357c01dcce71a39007e00f8039880e003423d402184a60af200fc01f0016008401c8d588043122c037401f9ab20d840028c850272003465683cd0006053c0208d5b0132007c5f3802d02e20e4c06c90390cf619fc391866f0e0607ec1f2804b089e115c21285231aaa0db46af401f8006053c779800d023e02d401081d6801b00346ad8d5d0936000c1e6800b00de060c25e81ad183a102c6a9835b003e301c5f3400d8016101c6ac800d00de00e624f8d5c801b00146428003080e356409c840f1aa633046ae8253183a44840068be68017000c0c2800a801b033424f83ab072d002e0058d53001a35641ae8005190a32b46ae842d083a00346ac8005190a32b407f8d5d057a1a7421c800b1aa60d7409c8003029e010424b849f1aae0da4113801303f62f9c3fa87151a5a307403380a6801b0034013ccad030a000a006c4072285002e205840f000a36ac02c400399ba357410b8003080e002c003829508f2301c8bf81b70ace03ac76c400b830e000c22c80030016101c261840b1aa6001484e8e87205a30741d183eb00fe356c5f3829520e5002e00184070986356c2058d5319ba07cc6ae8005190a3554214803b195a41d46ad8005190a337409a8be7052a21e41ca8bec8007014c00282531ab2321466e8d5d026a01bc21c82970006002c6ab8369081e004c6a98be706ba03541ee400b800a32146ac8253026a0f7a001ccdd1ab2061c0028c85026a01046ad829502d632b404984131e9e0d9c6ab80dd06c2113c38f87251cea1a5c15e8003001638fc7ed81fb038a30740a88e6a800b00340c48053004e0014037400d804e00140c48cdd001a3f9463a8c5f034232b2013c18919ba357424e8d5b094235642518d5706ea001424b814d080e317c09d8403015e344c2ff81f318ea04bc1738cad004e043431a8f8d203a357c6a28691020e3552006c005031231d412f4005801a35640c48cdd028610746ae84a10072354c1ae844f0e461abc0028d5701ba0692002c045040200146aa836901da0552022cd5d031233740068d59094208040a1841d0072354c1ae844f0e3e39d40028d55009e2f9c06a83971aae01141de891f031a14d2022c04f2066307201cc18919ba00346ac81431aba128420e804f008a355c06e8361164e113c38f872300721abc814818919ba050c6ae8be70726356c20787a1036501160028d55031233740068d590286357425082010f72307401c86ab0e3e29b41458167081e0a5201cc18919ba3074067804f1cea3d0c0c78cac800b062466e800d1ab235742508201064e00143f48936800b01146ab841d001a35641ab804f031233740a18d5d0942113c38f86fb06620c344338d53066e1c9401c800501b6035406781ce807307ec28b81c50072357c0078ffd040a341a022c41d009e00346ac8357031233740a18d5d0942113c38f86fb066e13c44338d530e4a1c641938de901ba05841f181fb0a2a16c46af838d1b29003620e804f031233742188d55008a355c006813b18be101c2058d5b206e354a006c18919ba35740228d570946037410384311aaa080420e804f030e097c0c68c1d001a3a4a022c18919ba01740f9804480bb10c46aa8433083a013c0c48cdd1aba050409d8d4518be101c206840b1ab609746a9849d055a219c00386fb2265011610384311aaa0114219841d009e062466e8d5d033e12746ad84070806101462f828b1aa602bc12e88670dfa1bec34786750cc2047418f81fb00ba0a8426c8f691a0d067e20e8189033e063c12f420788623554100818919ba35741aa83531aae354c20584030516356c24e8186840306241ea41cf9a5a2f9c1008c1c833f013c0c48cdd1aba1acc0cf404f809e125c0e7818900a6013e027820700dd013e02782078746062466e8d5d094612846ab8d59040e2bec60e404f883a013c0c48cdd1aba073c6ac82451aae0eac11e8c1d031a186a122c04f03120a2c0c341cf809e317c0c48cdd040e30740c68cad0c3607cc8c1404f809e101c1038c1d031a11ea027c1cf009d07ce06a80cf03e62f9a11ec0dd06c213920e7cd5d039e355c1d581931839073e0c480531fca08f4303841d1ab2073c6aa829f05260ab449b910d109e0c2a0e7c23d030e062466e81431aba0d5c1d7844f183a1c8c0c686af039e14d211ec18919ba357410bc49d0942356c2038d58841f004c73d42079aba0e8c1d78deb1aa907166a28207038a341a09bc13705fe3512100cf31048e09541578ee283e740a460e41cf834a03740678d571ff230720b3cd5919ba)))) (q (q (ReplayFast.packedGroup 6 0x24340558922812b12840914093924e251c197892e80f7188403d408b825a0b5a044c5891521004626184bd1552325c0ab8010810f01941db40858e4e1b4c84990b30065020e7bf834d07de172a03fc09b032901ee21b833f1b1e01d60b2808680e7188411d407182b218f4732406d81862e42006c00d009e09c2033c06712f501ae17d800280cf24dc8a4895e80bb307c49b405b8be61492015c23308fe0e240154059885611fa02bc2f30005014e24784451459012e16d82d9009500ee029803a801b0034138405581d20bba027c0ab123501361828002808b0ad4001403d800e005a01cc0c7046d008e7e580230732005c19185f9007221644859125120d00e6240883e806b093448d402f836213141f883ef009100a60d8802908d2120426383f107de00bc2ff858f106e40240268f7c805f077c2ff841702a204241088ebb006900a6521846909023df438e8543005205e40a78052805306c41c340258532185c1d640178052005c6d5805b002e23e424080250b5a122c0c388e90b12009c4768615091e007c81888f10bee3c2a013c5ff0b5a0e0c3108d8f08ba0e646d6858f04c2027c0e34025802e1d5c47a857d030e23a4012878b0cc63ec2012c18711f2005c38388ed09ba38944794017802e23b401288eb11f223a4014805b0292009c0c388f10bee01ca014d1cb11f1009e2c488f90b4a05243108747030e117418c8491090610dc8be83270e0a1c347e24017804a23ac47c8017030e384c3c7878b0e12198c47480550b12120c5bf917d00b60f4c478401791d623e424985a511d2162400b905100b5009647a80ab11d1008e22e80b280430bd40014015802a0b7400f830b030a074c6574015803e005428388a505ba007c00a86470a0e0bac012801f05ba0bec00a85cb0c0e006403786410c3e31fc01082f30542189c1618f67004e1d1c84580230b5a17142bc80291216246c4a0822d0532120c19540299b1e063c0c88c33005204fc04e800e80530b5c36d868f005200bc29f82cb188500be44b8c728053003c5d3853f0d81008e01382f3003e00542e586270542181c16e80190c8e190430f82fb004a0084161874721163d9c0378c7f0c1215141a690c915f600a403c8c13004606645d28bb9005e1a2c33686e105ae00f409f402f9a360b5c36f8e3f1ac23492013c015004d00a648588cf128e249c116916f0b161992013c01f05ba191c2838026804b007c16e80150c8e141c0128747004f100c23c4025803e0b7400a86070c8e19042a280210a0e0bcc17586090b960b0c0138fa50049009e30483f500f207940148b9916021204012c29122021942011cf6708de187c63f8627005e2c840f280cb07da03b46028075005200941a685fb1732114466f8c331be5005600c80230a1a14b40e98037018a14dc01385a722de1ba47298e510f0a1e4c364865b1c2624ec247826d1db600542409150806f242c01b8946804714b400c80230032007429b82f30c2e3ecc3bc848705221942011c5370a1a00e43a286c900462b4c116829916ae007201ccda10cc645bc52d801d090e3b6a013c1031215008e286852d09d1007e147828d00460a2400f906b007100862f28c88803f008400f828f051a008c013802f007714ec0374039805e191a019c5f5054900be236846f0095009e0a5848b043e191a011c3030005008614787db00921504153401f860e000a009d175129900460e180a109790036055824c80170b8c883400580d63462001c00b1ab200141298c850006317c07b8133057a1a643478f9f04420462005c005190a000c62f80f70016125c0068cdd03e63744005800d0006122c05b400d835e002e0028c851aba004c656800b1aae000c62f80f70266004466e8157003e001c08c8d190d1a1a4420e84291cea35541b58475001a35141658d1d0316020c08a8c1c803f055c0028c851aba002c6ab800318be0a8429f81db0d2210742148d5506d611d40068d4505820b2c01d40139aba002c6ab800318be00146428011030a3372008c0f701ba128c6e8807100dd00360028c850006317c099802f008201b431e800f1abe037c1b18b508017002c2408375001a004465683cd08820014642800318be03dc099818700262f9c044801f19ba12cc0ab80f10e6a3684693811900921a346a286a30592057c75183228017002c66e801f801a000c0f98cad1ace317a005c375001a00446568005190a000c62f8133031630746ae808b0d4a45cc6aa841d001500466568003041e317a006c0030022003420e800318be001468c8c84801b000c0068011830a0a2a006c18500de41d45f38d5d000a32140018c5f01ee04cc00680111aaa123408c868d1cea40cc3dc8c1c802333740028c850006319462f400d99ba0014642800318be03dc2148c411ec9002e1ba81571ef603c402585ff185a38c463783bb03de08541144003804e001464280ff02ba000c55a8005190a00846ac40038d3e1b840088d59000600346ab80f1029e0dd402581fb000a321409b800b202e17fc31380491a8a0b5c16582a11a3a0afc30f80848023000c008818b183900460028c8501fe000c0068d5701e2053c045801f00ae03340688be71a5a02840088d5306de3d3c0258f35012a008c1638324802300346ab8003029e02846af8699000a32140088d1d006635541b4806d01c1) (q (ReplayFast.packedGroup 6 0x13140db848108063b6c3028050811f1f043e1850d058e24fc2fb87510a36098c0478772814345240134043804e0c8c30a85a70cae1e2c1748017006a125c331878f0e520084139828904e215f42dc850d058e1ca42d3857d0b7616e41b18df504de08b40288edb0ea20e941c580d31b9100d60108043004e0c8c30a85a70cae1e2c174801705e60a243318f5100a200d476d4051a29224fa021c187091e185401383230b4e195c3c586630f1e1ca4116802100a20bcc138857d229237240ae80a1127e0784021811f058902863a8837d0141010e0218fb8814336a476d4051804e0c5c00b4021804e028405c80210f1636843318051102d008605980a5016a008470980c8817302cc01081d4816b1d5c05040b3814202d405980a50a5e009a05ac8cb118e1d5c05540a58142226401388cf014225342f88da50ef2372c11580511b110086017802081430c8c02d8026812302840c3401f803e172c02981b10c621312046c61f00a501f61638b2880b745bc72987850f2638b448d85871e45014e029805b1282160c0138323002a425c00b405b803e009c2fe85370ab20c8c320894705a6068a029c02712fe005c017c0150645009e485805b00a6009c0c3808d012218d4017807d120d024601c80c500a6023430f852500b623f401381870ec6143438e408d804e061c029805b11f602ac483808d08d200ba046c053004e290c0c3405380a6016e01380b880a7242c47d88fd0b4a242430585890be2009c0c3806516da031201cc02700ca061a013c90b004e242401c88fd169a23ea01cc027121223ec7758779069e00e424780c509ba38942924039804e242430580a50ca9009e01c802711f900e647d858900b6120c02985a5092219543c7878b0e12198c8be8b7f06321d1c481402780a6024401c80c5011a009a01cc0530b5a00e43bc834f0fca02962d38322807323ec0298b7f0072240a02dc0530122182430a8613018a149422e8b9280a7241c029890900b601f6055803280a700cc02983db090604c202dc05b0a4a184c2cc857d012223ec05280c508ba188431f807d0a1a17e405a40a589060f6c2cc857d0f461e7c24780a50496042c0a38729088e110c0ad820d22a5016e02d89030b32024430f852b11f63c641ed8483018a123c30a8b790215016e2fb805b0a4a137471180c480b7016c01940b98eae061a05acb411c8d014e055805309ba02e2029c0ab0eae061c24180528167252c48381a9015f241c4a580b3016a02bc46591291b56073205ac017049e3eaa057c271015e22640c340af892e252c13880b5127a17dc05740b58bde0b1c191834b128502ce4a5890709020092057c1871c8e245a056c09b12aa15f44c187e112c9029e471894c8137026c13b89d9013b166489480308137000c043c2f9001d018e849894c80b7143c4178e0d16fd00ce0438a33006628ac2fb805b014e28a42cc858300c6149426e87df076d018e0438a330c2e00cc51585f700b6029c51485990a1e026c03183b681370e8c20e8dab09023b6c39f87812026297a02dca33010a28c4043803314560e8c30b881b103e016c1db80b31452111424788fb0b0617dc24380f50332066c1a48ed10a3e14841f084ac80b7021451880331456021c5198dab09ba120402d4085945e28cc057803314561e2c3318edb005202d45144039803e40c2019c033000e23ea019c033146213d45198525013a256c042850d007228ca042c0331462021c0428a2f0b1e16b400f85c4810b00cc51882dd01360edc042871d1451026e0198a3105ba17f420d4085892e28cc2d881170f16198c47d84871e6d00ce01980c280c73e944144033946600cc28685290073149470780308067021401986070da207742c78db5010e16b4031838304c200e407c809b05da1d82042c0871e320edc04385ad00c6256c2c580330c0e28cc2f886171b4a3b343c087790ab61b0c1a78db30cb20fa42478a2880c700cc163850d146617c404383a30c2e206c40f809d0a4a00c42948a2f0afa449405688530482354413c8145094a018a019ca330be2185c0199103145d00ce019895b010a28a48ad80868067276c6d3877f0da61c9c01990930396143405e906d145d02164ed8087010a256c6d3877f0da61c9c019909305c2072c286844520da0edc15c8a2e810b164c4ed8603010a1e3451980af9c5a00c2043c08711f50276163834b0061021e5198617144a02742928087145e032c51985a50922121c0608e491c5e28c43c5895b0cc63bbc76d89db110e28aa043ca251466185c0578779069e38dc0438491145102be2be8faf0c9a28a42f880af1461021e5198e13010d032e51480c780ca0072060c491048502de3018084813b02dc51780c7146223ec30f8a3320861e2c331857d20a6276c2ff8fb71f5e3b042408a29145611a404e80c0818f02dc061ca2f017b41dc51940b79466185c51285a5014e28a432b878b0cc602dc294852d14563b6c2438034816f28cc30b8a250b4a029c51486570f16198c05b8a2b016a3b6a05bc5ab0b1e180c88a919b1ece430c28140a7810e125c20e80a6816b121c47d40b3892e029a057ca33010e1d5c5128493083a11a42ff848b0826105c7638fe50225029e00e88fa814304ac4a6409f830a2ad204ec265055a105a02ec48700b900d60c384830069026e1f383448133) (ReplayFast.packedGroup 6 0x1c00f8627004e002c23d8407005605a404b803101621284655403182d2006c15d8031094205d2018c02d0092010c65a8c9d193e112411f80248057007c313847b080e0b94013401f8016001c23d840709020484207801f0062001c00d8fcb005600ea018c03100c6009a00fc01b002a007c013402b8c8e039c02b400b800e11ec240819508e204940828fcb081e009c033800b003f007c5338e2d0f16198c79b8edb0405007e040801f0b16160c0fe400b88f612042388195020a04940338611001611ec24080070036019c20785f10146101c79587811ca200ac0cb808f0821019e0038fcb004e00c40318f2b0efe1b642f8861122920a641688ae303d200ac0ec895680c7007c4ec406180e62dba02ec0630c8d011e5f7823f1a1900a604a804e8037000c04a801b000d009e02e89370be2009c52980a31391009e49b9149006624dc2f888410061008e1e3853a802301ac0088407004600746c78c07030244f40df8f80804700345c880118022101c00e80011f02301c0138c750045009e00687a1012a006a011cac5079a008c00e800d041207e47344023809201c401c4001803a100c2028165080e11dc008819d0001005e2198431234a01d2000c01d079a01dc00683cd05f202540008039214a082400981e3031e39a2009c2b300c100460358011001a101c201893708821204003806f182e162400b847f02ca06743088013108a008c2868511011a2582011c349126d005e006800708ee06f44238433229d00461e6806b001a101c2018405002211fc6c7800700de159c2ba856d037a060422d80011e0a10cc087807f005601ec04c808f0a9500461e6806b0806120423b8010802700a414c8524802305740068937000e01bc0b28c17033a16242f886530efe1e0c3548049012a42940338bd9015205ec0be813b034a1ab4347811b01fa03ec7898028801b0044009800d002e009c01180bb03a9008e00e8027001a005c0248013007e025476c81b70902008c04991490026251479c893e8047181c02386231e0a08ec14e8165142500360088023001a004e009801c801b009c00684dd229201f204cc21d1c0501f600e809b0c2e410c3c78e5101321a044a281d50646383c286807c8133026c01889650a4a425486c8e0e812f328c64a84a11949022e105808a812b0bcc00e405381ae036c5e9404d98ee323c2508c8a807b18c4178401d800e000c01e82f50646009c6ce8e530f0a414c01f8017004e367472987930f0a1b9c0538ec1223a02dc4a040178022188400b401b8092013400e801300363234007401d8b32014c00e806f012a257c2a78950812b15f42cc9129006209dc30b8dbb1aa1014e83b80ac809b0124029800f015a0134204878b0cc6452401384870ba90136026801280a701240078fcb0022013402982770139014e30b86810b5e2572026c1010afa121c7db87791b963a840408956803b092400e804c802f014c00b40939ea2005a02cc059002d00362d8800c812303cc00b4015802a005a047c25b002d02361ff801681130bf400b408588ce005a041c097002d01ee2e3801680e72aa400b4065920a005a031c1d3002d016e283801680af070400b40518a5a005a023c5ab002d00fe2c880168073172c00b402582822a3a00bc017007201bc01280571292014401f8483008e123c5f440578b1200fe012803f1291005e24b8039002d01460128949007229148a48ac0804b00e4008801d00a2121c01280890102275a028c0390022007424384bf14ca01443bc834f0e710146791808480730144032805700722b3c0128a4e8073019402b803912923cac3bc834f008e3c9c8a484be808f2a4453287e313ad00e6032803900d61884132845d0fd201cc14d807b05da0fcc0238cf680af121c53e4051804609c2027c049061501360d783d5002100e6003803d007225fc4a5404985f2000a021c19310b900de172809513c500d66c084a11b0d00be66b8cef17e233d2014c5f10a4a184489c8acc8043013404f8007030a0bec11a401f890e009200dc497018d005e00e801180220312009c011018a004c011894c8027009c2f88057119e08ac6d291370ef10046010805700260c8c00b80210512164401781af0916229400884c10a0e0fbc1f8846b0a1a088c01b4017803600bc0484013805e252c00d894d0042005c829877f003e004c2c980b6803f00bc00b90530efe1c9c031801b804e006c02d8322803706bc24b802f004208e420e8027091600d4144808d22b200a40e8801f066a024c0418ce51a6a1dbc1f783f1002e13ac024801b1a8d00d6017894b0eae013a017c035004e25fc00b82dd0c2a00840178251008606ec2f7861f030e123c32c878b0cc601445fc893c80a30a6430a848f0cb21e3436c91610f16198c3c787290e8225fc00b81bd0c0e166402887a7122613242fb8edb04c60a14240840108fa05746e38231045e197c35b86f1011e35440dc84de811f146c28e831d0e861382028c5991f760f6c241850d0672042a021c035004e25fc00b802f064638b43c58663004e37240ae80af1b1e02640558889122900d601383230142372414c8035035e010c01086150b4e195c3c582e9002e0bcc331878d0db21e3c394822d001e0c2c16982db059e2dcc09380ff03d207fc0f681eb03b225140d382710afa09ec0479165079a))) (q (q (ReplayFast.packedGroup 4 0x1243038023007203940c8818f010a0724000801104ce18c4028817700be100c8d240118022347a000c007031e11740008d1e80270084004801d0032002c001801b0092181c154803901ca097403884030c46004a004c01d0042006400180950036012430382a1000e009c17b81911bca126429d8f6708ee41d40448091174a021c1728009005a00bc01b801f006a103c2508d651a1a011c6624027803200ac0c88006803300840058003003a009c00c806e805700840018095000e00ac85682f7031e2ff4734804d006e007c25080691a9500ae010853a805300cc012c00702ba3b9a010c185000d007e00e82bb000e406400d808709320b946bf8d4f11c2103c016802506ba35a2007c08b0c6d002e1ea81e6800f002c00d8007007e36f404a8065215e0152005c0070016025430d4007800e003c00d82dd003e008402e401f8016107a007c06b0036012400f8061003e003c798801b0092002c0418195004e00e40368225189605bc25183791a2637ac201841d017d007e845800f9722002e70d8007008a006c00581ab0092363c02c400b8016003c0148f30801f007c23d8481022200ac79587830d5205fc23d840702ea00b423d8407003e001c31380270056013c15d800b0036112422580491506003c0298cc303261af4020804c8057) (ReplayFast.packedGroup 3 0x22457f861f18fe021c0458c1b0d962f82002c00900020dd4010800b003a001c00880210016001c004840700020dd40018095215a00740098bbf000a10745628f8100962f8416581f917ad00165de8005177d004e00b80070012101c24080010006025485683cd0882006400987830cce2e9c25940178042002c0048407090200041ba801d002e004c3bc834f1b96007c5628f81009607e462882cb18b5007e0048403003a001c23b8165033a000c04a80250052149405485b2802f120400083cd0012110400c817309661cd433180138006025426d40119a26100c00b40018026001c01081650012007400c800b0036)) (q (ReplayFast.packedGroup 2 0x485680051dca025400390ad001e06dc14d81630576467c0a98fc91b56086c864807903ed003e00d80490542001c31382dd002a063c0c88ba5001e00f402d8478801f006c5d98c33001d00160018095000e0004856802102ca002400e801b00920a8423b8407000a189c16e8015031e0644619816d174a) (ReplayFast.packedGroup 0 0x34001809500420074003800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24878 : (runProg 6 (evenMask 217) (s24878,get4 s24878 0) p24878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h62 h64 h78 h79 h91 h95 h96 h102 h106 h109 h111 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s24878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4265 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),Z5383,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2099 57),(R (R Z6916 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z173 68),Z4598,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1207 u32 32),(R (R Z5692 u102 102) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2348,Z7246,Z2348,Z2348⟩,Z3382⟩,⟨⟨(R u1 Z401 1),(R (R Z4819 u78 78) u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z6054,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2659,(R (R Z7511 u64 64) u128 128),Z2659,Z2659⟩,Z3647⟩,⟨⟨(R u79 Z732 79),(R Z5186 u127 127),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u117 Z1909 117),(R Z6550 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),(R (R Z7848 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4376 u93 93) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R Z5414 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2194,Z7014,Z2194,Z2194⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z219 65),(R Z4670 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,Z5733,Z1288,Z1288⟩,⟨Z2461,(R (R Z7342 u64 64) u128 128),Z2461,Z2461⟩,Z3430⟩,⟨⟨(R u106 Z482 106),(R Z4854 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u106 Z1746 106),(R Z6194 u30 30),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2681,(R (R Z7626 u64 64) u128 128),Z2681,Z2681⟩,Z3726⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5230 u87 87) u93 93),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1950,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1950,Z1950⟩,(R u53 Z2818 53),(R (R Z3994 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4410 u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5552 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2242,(R (R Z7067 u64 64) u128 128),Z2242,Z2242⟩,(R Z3100 u128 128)⟩,⟨⟨Z304,(R Z4728 u127 127),Z304,Z304⟩,⟨Z1337,(R Z5813 u127 127),Z1337,Z1337⟩,⟨(R (R Z2503 u111 111) u128 128),Z7400,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3527⟩,⟨⟨(R u4 Z563 4),(R (R Z4893 u78 78) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1803,Z6318,Z1803,Z1803⟩,⟨Z2709,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2709,Z2709⟩,Z3780⟩,⟨⟨(R u65 Z845 65),(R (R Z5284 u87 87) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2024 u111 111),Z6767,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2904,(R Z4037 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4512 u102 102) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,(R (R Z5580 u93 93) u127 127),Z1125,Z1125⟩,⟨Z2273,(R (R Z7151 u64 64) u128 128),Z2273,Z2273⟩,Z3319⟩,⟨⟨(R u68 Z361 68),(R (R Z4780 u78 78) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1436,Z5954,Z1436,Z1436⟩,⟨Z2585,Z7466,Z2585,Z2585⟩,Z3586⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z5109 u93 93),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u4 Z1836 4),Z6422,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7802 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3829⟩,⟨⟨Z908,(R Z5333 u93 93),Z908,Z908⟩,⟨Z2053,(R (R Z6838 u64 64) u128 128),Z2053,Z2053⟩,(R u121 Z2930 121),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4289,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z5389 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2176 106),Z6935,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2999⟩,⟨⟨(R u1 Z180 1),Z4610,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1223 96),(R Z5698 u102 102),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u62 Z2368 62),(R (R Z7282 u64 64) u128 128),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3388⟩,⟨⟨(R u65 Z421 65),(R (R Z4823 u78 78) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1649 96),Z6106,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,(R (R Z7545 u64 64) u128 128),Z2663,Z2663⟩,Z3675⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z5199 u87 87),(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6638,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u62 (R u53 Z2761 53) 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4393 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1027 53),(R (R Z5525 u93 93) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2207,(R (R Z7026 u64 64) u128 128),Z2207,Z2207⟩,Z3072⟩,⟨⟨Z248,Z4682,Z248,Z248⟩,⟨Z1315,Z5743,Z1315,Z1315⟩,⟨Z2469,(R Z7358 u30 30),Z2469,Z2469⟩,Z3456⟩,⟨⟨(R Z515 u15 15),(R Z4869 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1770,(R Z6222 u111 111),Z1770,Z1770⟩,⟨Z2693,Z7641,Z2693,Z2693⟩,Z3750⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z5247 u87 87) u102 102),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1984,Z6720,Z1984,Z1984⟩,(R u53 Z2822 53),(R (R Z4004 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4420 u93 93) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1107,(R (R Z5558 u93 93) u127 127),Z1107,Z1107⟩,⟨Z2259,(R Z7072 u30 30),Z2259,Z2259⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z330 u87 87),(R Z4761 u78 78),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u27 Z1344 27),(R Z5842 u127 127),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7423,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨(R u68 Z577 68),(R Z4898 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1814,Z6334,Z1814,Z1814⟩,⟨Z2715,(R (R Z7722 u64 64) u128 128),Z2715,Z2715⟩,Z3789⟩,⟨⟨Z859,(R (R Z5297 u87 87) u127 127),Z859,Z859⟩,⟨(R Z2028 u111 111),(R (R Z6778 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z2909 u128 128),(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4533,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1132,(R Z5654 u102 102),Z1132,Z1132⟩,⟨(R u106 Z2280 106),(R (R Z7169 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3341⟩,⟨⟨(R u68 Z371 68),(R (R Z4787 u78 78) u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5970,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2608,(R (R Z7473 u64 64) u128 128),Z2608,Z2608⟩,Z3594⟩,⟨⟨Z654,(R Z5127 u102 102),Z654,Z654⟩,⟨(R u68 Z1851 68),(R Z6454 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3837⟩,⟨⟨Z917,(R (R Z5339 u93 93) u127 127),Z917,Z917⟩,⟨Z2064,(R (R Z6862 u64 64) u128 128),Z2064,Z2064⟩,(R u121 Z2938 121),(R (R Z4198 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4297,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5403,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2182 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u65 Z202 65),(R Z4619 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1231 u87 87),(R (R Z5704 u102 102) u127 127),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2409,(R (R Z7292 u64 64) u128 128),Z2409,Z2409⟩,Z3417⟩,⟨⟨Z440,(R (R Z4842 u78 78) u102 102),Z440,Z440⟩,⟨(R u1 Z1672 1),Z6154,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R (R (R Z7565 u64 64) u111 111) u128 128),Z2668,Z2668⟩,Z3683⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z5204 u87 87),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1937,(R Z6662 u111 111),Z1937,Z1937⟩,(R u117 Z2783 117),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4398 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5529 u93 93) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2224,(R (R Z7036 u64 64) u128 128),Z2224,Z2224⟩,Z3086⟩,⟨⟨Z257,(R Z4705 u127 127),Z257,Z257⟩,⟨Z1320,(R Z5751 u127 127),Z1320,Z1320⟩,⟨(R Z2478 u64 64),(R (R Z7382 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3472⟩,⟨⟨Z546,(R Z4883 u78 78),Z546,Z546⟩,⟨Z1787,Z6270,Z1787,Z1787⟩,⟨Z2699,Z7665,Z2699,Z2699⟩,Z3757⟩,⟨⟨(R u96 Z803 96),(R (R Z5255 u87 87) u102 102),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1998,Z6734,Z1998,Z1998⟩,Z2859,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4488 u102 102),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1115,(R Z5569 u93 93),Z1115,Z1115⟩,⟨(R Z2265 u42 42),(R (R Z7106 u64 64) u128 128),(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R Z4768 u78 78) u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u27 Z1367 27) u31 31),(R Z5851 u127 127),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3550⟩,⟨⟨(R u68 Z586 68),(R Z5066 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1818,Z6354,Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3801⟩,⟨⟨Z885,(R Z5303 u87 87),Z885,Z885⟩,⟨Z2033,Z6787,Z2033,Z2033⟩,(R u57 Z2916 57),(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4541,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1155 u31 31),(R (R Z5662 u102 102) u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2285,Z7189,Z2285,Z2285⟩,Z3355⟩,⟨⟨(R u68 Z378 68),(R Z4793 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5990 u30 30),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2613,(R (R Z7485 u64 64) u128 128),Z2613,Z2613⟩,Z3632⟩,⟨⟨Z661,Z5141,Z661,Z661⟩,⟨(R u68 Z1859 68),Z6478,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3860⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5357 u102 102),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2076,(R (R Z6880 u64 64) u128 128),Z2076,Z2076⟩,(R u62 (R u57 Z2947 57) 62),(R Z4228 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4312 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z5408,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R (R Z6981 u64 64) u128 128),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z212 65),Z4653,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5720,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2455,Z7301,Z2455,Z2455⟩,Z3424⟩,⟨⟨(R Z462 u42 42),(R (R Z4846 u78 78) u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1712,Z6174,Z1712,Z1712⟩,⟨Z2677,Z7586,Z2677,Z2677⟩,Z3692⟩,⟨⟨Z771,(R (R Z5224 u87 87) u93 93),Z771,Z771⟩,⟨Z1946,(R Z6678 u111 111),Z1946,Z1946⟩,(R u53 Z2808 53),(R (R Z3982 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4403 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,(R Z5537 u93 93),Z1076,Z1076⟩,⟨(R (R Z2237 u105 105) u111 111),Z7056,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3093⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4720 u127 127),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1329,(R Z5806 u127 127),Z1329,Z1329⟩,⟨Z2495,(R (R Z7394 u64 64) u128 128),Z2495,Z2495⟩,Z3489⟩,⟨⟨(R u4 Z555 4),(R (R Z4888 u78 78) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1792,Z6298,Z1792,Z1792⟩,⟨Z2704,(R (R Z7672 u64 64) u128 128),Z2704,Z2704⟩,Z3762⟩,⟨⟨(R u1 Z817 1),(R (R Z5267 u87 87) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2007,Z6740,Z2007,Z2007⟩,(R Z2881 u64 64),(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4498 u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1120,(R Z5574 u93 93),Z1120,Z1120⟩,⟨(R u106 Z2269 106),Z7124,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z4775 u78 78) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1431 96),Z5863,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2560,(R Z7448 u30 30),Z2560,Z2560⟩,Z3575⟩,⟨⟨(R u68 Z592 68),(R Z5087 u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1828 4),Z6378,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),(R (R (R Z7762 u30 30) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3823⟩,⟨⟨Z895,(R (R Z5311 u87 87) u127 127),Z895,Z895⟩,⟨Z2042,Z6823,Z2042,Z2042⟩,(R u57 Z2922 57),Z4166⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4550 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1189,(R (R Z5679 u102 102) u127 127),Z1189,Z1189⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R Z7226 u64 64) u128 128),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R Z4798 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z6018 u111 111),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2639,(R (R Z7500 u64 64) u128 128),Z2639,Z2639⟩,Z3641⟩,⟨⟨Z670,Z5174,Z670,Z670⟩,⟨(R u68 Z1864 68),(R Z6494 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2753,Z2753⟩,Z3873⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5362 u102 102) u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z2080 u102 102),(R (R Z6900 u64 64) u128 128),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u62 (R u57 Z2953 57) 62),(R Z4243 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4266 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),Z5384,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2173 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u68 Z174 68),Z4600,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1208 u32 32),(R Z5693 u102 102),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u62 Z2362 62),(R (R Z7247 u64 64) u128 128),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3384⟩,⟨⟨(R u1 Z402 1),(R (R Z4820 u78 78) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 Z1643 96),Z6078,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2660,Z7518,Z2660,Z2660⟩,Z3651⟩,⟨⟨(R u79 Z733 79),(R Z5191 u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R (R (R Z7850 u64 64) u111 111) u128 128),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4378 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z5416 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2196,(R (R Z7015 u64 64) u128 128),Z2196,Z2196⟩,(R u121 Z3039 121)⟩,⟨⟨Z228,(R Z4672 u127 127),Z228,Z228⟩,⟨Z1302,Z5734,Z1302,Z1302⟩,⟨Z2463,Z7348,Z2463,Z2463⟩,Z3441⟩,⟨⟨(R Z487 u78 78),(R Z4855 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u106 Z1752 106),Z6206,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2684,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2684,Z2684⟩,Z3727⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5231 u87 87) u93 93),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1977,(R (R Z6710 u64 64) u128 128),Z1977,Z1977⟩,(R u53 Z2819 53),(R (R Z3995 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4411 u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1101 u30 30),(R Z5554 u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2247,Z7069,Z2247,Z2247⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z306 u15 15),(R (R Z4751 u78 78) u87 87),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1338,(R Z5815 u127 127),Z1338,Z1338⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3531⟩,⟨⟨(R u4 Z564 4),(R Z4894 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1805,Z6322,Z1805,Z1805⟩,⟨Z2710,(R (R Z7687 u64 64) u128 128),Z2710,Z2710⟩,Z3784⟩,⟨⟨(R u65 Z849 65),(R Z5292 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2025 u111 111),Z6768,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z2906 u128 128),(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4520,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R Z5581 u93 93),Z1126,Z1126⟩,⟨Z2274,(R (R Z7157 u64 64) u128 128),Z2274,Z2274⟩,Z3331⟩,⟨⟨(R u68 Z365 68),(R (R Z4781 u78 78) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1438 96),Z5958,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2598,(R (R Z7467 u64 64) u128 128),Z2598,Z2598⟩,Z3589⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z5110 u93 93),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R u4 Z1837 4),Z6430,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3830⟩,⟨⟨Z911,(R Z5335 u93 93),Z911,Z911⟩,⟨Z2055,(R Z6843 u30 30),Z2055,Z2055⟩,(R u121 Z2932 121),(R Z4186 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4290,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),Z5397,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2177 106),Z6940,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z186 1),Z4612,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1224,(R Z5699 u102 102),Z1224,Z1224⟩,⟨(R u109 (R u106 Z2375 106) 109),(R (R Z7286 u64 64) u128 128),(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,Z3390⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6110,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2665,(R (R Z7556 u64 64) u128 128),Z2665,Z2665⟩,Z3677⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z5201 u87 87),(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z1926,(R Z6642 u111 111),Z1926,Z1926⟩,(R u62 (R u53 Z2762 53) 62),Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4394 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1032 53),(R (R Z5526 u93 93) u102 102),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2208,(R (R Z7030 u64 64) u128 128),Z2208,Z2208⟩,(R Z3073 u64 64)⟩,⟨⟨Z249,Z4683,Z249,Z249⟩,⟨Z1316,(R Z5746 u127 127),Z1316,Z1316⟩,⟨Z2472,(R (R Z7359 u30 30) u111 111),Z2472,Z2472⟩,Z3469⟩,⟨⟨(R u79 Z526 79),(R Z4871 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1771,(R (R Z6230 u64 64) u128 128),Z1771,Z1771⟩,⟨Z2694,(R (R Z7642 u64 64) u128 128),Z2694,Z2694⟩,Z3753⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5249 u87 87) u102 102),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1986,Z6731,Z1986,Z1986⟩,(R u117 Z2833 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4470 u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R Z5566 u93 93),Z1110,Z1110⟩,⟨Z2261,Z7076,Z2261,Z2261⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z334,(R Z4764 u78 78),Z334,Z334⟩,⟨(R u27 Z1349 27),Z5843,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7428,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3545⟩,⟨⟨(R u68 Z580 68),(R (R Z4900 u78 78) u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1815,(R Z6338 u111 111),Z1815,Z1815⟩,⟨Z2716,(R (R Z7726 u64 64) u128 128),Z2716,Z2716⟩,Z3795⟩,⟨⟨Z864,(R Z5298 u87 87),Z864,Z864⟩,⟨(R Z2029 u111 111),Z6781,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z2910 u128 128),(R Z4134 u93 93)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4536,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R Z5656 u102 102),Z1135,Z1135⟩,⟨(R u106 Z2281 106),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3351⟩,⟨⟨(R u68 Z372 68),(R Z4788 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5974,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2609,Z7475,Z2609,Z2609⟩,Z3596⟩,⟨⟨Z656,(R Z5131 u102 102),Z656,Z656⟩,⟨(R u68 Z1853 68),Z6466,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3854⟩,⟨⟨(R u27 Z928 27),(R Z5352 u102 102),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z2065,(R (R Z6868 u64 64) u128 128),Z2065,Z2065⟩,(R u121 Z2943 121),(R (R Z4206 u87 87) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4298,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1002 68),Z5404,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 (R Z2183 u105 105) 106),Z6964,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z206 65),(R Z4620 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1235,(R (R Z5706 u102 102) u127 127),Z1235,Z1235⟩,⟨Z2418,Z7295,Z2418,Z2418⟩,Z3418⟩,⟨⟨Z446,(R (R Z4843 u78 78) u102 102),Z446,Z446⟩,⟨(R u65 Z1689 65),(R Z6158 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z7567,Z2671,Z2671⟩,Z3684⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z5205 u87 87),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨Z1939,Z6666,Z1939,Z1939⟩,(R u117 Z2786 117),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4400 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5531 u93 93) u102 102) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2225,Z7038,Z2225,Z2225⟩,Z3087⟩,⟨⟨(R Z275 u78 78),(R Z4706 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1325,Z5797,Z1325,Z1325⟩,⟨(R Z2480 u64 64),(R (R Z7387 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3475⟩,⟨⟨(R u4 Z548 4),(R Z4884 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1788,Z6278,Z1788,Z1788⟩,⟨Z2700,(R (R Z7666 u64 64) u128 128),Z2700,Z2700⟩,Z3758⟩,⟨⟨(R u96 Z804 96),(R (R (R Z5257 u87 87) u102 102) u127 127),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2000,Z6736,Z2000,Z2000⟩,Z2875,(R Z4021 u78 78)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4490 u102 102),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,(R (R Z5571 u93 93) u127 127),Z1116,Z1116⟩,⟨(R Z2266 u42 42),Z7114,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,(R Z5856 u127 127),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7439,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩,⟨⟨(R u68 Z587 68),(R Z5067 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1822 4),Z6358,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),(R (R (R Z7747 u30 30) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3803⟩,⟨⟨Z887,(R Z5304 u87 87),Z887,Z887⟩,⟨Z2036,(R (R Z6792 u64 64) u128 128),Z2036,Z2036⟩,(R u57 Z2917 57),Z4145⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4542,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R Z5673 u102 102),Z1182,Z1182⟩,⟨Z2287,Z7190,Z2287,Z2287⟩,Z3357⟩,⟨⟨(R u68 Z379 68),(R Z4794 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1537 96),Z6002,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2623,(R (R (R Z7487 u64 64) u111 111) u128 128),Z2623,Z2623⟩,Z3633⟩,⟨⟨Z663,Z5158,Z663,Z663⟩,⟨(R u68 Z1860 68),(R Z6482 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3861⟩,⟨⟨(R Z966 u87 87),(R Z5358 u102 102),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2077 u102 102),(R (R (R Z6882 u64 64) u111 111) u128 128),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u57 Z2948 57),(R Z4230 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4373 u93 93) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z5409,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 (R Z2187 u105 105) 106),(R (R Z6991 u64 64) u128 128),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u65 Z213 65),Z4656,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1270 121),Z5722,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2456,(R (R Z7306 u64 64) u128 128),Z2456,Z2456⟩,Z3425⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4848 u78 78) u102 102) u127 127),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1718,Z6182,Z1718,Z1718⟩,⟨Z2678,(R (R Z7587 u64 64) u128 128),Z2678,Z2678⟩,Z3696⟩,⟨⟨Z773,(R (R Z5226 u87 87) u93 93),Z773,Z773⟩,⟨Z1947,Z6682,Z1947,Z1947⟩,(R u53 Z2809 53),(R (R Z3984 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4405 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1077,(R Z5538 u93 93),Z1077,Z1077⟩,⟨(R (R Z2238 u105 105) u111 111),Z7057,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,Z3094⟩,⟨⟨Z281,(R Z4725 u127 127),Z281,Z281⟩,⟨Z1331,Z5808,Z1331,Z1331⟩,⟨Z2498,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2498,Z2498⟩,Z3493⟩,⟨⟨(R u4 Z557 4),(R Z4889 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1797,Z6302,Z1797,Z1797⟩,⟨Z2705,(R (R Z7677 u64 64) u128 128),Z2705,Z2705⟩,Z3763⟩,⟨⟨Z833,(R Z5278 u87 87),Z833,Z833⟩,⟨Z2009,Z6742,Z2009,Z2009⟩,(R Z2883 u64 64),(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4501 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1122,(R (R Z5576 u93 93) u127 127),Z1122,Z1122⟩,⟨(R u106 Z2270 106),(R (R Z7127 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z4777 u78 78) u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1432 96),(R Z5865 u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2576,(R Z7449 u30 30),Z2576,Z2576⟩,Z3582⟩,⟨⟨Z595,(R (R Z5103 u93 93) u102 102),Z595,Z595⟩,⟨(R u4 Z1831 4),Z6382,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R (R (R Z7765 u30 30) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3826⟩,⟨⟨Z897,(R (R Z5328 u93 93) u102 102),Z897,Z897⟩,⟨Z2044,Z6825,Z2044,Z2044⟩,(R u57 Z2926 57),Z4170⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4552 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1192,(R Z5687 u102 102),Z1192,Z1192⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z7227,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,Z3375⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4814 u78 78) u93 93) u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6022,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2645,Z7501,Z2645,Z2645⟩,Z3642⟩,⟨⟨(R Z676 u30 30),(R Z5177 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1865,(R (R Z6530 u64 64) u128 128),Z1865,Z1865⟩,⟨(R u53 Z2754 53),(R (R Z7842 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3874⟩,⟨⟨Z970,Z5366,Z970,Z970⟩,⟨Z2081,Z6902,Z2081,Z2081⟩,(R u57 Z2955 57),(R (R Z4250 u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4270,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),Z5386,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2174 106),Z6933,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z2981 121)⟩,⟨⟨Z175,Z4604,Z175,Z175⟩,⟨Z1221,(R Z5695 u102 102),Z1221,Z1221⟩,⟨Z2363,(R (R (R Z7256 u30 30) u64 64) u128 128),Z2363,Z2363⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R (R Z4821 u78 78) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1644 96),Z6094,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2661,Z7520,Z2661,Z2661⟩,Z3671⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R (R Z5194 u87 87) u93 93),(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u117 Z1913 117),(R (R Z6626 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R (R Z7851 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4380 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R (R Z5521 u93 93) u102 102),Z1018,Z1018⟩,⟨Z2198,Z7020,Z2198,Z2198⟩,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z237,Z4674,Z237,Z237⟩,⟨(R Z1310 u30 30),Z5735,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2465,(R Z7350 u111 111),Z2465,Z2465⟩,Z3445⟩,⟨⟨Z493,(R Z4856 u78 78),Z493,Z493⟩,⟨(R Z1761 u102 102),Z6210,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2690,(R (R Z7632 u64 64) u128 128),Z2690,Z2690⟩,Z3729⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5232 u87 87) u93 93),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1981,Z6716,Z1981,Z1981⟩,(R u53 Z2820 53),(R (R Z3996 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4412 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R Z5555 u93 93),Z1103,Z1103⟩,⟨Z2248,Z7070,Z2248,Z2248⟩,Z3102⟩,⟨⟨(R u79 Z316 79),(R (R Z4754 u78 78) u93 93),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1339,Z5838,Z1339,Z1339⟩,⟨(R (R Z2505 u111 111) u128 128),Z7412,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3534⟩,⟨⟨(R u4 Z566 4),(R Z4895 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1808,Z6326,Z1808,Z1808⟩,⟨Z2713,(R (R (R Z7696 u30 30) u64 64) u128 128),Z2713,Z2713⟩,Z3786⟩,⟨⟨(R u65 Z851 65),(R Z5293 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2026,(R Z6769 u30 30),Z2026,Z2026⟩,(R Z2907 u128 128),(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4528,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1127,(R (R Z5583 u93 93) u127 127),Z1127,Z1127⟩,⟨Z2275,(R (R Z7162 u64 64) u128 128),Z2275,Z2275⟩,Z3335⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4783 u78 78) u87 87) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1439 96),Z5962,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2602,Z7470,Z2602,Z2602⟩,Z3591⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z5112 u93 93),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u4 Z1838 4),(R (R Z6446 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3833⟩,⟨⟨Z913,(R Z5336 u93 93),Z913,Z913⟩,⟨Z2056,(R Z6844 u30 30),Z2056,Z2056⟩,(R u121 Z2934 121),(R Z4190 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4291,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5399,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2178 106),(R (R Z6945 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z188 1),(R Z4617 u127 127),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u96 Z1226 96),(R (R Z5701 u102 102) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2406,(R (R Z7289 u64 64) u128 128),Z2406,Z2406⟩,Z3412⟩,⟨⟨(R u65 Z427 65),(R (R Z4838 u78 78) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1659,Z6122,Z1659,Z1659⟩,⟨Z2666,(R (R Z7560 u64 64) u128 128),Z2666,Z2666⟩,Z3680⟩,⟨⟨(R u79 Z742 79),(R Z5202 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1929,(R (R Z6650 u64 64) u128 128),Z1929,Z1929⟩,(R u53 Z2763 53),Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4396 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5527 u93 93) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2210,(R (R Z7033 u64 64) u128 128),Z2210,Z2210⟩,(R Z3074 u64 64)⟩,⟨⟨Z250,(R Z4690 u127 127),Z250,Z250⟩,⟨Z1317,Z5747,Z1317,Z1317⟩,⟨(R Z2475 u64 64),(R (R (R Z7361 u30 30) u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3470⟩,⟨⟨(R u79 Z532 79),(R Z4873 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1776,Z6234,Z1776,Z1776⟩,⟨Z2697,(R (R (R Z7651 u30 30) u64 64) u128 128),Z2697,Z2697⟩,Z3754⟩,⟨⟨(R u79 Z793 79),(R (R Z5251 u87 87) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,Z6732,Z1990,Z1990⟩,(R u117 Z2835 117),(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4478 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R Z5567 u93 93),Z1113,Z1113⟩,⟨(R Z2263 u42 42),Z7077,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z335 4),(R Z4765 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u27 Z1363 27) u31 31),(R Z5846 u127 127),(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7429,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3546⟩,⟨⟨(R u68 Z581 68),(R (R Z4902 u78 78) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1816,Z6342,Z1816,Z1816⟩,⟨Z2717,(R (R Z7729 u64 64) u128 128),Z2717,Z2717⟩,Z3797⟩,⟨⟨Z879,(R Z5300 u87 87),Z879,Z879⟩,⟨Z2030,Z6782,Z2030,Z2030⟩,(R Z2911 u128 128),(R Z4136 u93 93)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4538,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1151 u31 31),(R Z5657 u102 102),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u106 Z2282 106),(R (R Z7172 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3352⟩,⟨⟨(R u68 Z373 68),(R Z4790 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5978,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2610,(R (R Z7478 u64 64) u128 128),Z2610,Z2610⟩,Z3613⟩,⟨⟨Z657,(R Z5135 u102 102),Z657,Z657⟩,⟨(R u68 Z1854 68),Z6470,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3858⟩,⟨⟨(R u27 Z935 27),(R Z5354 u102 102),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2066,(R (R Z6873 u64 64) u128 128),Z2066,Z2066⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4218 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4303,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z5405,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R (R Z6970 u64 64) u128 128),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z207 65),Z4650,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5718,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R Z2423 u15 15) u45 45),Z7296,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3420⟩,⟨⟨Z452,(R (R Z4844 u78 78) u102 102),Z452,Z452⟩,⟨(R u65 Z1698 65),(R (R Z6165 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2673,Z7576,Z2673,Z2673⟩,Z3689⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z5207 u87 87) u127 127),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1942,(R (R Z6670 u64 64) u128 128),Z1942,Z1942⟩,Z2806,(R Z3894 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4401 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5533 u93 93),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2235,Z7042,Z2235,Z2235⟩,Z3088⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R Z4708 u127 127),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨Z1326,Z5798,Z1326,Z1326⟩,⟨Z2491,(R Z7389 u111 111),Z2491,Z2491⟩,Z3481⟩,⟨⟨(R u4 Z551 4),(R Z4885 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1789,(R (R Z6290 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2701,Z7669,Z2701,Z2701⟩,Z3759⟩,⟨⟨Z811,(R Z5261 u87 87),Z811,Z811⟩,⟨Z2001,Z6737,Z2001,Z2001⟩,Z2878,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4493 u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1118,(R Z5572 u93 93),Z1118,Z1118⟩,⟨Z2267,(R (R Z7117 u64 64) u128 128),Z2267,Z2267⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4772 u78 78) u87 87) u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 Z1398 27),(R Z5859 u127 127),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7440,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3570⟩,⟨⟨(R u68 Z589 68),(R Z5070 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1825 4),(R Z6362 u30 30),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R (R (R Z7753 u30 30) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩,⟨⟨Z888,(R (R Z5306 u87 87) u127 127),Z888,Z888⟩,⟨Z2038,Z6806,Z2038,Z2038⟩,(R u57 Z2918 57),Z4161⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4543,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1185,(R Z5675 u102 102),Z1185,Z1185⟩,⟨Z2293,Z7191,Z2293,Z2293⟩,Z3359⟩,⟨⟨Z384,(R Z4795 u78 78),Z384,Z384⟩,⟨(R (R (R Z1551 u78 78) u93 93) u126 126),Z6006,(R (R (R Z1551 u78 78) u93 93) u126 126),(R (R (R Z1551 u78 78) u93 93) u126 126)⟩,⟨Z2634,(R (R Z7488 u64 64) u128 128),Z2634,Z2634⟩,Z3635⟩,⟨⟨Z665,Z5162,Z665,Z665⟩,⟨(R u68 Z1862 68),(R (R Z6489 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2751 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3866⟩,⟨⟨(R Z967 u91 91),(R Z5359 u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2078 u102 102),(R (R Z6883 u64 64) u128 128),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u57 Z2950 57),(R Z4233 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4374 u93 93) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),(R Z5411 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2189,(R (R (R Z7000 u30 30) u64 64) u128 128),Z2189,Z2189⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u65 Z214 65),Z4658,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),(R Z5724 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2458,(R Z7317 u111 111),Z2458,Z2458⟩,Z3427⟩,⟨⟨(R Z466 u42 42),(R Z4850 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1734 u42 42),Z6186,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,(R (R (R Z7596 u30 30) u64 64) u128 128),Z2679,Z2679⟩,Z3719⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5228 u87 87) u93 93),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1948,(R (R Z6686 u64 64) u128 128),Z1948,Z1948⟩,(R u53 Z2810 53),(R Z3988 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4406 u93 93),Z88,Z88⟩,⟨Z1079,(R Z5539 u93 93),Z1079,Z1079⟩,⟨(R Z2239 u105 105),(R Z7058 u30 30),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3098⟩,⟨⟨(R Z302 u15 15),(R Z4726 u127 127),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1335,(R Z5810 u127 127),Z1335,Z1335⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z7397 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3495⟩,⟨⟨(R u4 Z560 4),(R Z4890 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1799,Z6306,Z1799,Z1799⟩,⟨Z2706,(R (R Z7681 u64 64) u128 128),Z2706,Z2706⟩,Z3775⟩,⟨⟨(R u65 Z840 65),(R Z5281 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2010,(R (R Z6747 u64 64) u128 128),Z2010,Z2010⟩,Z2891,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4502 u102 102),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1123,(R Z5577 u93 93),Z1123,Z1123⟩,⟨(R u106 Z2271 106),(R Z7133 u30 30),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R Z3237 u31 31) u61 61)⟩,⟨⟨(R u4 Z352 4),(R (R Z4778 u78 78) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1433 96),(R Z5867 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2581,(R (R (R Z7452 u30 30) u64 64) u128 128),Z2581,Z2581⟩,Z3583⟩,⟨⟨Z599,(R Z5106 u93 93),Z599,Z599⟩,⟨(R u4 Z1833 4),(R (R Z6398 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R (R (R (R Z7767 u30 30) u64 64) u111 111) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3827⟩,⟨⟨Z899,(R Z5329 u93 93),Z899,Z899⟩,⟨Z2046,(R (R Z6828 u64 64) u128 128),Z2046,Z2046⟩,(R u57 Z2927 57),Z4173⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4594,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,(R Z5689 u102 102),Z1195,Z1195⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R Z7237 u64 64) u128 128),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3376⟩,⟨⟨(R u1 Z396 1),(R (R Z4815 u78 78) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z6026 u64 64) u128 128),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2646,Z7508,Z2646,Z2646⟩,Z3644⟩,⟨⟨(R Z677 u30 30),Z5179,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1871,(R Z6538 u30 30),Z1871,Z1871⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z7845 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3875⟩,⟨⟨(R u4 Z973 4),Z5370,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2082 u102 102),Z6904,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2974 121),(R (R Z4252 u87 87) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4285,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),Z5387,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2175 106),Z6934,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u1 Z176 1),Z4606,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1222 96),(R (R Z5697 u102 102) u127 127),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u62 Z2364 62),(R (R Z7271 u64 64) u128 128),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R (R Z4822 u78 78) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1646 96),(R (R Z6098 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2662,(R (R (R Z7530 u30 30) u64 64) u128 128),Z2662,Z2662⟩,Z3672⟩,⟨⟨(R u79 Z736 79),(R (R Z5196 u87 87) u102 102),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6634,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2760 53),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4388 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5523 u93 93) u102 102),Z1023,Z1023⟩,⟨Z2202,(R (R Z7021 u64 64) u128 128),Z2202,Z2202⟩,Z3052⟩,⟨⟨Z243,Z4678,Z243,Z243⟩,⟨(R Z1313 u30 30),(R Z5737 u127 127),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2467,(R Z7357 u30 30),Z2467,Z2467⟩,Z3446⟩,⟨⟨(R u27 Z503 27),(R (R Z4858 u78 78) u127 127),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1765,Z6214,Z1765,Z1765⟩,⟨Z2692,Z7639,Z2692,Z2692⟩,Z3732⟩,⟨⟨(R Z784 u32 32),(R (R (R Z5234 u87 87) u93 93) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1982,Z6719,Z1982,Z1982⟩,(R u53 Z2821 53),(R (R Z4001 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4418 u93 93) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R Z5556 u93 93),Z1105,Z1105⟩,⟨Z2249,Z7071,Z2249,Z2249⟩,(R Z3103 u128 128)⟩,⟨⟨(R u79 Z322 79),(R (R Z4756 u78 78) u102 102),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1340,Z5839,Z1340,Z1340⟩,⟨(R Z2506 u128 128),(R (R Z7422 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3538⟩,⟨⟨(R u68 Z574 68),(R (R Z4897 u78 78) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1813,Z6330,Z1813,Z1813⟩,⟨Z2714,Z7714,Z2714,Z2714⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R Z5294 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2027 u111 111),Z6773,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z2908,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4530,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,(R (R Z5585 u93 93) u127 127),Z1128,Z1128⟩,⟨(R u106 Z2279 106),(R (R Z7166 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3337⟩,⟨⟨(R u68 Z367 68),(R (R Z4785 u78 78) u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1444 u91 91),Z5966,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2607,Z7472,Z2607,Z2607⟩,Z3593⟩,⟨⟨Z653,(R (R Z5114 u93 93) u127 127),Z653,Z653⟩,⟨(R u68 Z1848 68),Z6450,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),(R (R Z7814 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3835⟩,⟨⟨Z914,(R Z5337 u93 93),Z914,Z914⟩,⟨Z2062,(R (R (R Z6847 u30 30) u64 64) u128 128),Z2062,Z2062⟩,(R u121 Z2936 121),(R (R Z4197 u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4294,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R Z5402 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2180 106),Z6946,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z193 1),(R Z4618 u127 127),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 Z1228 96),(R Z5702 u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2407,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2407,Z2407⟩,Z3413⟩,⟨⟨(R Z436 u105 105),(R (R Z4840 u78 78) u102 102),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u1 Z1663 1),(R Z6130 u30 30),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R (R Z7563 u64 64) u128 128),Z2667,Z2667⟩,Z3682⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z5203 u87 87),(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z1935,Z6654,Z1935,Z1935⟩,(R u117 Z2780 117),Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4397 u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5528 u93 93) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2223,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2223,Z2223⟩,(R Z3075 u64 64)⟩,⟨⟨Z251,(R Z4692 u127 127),Z251,Z251⟩,⟨Z1319,(R Z5749 u127 127),Z1319,Z1319⟩,⟨(R Z2477 u64 64),(R (R Z7376 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3471⟩,⟨⟨(R Z543 u91 91),(R (R Z4875 u78 78) u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1782,(R Z6254 u30 30),Z1782,Z1782⟩,⟨Z2698,Z7660,Z2698,Z2698⟩,Z3756⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5253 u87 87) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1995,Z6733,Z1995,Z1995⟩,(R u117 Z2844 117),(R Z4015 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4486 u102 102),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1114,(R Z5568 u93 93),Z1114,Z1114⟩,⟨(R Z2264 u42 42),(R (R Z7081 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z339 4),(R (R Z4767 u78 78) u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R u27 Z1364 27) u31 31),(R Z5849 u127 127),(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7430,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3548⟩,⟨⟨(R u68 Z583 68),(R (R Z5059 u87 87) u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1817,(R (R Z6346 u64 64) u128 128),Z1817,Z1817⟩,⟨Z2718,(R (R (R Z7731 u64 64) u111 111) u128 128),Z2718,Z2718⟩,Z3799⟩,⟨⟨Z882,(R (R Z5302 u87 87) u127 127),Z882,Z882⟩,⟨Z2032,(R Z6783 u30 30),Z2032,Z2032⟩,(R u57 Z2914 57),(R Z4141 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4540,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1153 u31 31),(R Z5660 u102 102),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u106 Z2284 106),(R (R Z7187 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3353⟩,⟨⟨(R u68 Z377 68),(R Z4792 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5986,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2611,(R (R Z7482 u64 64) u128 128),Z2611,Z2611⟩,Z3620⟩,⟨⟨Z659,(R (R Z5137 u102 102) u127 127),Z659,Z659⟩,⟨(R u68 Z1857 68),Z6474,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R (R Z7829 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3859⟩,⟨⟨Z947,(R Z5356 u102 102),Z947,Z947⟩,⟨Z2073,(R (R Z6877 u64 64) u128 128),Z2073,Z2073⟩,Z2946,(R Z4226 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4310 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R Z5407 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 (R Z2185 u105 105) 106),Z6976,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u65 Z208 65),Z4652,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),Z5719,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,(R Z7297 u30 30),Z2454,Z2454⟩,Z3422⟩,⟨⟨Z461,(R (R Z4845 u78 78) u102 102),Z461,Z461⟩,⟨(R Z1706 u105 105),(R (R Z6166 u64 64) u128 128),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2675,(R (R Z7577 u64 64) u128 128),Z2675,Z2675⟩,Z3691⟩,⟨⟨Z758,(R (R (R Z5223 u87 87) u93 93) u102 102),Z758,Z758⟩,⟨Z1945,Z6674,Z1945,Z1945⟩,(R u53 Z2807 53),Z3963⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4402 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5535 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R (R Z2236 u105 105) u111 111),(R (R Z7052 u64 64) u128 128),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,Z3092⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4718 u127 127),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1328,Z5802,Z1328,Z1328⟩,⟨Z2493,(R (R Z7391 u64 64) u128 128),Z2493,Z2493⟩,Z3488⟩,⟨⟨(R u4 Z554 4),(R Z4886 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1790,Z6294,Z1790,Z1790⟩,⟨Z2703,Z7671,Z2703,Z2703⟩,Z3761⟩,⟨⟨(R u1 Z814 1),(R Z5265 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2004,(R Z6738 u30 30),Z2004,Z2004⟩,(R Z2880 u64 64),(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4494 u102 102),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1119,(R Z5573 u93 93),Z1119,Z1119⟩,⟨(R Z2268 u42 42),Z7123,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z4773 u78 78) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1420 u32 32),(R Z5861 u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7443 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3574⟩,⟨⟨(R u68 Z590 68),(R (R Z5072 u87 87) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1827 4),Z6370,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),(R (R (R Z7758 u30 30) u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3808⟩,⟨⟨Z892,(R (R Z5309 u87 87) u127 127),Z892,Z892⟩,⟨Z2040,(R (R Z6817 u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z2920 57),Z4165⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4544,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1186,(R Z5677 u102 102),Z1186,Z1186⟩,⟨(R u109 Z2330 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R Z4796 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z6014,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2635,Z7494,Z2635,Z2635⟩,Z3637⟩,⟨⟨Z667,(R Z5164 u127 127),Z667,Z667⟩,⟨(R u68 Z1863 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7839 u64 64) u128 128),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3868⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5360 u102 102),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2079 u102 102),Z6890,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u62 (R u57 Z2951 57) 62),(R Z4238 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4375 u93 93) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),Z5412,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2191,Z7009,Z2191,Z2191⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z218 65),Z4663,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1282 u91 91) u93 93),Z5732,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2459,(R Z7340 u111 111),Z2459,Z2459⟩,Z3428⟩,⟨⟨(R u106 Z476 106),(R Z4852 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1736 u42 42),Z6190,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2680,(R (R Z7622 u64 64) u128 128),Z2680,Z2680⟩,Z3725⟩,⟨⟨(R Z780 u15 15),(R (R Z5229 u87 87) u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1949,(R Z6702 u111 111),Z1949,Z1949⟩,(R u53 Z2817 53),(R (R Z3993 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4408 u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,(R (R Z5541 u93 93) u127 127),Z1088,Z1088⟩,⟨(R (R Z2241 u105 105) u111 111),Z7062,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z303 u15 15),(R Z4727 u127 127),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1336,Z5811,Z1336,Z1336⟩,⟨(R Z2502 u111 111),Z7399,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3496⟩,⟨⟨(R u4 Z561 4),(R Z4891 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1802,(R Z6310 u30 30),Z1802,Z1802⟩,⟨Z2707,(R (R Z7684 u64 64) u128 128),Z2707,Z2707⟩,Z3778⟩,⟨⟨(R u65 Z843 65),(R Z5282 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2013,(R (R Z6763 u64 64) u128 128),Z2013,Z2013⟩,Z2897,(R Z4036 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4510 u102 102) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1124,(R Z5578 u93 93),Z1124,Z1124⟩,⟨(R u106 Z2272 106),(R (R (R Z7136 u30 30) u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3317⟩,⟨⟨(R u4 Z353 4),(R (R Z4779 u78 78) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1435,(R Z5870 u127 127),Z1435,Z1435⟩,⟨Z2582,Z7461,Z2582,Z2582⟩,Z3585⟩,⟨⟨(R Z620 u15 15),(R Z5108 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u4 Z1834 4),(R Z6410 u30 30),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3828⟩,⟨⟨Z903,(R Z5331 u93 93),Z903,Z903⟩,⟨Z2052,Z6835,Z2052,Z2052⟩,(R (R u57 Z2929 57) u61 61),Z4174⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4596,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),(R Z5690 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z7242,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,Z3380⟩,⟨⟨(R u1 Z398 1),(R (R Z4817 u78 78) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6042,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2649,Z7510,Z2649,Z2649⟩,Z3645⟩,⟨⟨(R Z678 u30 30),(R Z5182 u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u53 Z1874 53),(R Z6546 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3876⟩,⟨⟨(R u4 Z976 4),(R Z5372 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2097 57),Z6910,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 (R u106 Z2975 106) 121),(R Z4258 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24878 ok24878)
