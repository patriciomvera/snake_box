import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s13755 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6936804512115580141582) (lf 155653) (lf 155653)) (lf 3959873587) (lf 66528037642343) (lf 1144046255204073479)) (node (node (lf 783705509597364358) (lf 122055857782806) (lf 783705509597364358) (lf 783705509597364358)) (lf 12819308721) (lf 974899) (lf 837765196256067630)) (node (node (lf 2214813717) (lf 104465953177656) (lf 2214813717) (lf 2214813717)) (lf 1062970472097415308) (lf 3424567) (lf 8486466146488078221370)) (node (lf 56628540203047) (lf 14899970202) (lf 117656670355500) (lf 6789068428839538032652))) (node (node (node (lf 303109) (lf 6936669407425293664276) (lf 303109) (lf 303109)) (lf 66524279136281) (lf 811051) (lf 117653515976748)) (node (node (lf 11879456909) (lf 6789140497428692369440) (lf 11879456909) (lf 11879456909)) (lf 13289160899) (lf 1693419988264484920) (lf 8321941556)) (node (node (lf 4093812749) (lf 114361960628286) (lf 4093812749) (lf 4093812749)) (lf 62128917192777) (lf 3408215) (lf 8265105227498765598796)) (node (lf 12416524455) (lf 15101321431) (lf 8925921332) (lf 87970325725196))) (node (node (node (lf 1187975) (lf 8191210134026410508308) (lf 1187975) (lf 1187975)) (lf 103366643761306) (lf 16175177933) (lf 117655797940268)) (node (node (lf 3691192343) (lf 120957017227296) (lf 3691192343) (lf 3691192343)) (lf 7047028807) (lf 17114710206) (lf 139646433460276)) (node (node (lf 6375612431) (lf 122059750096976) (lf 6375612431) (lf 6375612431)) (lf 14832672917) (lf 3375473) (lf 1008923972597448790)) (node (lf 90671650296583557193433100) (lf 12986944728738600517712) (lf 123154228576310) (lf 8117423153333391573004))) (node (node (node (lf 9597722763) (lf 6936714444521079078934) (lf 9597722763) (lf 9597722763)) (lf 69823216705591) (lf 17114718383) (lf 1144046255204073516)) (node (node (lf 10268893333) (lf 8560081975002093977638) (lf 10268893333) (lf 10268893333)) (lf 44535388872717) (lf 3326231) (lf 123153624596534)) (node (lf 10551960982613441822734) (lf 122060287959190) (lf 3473789) (lf 1144037459111149664)) (node (lf 131403519221903) (lf 843875) (lf 112159112527948) (lf 5903633721598635327502)))) (node (node (node (node (lf 1204357) (lf 8117423154432903200782) (lf 1204357) (lf 1204357)) (lf 11363464596172608782372) (lf 66527500738633) (lf 95661135872044)) (node (node (lf 5435957263) (lf 87971265249306) (lf 5435957263) (lf 5435957263)) (lf 12685090977) (lf 8523817079) (lf 918829989817319470)) (node (node (lf 1812111373) (lf 8191210156016643063868) (lf 1812111373) (lf 1812111373)) (lf 14966988943) (lf 3506491) (lf 8855446063959214129210)) (node (lf 1035923583082487942) (lf 68725987057741) (lf 126452763508780) (lf 81373255860236))) (node (node (node (lf 1351813) (lf 6936696429023057936404) (lf 1351813) (lf 1351813)) (lf 34638710399003) (lf 1941675) (lf 131948911968300)) (node (node (lf 14027202705) (lf 101165807632416) (lf 14027202705) (lf 14027202705)) (lf 13758931139) (lf 1007675) (lf 102262903357492)) (node (node (lf 10478164998020239933460) (lf 127556100358206) (lf 10478164998020239933460) (lf 10478164998020239933460)) (lf 16174948497) (lf 3277145) (lf 963882478765523020)) (node (lf 15637815465) (lf 17114587351) (lf 123154228576308) (lf 8117306059743079727116))) (node (node (node (lf 1187973) (lf 118757188632596) (lf 1187973) (lf 1187973)) (lf 4094124085) (lf 7584210991) (lf 1080987063388209196)) (node (node (lf 963853893275631750) (lf 6789194542823244169252) (lf 963853893275631750) (lf 963853893275631750)) (lf 7047159881) (lf 3416479) (lf 963882476215304246)) (node (node (lf 6375563287) (lf 122060555403356) (lf 6375563287) (lf 6375563287)) (lf 1761367) (lf 3539315) (lf 117656066654294)) (node (lf 90673421238059478307602444) (lf 123710025212065) (lf 131950321729590) (lf 107761535320076))) (node (node (node (lf 11476787339) (lf 6936804516513626652694) (lf 11476787339) (lf 11476787339)) (lf 4228309039) (lf 13577312605488510992464) (lf 1144009971319865390)) (node (node (lf 10805780629) (lf 101166210285606) (lf 10805780629) (lf 10805780629)) (lf 100344827939107644646129676) (lf 3359007) (lf 8053882934)) (node (lf 6509830169) (lf 53332287348809) (lf 3383707) (lf 9372026979807314968678)) (node (lf 1450033) (lf 13134568224772871192612) (lf 123153356161031) (lf 8191029986742780477454)))) (node (node (node (node (lf 1204363) (lf 118756785979406) (lf 1204363) (lf 1204363)) (lf 34638307581975) (lf 128108541313192) (lf 117653515960364)) (node (node (lf 3288604689) (lf 103364428267546) (lf 3288604689) (lf 3288604689)) (lf 104466222612640) (lf 8523800679) (lf 1008901982096457774)) (node (node (lf 6241345549) (lf 108864268189756) (lf 6241345549) (lf 6241345549)) (lf 122059750949006) (lf 3342661) (lf 8855473085556978401338)) (node (lf 3288670245) (lf 1843421) (lf 139646903238700) (lf 82472767504396))) (node (node (node (lf 319495) (lf 6789140490831622602772) (lf 319495) (lf 319495)) (lf 94905178115550791936065562) (lf 7584194661) (lf 1008908577555300396)) (node (node (lf 10403094675) (lf 104464342564896) (lf 10403094675) (lf 10403094675)) (lf 12027736542807803314182) (lf 14020088513050138345532) (lf 117656066375732)) (node (node (lf 2214813719) (lf 120959433146436) (lf 2214813719) (lf 2214813719)) (lf 132506252353681) (lf 3490145) (lf 1008918475039309900)) (node (lf 3959808043) (lf 53332690051161) (lf 131950321729588) (lf 96766418878476))) (node (node (node (lf 1253521) (lf 5903651740395191353366) (lf 1253521) (lf 1253521)) (lf 8389107771) (lf 16175194343) (lf 131948912345132)) (node (node (lf 1677910037) (lf 8560118002699601379364) (lf 1677910037) (lf 1677910037)) (lf 15638012103) (lf 3227913) (lf 1144026463994478646)) (node (lf 4228046863) (lf 52232641372183) (lf 3449251) (lf 1144037459110953056)) (node (lf 26941189316623) (lf 123709890961617) (lf 139646903238710) (lf 120955675049996))) (node (node (node (lf 42334217707533) (lf 103364159832086) (lf 42334217707533) (lf 42334217707533)) (lf 12819325103) (lf 132507057856721) (lf 95664222945326)) (node (node (lf 14563942553) (lf 6936804530807277813808) (lf 14563942553) (lf 14563942553)) (lf 114912724033677) (lf 3375405) (lf 131949449314358)) (node (lf 11476983971) (lf 12691900407449987498008) (lf 3506559) (lf 139646433460344)) (node (lf 11216124826914660876304) (lf 108203214782563297027211302) (lf 8926462052) (lf 84671925010446)))) (node (node (node (node (lf 7158066364012550996100) (lf 5903633724897170210836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1515577) (lf 892971) (lf 8321925164)) (node (node (lf 10805715087) (lf 118757591285786) (lf 10805715087) (lf 10805715087)) (lf 1597507) (lf 7986798647) (lf 1080959576402952238)) (node (node (lf 6241394709) (lf 118759872987196) (lf 6241394709) (lf 6241394709)) (lf 1712209) (lf 3342663) (lf 1080966173204283450)) (node (lf 7046832169) (lf 69825498701911) (lf 1008901982968873006) (lf 6051252709085342334988))) (node (node (node (lf 1368199) (lf 101165002326036) (lf 1368199) (lf 1368199)) (lf 105015911211163) (lf 7315693613) (lf 963882476215304236)) (node (node (lf 10182836929063844724740) (lf 108862389141536) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 8486466154191170060422) (lf 14093884496544902398014) (lf 123153624596532)) (node (node (lf 2214780943) (lf 120959567364166) (lf 2214780943) (lf 2214780943)) (lf 14832836757) (lf 3457381) (lf 9372026965513663807564)) (node (lf 33538393350181) (lf 53332555800657) (lf 139646903238708) (lf 8117414146134136815628))) (node (node (node (lf 1646745) (lf 8117288050842128351254) (lf 1646745) (lf 1646745)) (lf 8389107757) (lf 17114718439) (lf 1080990361923141676)) (node (node (lf 3825410069) (lf 114360215797796) (lf 3825410069) (lf 3825410069)) (lf 15638143177) (lf 3162383) (lf 117655797940278)) (node (lf 10551816850932691550222) (lf 119311441649815) (lf 3375485) (lf 1080987064193646688)) (node (lf 97318524510375) (lf 1013431976714764448) (lf 1008918475643289676) (lf 7010429358823966933006))) (node (node (node (lf 112159649513604) (lf 108861718052886) (lf 112159649513604) (lf 112159649513604)) (lf 139650796044462) (lf 1085498367919390896) (lf 7896044228741662457902)) (node (node (lf 483355) (lf 114361021104176) (lf 483355) (lf 483355)) (lf 130306960629901) (lf 3244337) (lf 139646433460278)) (node (lf 92370051022980) (lf 15101272217) (lf 8925904940) (lf 7010402336126691033100)) (node (lf 1080961229026295952) (lf 130857454854310) (lf 139647037456484) (lf 87970459942926))))) (node (node (node (node (node (lf 548869) (lf 101164599672846) (lf 548869) (lf 548869)) (lf 33538930286613) (lf 66527500755017) (lf 8926494840)) (node (node (lf 1140973581) (lf 127553416003606) (lf 1140973581) (lf 1140973581)) (lf 12819308705) (lf 811059) (lf 837765196524503086)) (node (node (lf 2214813709) (lf 120958627840056) (lf 2214813709) (lf 2214813709)) (lf 14966988999) (lf 3359035) (lf 8855401027962940342330)) (node (lf 127005338427555) (lf 1802394) (lf 117653515894791) (lf 6936642381429482881036))) (node (node (node (lf 565253) (lf 8117261028144852451348) (lf 565253) (lf 565253)) (lf 66524279119913) (lf 614443) (lf 123151745204268)) (node (node (lf 14026940557) (lf 91270202834976) (lf 14026940557) (lf 14026940557)) (lf 1613893) (lf 1693419988264353848) (lf 139646432886836)) (node (node (lf 6241296397) (lf 118760007204926) (lf 6241296397) (lf 6241296397)) (lf 12396644407632368042000) (lf 3424599) (lf 8486466156383682871372)) (node (lf 15637749927) (lf 1843423) (lf 102263507337268) (lf 6789140486433576091660))) (node (node (node (lf 1253511) (lf 104463537258516) (lf 1253511) (lf 1253511)) (lf 104466155389082) (lf 16108069068) (lf 117656066375724)) (node (node (lf 5838921751) (lf 122056528871456) (lf 5838921751) (lf 5838921751)) (lf 5436416069) (lf 17114579134) (lf 102261292744758)) (node (node (lf 6375858209) (lf 120960775323736) (lf 6375858209) (lf 6375858209)) (lf 1810581) (lf 3457393) (lf 1080981566367072342)) (node (lf 90673421238059478307651620) (lf 12986944728738600517664) (lf 8926298166) (lf 8191210129628363997196))) (node (node (node (lf 10403029131) (lf 91269531746326) (lf 10403029131) (lf 10403029131)) (lf 4228341807) (lf 1958063) (lf 139646433460268)) (node (node (lf 10805780631) (lf 96768163708966) (lf 10805780631) (lf 10805780631)) (lf 51132727140365) (lf 3391773) (lf 1144037459110920246)) (node (lf 1318945) (lf 118761685827734) (lf 3506557) (lf 139646433460324)) (node (lf 8781505959783715651750) (lf 57731139018789) (lf 1144026464464650316) (lf 7010438366023221690382)))) (node (node (node (node (lf 1335429) (lf 104463134605326) (lf 1335429) (lf 1335429)) (lf 34638441930791) (lf 66527500738601) (lf 95664222879788)) (node (node (lf 2214731789) (lf 96767358402586) (lf 2214731789) (lf 2214731789)) (lf 12685025441) (lf 8121147495) (lf 9371864819434403758126)) (node (node (lf 4093861909) (lf 104466221613116) (lf 4093861909) (lf 4093861909)) (lf 14966907023) (lf 3522875) (lf 1008908579166224442)) (node (lf 3288670247) (lf 6510321741) (lf 131950321729580) (lf 5903633720499123699724))) (node (node (node (lf 1613957) (lf 7010483405318030360596) (lf 1613957) (lf 1613957)) (lf 94905178124558541550665770) (lf 1958059) (lf 8053506092)) (node (node (lf 1543675923) (lf 8117414157129253093408) (lf 1543675923) (lf 1543675923)) (lf 918844288368394372) (lf 1711436586065690716) (lf 1144016568389681204)) (node (node (lf 10478164998020239933452) (lf 108864805060676) (lf 10478164998020239933452) (lf 10478164998020239933452)) (lf 132506252353741) (lf 3318163) (lf 9371909871923351961676)) (node (lf 15637881001) (lf 2089183) (lf 8926298164) (lf 8191093036038052151308))) (node (node (node (lf 1253509) (lf 120956211920916) (lf 1253509) (lf 1253509)) (lf 68723570860085) (lf 8523735143) (lf 123153356161068)) (node (node (lf 117657945956486) (lf 8560081973902582349860) (lf 117657945956486) (lf 117657945956486)) (lf 13490512069) (lf 3514795) (lf 112156897542198)) (node (node (lf 4228079631) (lf 127558113624156) (lf 4228079631) (lf 4228079631)) (lf 52232775721031) (lf 3252619) (lf 1144031961552978006)) (node (lf 1433647) (lf 123710025179345) (lf 131948911968263) (lf 108861046964236))) (node (node (node (lf 11476885643) (lf 101165136543766) (lf 11476885643) (lf 11476885643)) (lf 69823216672815) (lf 13577312605488510992432) (lf 837765192095285294)) (node (node (lf 12416393365) (lf 103365233573926) (lf 12416393365) (lf 12416393365)) (lf 100344827939109294114897932) (lf 3408159) (lf 8322318390)) (node (lf 6509830161) (lf 66526963769431) (lf 3408255) (lf 131949717815408)) (node (lf 62125695688749) (lf 1892455) (lf 123153624596485) (lf 82472901722126)))) (node (node (node (node (lf 1597579) (lf 120955809267726) (lf 1597579) (lf 1597579)) (lf 93696104730989123407855654) (lf 1080992019110232232) (lf 123151745187884)) (node (node (lf 5436088337) (lf 104463939911706) (lf 5436088337) (lf 5436088337)) (lf 104466222547104) (lf 8523800663) (lf 1008901982364893230)) (node (node (lf 6241624091) (lf 8117504244514963456060) (lf 6241624091) (lf 6241624091)) (lf 130855843971214) (lf 3162439) (lf 1035930176930496570)) (node (lf 3825541157) (lf 15101305037) (lf 95666437521454) (lf 6789095450437302304780))) (node (node (node (lf 581639) (lf 90169885884436) (lf 581639) (lf 581639)) (lf 94905178124557991190806554) (lf 8389533805) (lf 1035930175722176556)) (node (node (lf 10403111059) (lf 7674728328156437577760) (lf 10403111059) (lf 10403111059)) (lf 98531217821732469624815622) (lf 2089087) (lf 123152013983796)) (node (node (lf 2214813711) (lf 122058944790596) (lf 2214813711) (lf 2214813711)) (lf 8855446076609772716176) (lf 3514795) (lf 9371954907919625748556)) (node (lf 12550791339) (lf 53332690018385) (lf 8926462004) (lf 6936804511016068513804))) (node (node (node (lf 1384593) (lf 7010456384819777716246) (lf 1384593) (lf 1384593)) (lf 4094074925) (lf 17114734831) (lf 8053882924)) (node (node (lf 3825410071) (lf 101166076067876) (lf 3825410071) (lf 3825410071)) (lf 14027399365) (lf 3260681) (lf 1008923970718318646)) (node (lf 6375530511) (lf 103367511432038939215151126) (lf 3473785) (lf 8855473106447699329120)) (node (lf 34637904994319) (lf 123709890961569) (lf 1035930175722176517) (lf 122055186694156))) (node (node (node (lf 5167751181) (lf 8117423158830949711894) (lf 5167751181) (lf 5167751181)) (lf 17114325179) (lf 132507057856689) (lf 95665833558062)) (node (node (lf 14564139161) (lf 8560118009296671146032) (lf 14564139161) (lf 14564139161)) (lf 130306960662733) (lf 3457325) (lf 131949717749814)) (node (lf 93469629776035) (lf 12691900403601495359512) (lf 3539327) (lf 13959454800)) (node (lf 16174686383) (lf 131407277777095) (lf 8053882887) (lf 7010483402019495477262)))) (node (node (node (node (lf 1089541) (lf 7010438369321756573716) (lf 1089541) (lf 1089541)) (lf 31339772813353) (lf 909411) (lf 139646432870444)) (node (node (lf 11879456911) (lf 120956614574106) (lf 11879456911) (lf 11879456911)) (lf 4765294659) (lf 7986667575) (lf 1144009971320455214)) (node (node (lf 4093911053) (lf 120958896275516) (lf 4093911053) (lf 4093911053)) (lf 53331750395977) (lf 3457357) (lf 1080966173472718906)) (node (lf 7046897705) (lf 6510338135) (lf 95666437914670) (lf 6936696424625011425292))) (node (node (node (lf 1630343) (lf 8117414150532183326740) (lf 1630343) (lf 1630343)) (lf 104466222637226) (lf 8389501005) (lf 1080976068271767596)) (node (node (lf 10268876947) (lf 7969930276531855818784) (lf 10268876947) (lf 10268876947)) (lf 4899528773) (lf 14093884496544365527102) (lf 131949449314356)) (node (node (lf 4228128791) (lf 122059079008326) (lf 4228128791) (lf 4228128791)) (lf 1777861) (lf 3457383) (lf 1144026463994871884)) (node (lf 26941055082509) (lf 53332555800609) (lf 102263507337270) (lf 8191201122429109239820))) (node (node (node (lf 1646761) (lf 8191075027137100775446) (lf 1646761) (lf 1646761)) (lf 1548474) (lf 1958119) (lf 126452159529004)) (node (node (lf 5972893717) (lf 120957285662756) (lf 5972893717) (lf 5972893717)) (lf 1679437) (lf 3195157) (lf 123152013983798)) (node (lf 10551960982613844508694) (lf 122609976533143) (lf 3391869) (lf 9372026976508780085344)) (node (lf 97318524510351) (lf 1013431976714698912) (lf 112159112331340) (lf 8117234003248553295886))) (node (node (node (lf 112159850864772) (lf 114359276273686) (lf 112159850864772) (lf 112159850864772)) (lf 12819341497) (lf 1085498367650955440) (lf 8264979110216524578862)) (node (node (lf 12550627475) (lf 120958090969136) (lf 12550627475) (lf 12550627475)) (lf 1062970472298815684) (lf 3309873) (lf 7896125300132025040954)) (node (lf 92370051022980) (lf 1008925627905540248) (lf 8925921324) (lf 8117206980551277395980)) (node (lf 3691421747) (lf 130857387475110) (lf 126452763689062) (lf 90169483231246))))) (node (node (node (node (node (lf 548883) (lf 7010609502809062080526) (lf 548883) (lf 548883)) (lf 31339638464533) (lf 66527500754985) (lf 139646903238776)) (node (node (lf 2214731791) (lf 7010483408616565243930) (lf 2214731791) (lf 2214731791)) (lf 12819243169) (lf 679987) (lf 9371783754641110941742)) (node (node (lf 4093911067) (lf 122058139484216) (lf 4093911067) (lf 4093911067)) (lf 14027382927) (lf 3391803) (lf 963872582892437562)) (node (lf 783718705347707014) (lf 1818778) (lf 123154228576300) (lf 7010429357724455305228))) (node (node (node (lf 1155205) (lf 84672327663636) (lf 1155205) (lf 1155205)) (lf 12416516248) (lf 109412288176133264657432618) (lf 6711328812)) (node (node (lf 11879587985) (lf 96767761055776) (lf 11879587985) (lf 11879587985)) (lf 55530505183301) (lf 1024123) (lf 1008908577555300404)) (node (node (lf 6241624085) (lf 120959030493246) (lf 6241624085) (lf 6241624085)) (lf 12396716473473078722576) (lf 3178841) (lf 8855401037858544992332)) (node (lf 11879653541) (lf 17114603743) (lf 112159112134708) (lf 6936714439023520940044))) (node (node (node (lf 1384583) (lf 108861583835156) (lf 1384583) (lf 1384583)) (lf 1548349) (lf 7584211047) (lf 1144031961552699436)) (node (node (lf 84023517546404981246148614) (lf 127554087092256) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 5973286981) (lf 140203706269886) (lf 102262903357494)) (node (node (lf 1812127759) (lf 122060286967896) (lf 1812127759) (lf 1812127759)) (lf 1613973) (lf 3482023) (lf 1080981566635507798)) (node (lf 90673421238059478307651596) (lf 12986944728738600452128) (lf 126452763508790) (lf 104463000387596))) (node (node (node (lf 11476770955) (lf 6936768487716607623190) (lf 11476770955) (lf 11476770955)) (lf 69823216705583) (lf 1974385) (lf 95661135921198)) (node (node (lf 12416393367) (lf 6936804525309719674918) (lf 12416393367) (lf 12416393367)) (lf 51132458639373) (lf 3440925) (lf 126450683117622)) (node (lf 270353) (lf 122060220711062) (lf 3539325) (lf 1080990362460094566)) (node (lf 8781442908838841073806) (lf 13134568226422340206660) (lf 123154228609120) (lf 7305586271203111387150)))) (node (node (node (node (lf 1138823) (lf 107761669537806) (lf 1138823) (lf 1138823)) (lf 34638441930775) (lf 131957033582792) (lf 1144009971319816236)) (node (node (lf 3288473613) (lf 6936804518712649908250) (lf 3288473613) (lf 3288473613)) (lf 12416589985) (lf 8121147479) (lf 8265105211006091182126)) (node (node (lf 6241345557) (lf 107764756545596) (lf 6241345557) (lf 6241345557)) (lf 16040845455) (lf 3350935) (lf 1008908579434659898)) (node (lf 3825541159) (lf 8389402717) (lf 8926461996) (lf 6936651388628737638412))) (node (node (node (lf 122887) (lf 8117288049742616723476) (lf 122887) (lf 122887)) (lf 94905178124558541550665754) (lf 15973843114) (lf 8321941548)) (node (node (lf 1812127763) (lf 103364830920736) (lf 1812127763) (lf 1812127763)) (lf 1630279) (lf 1711436586065690684) (lf 963882476215304244)) (node (node (lf 10478164998019837231116) (lf 114362363281476) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 123709085556881) (lf 3375457) (lf 8855446073854818779212)) (node (lf 3154485291) (lf 17114587351) (lf 6711312391) (lf 90169349013516))) (node (node (node (lf 1384581) (lf 122055723565076) (lf 1384581) (lf 1384581)) (lf 4094124077) (lf 7449927727) (lf 123153624596524)) (node (node (lf 117657878806662) (lf 96768029491236) (lf 117657878806662) (lf 117657878806662)) (lf 14027399367) (lf 3383707) (lf 1080976068271767606)) (node (node (lf 6375563279) (lf 127558247841886) (lf 6375563279) (lf 6375563279)) (lf 52232775720983) (lf 3408249) (lf 1144031961553010774)) (node (lf 34637904994347) (lf 123710025179297) (lf 8926462006) (lf 114358605185036))) (node (node (node (lf 1155085) (lf 7010609507207108591638) (lf 1155085) (lf 1155085)) (lf 8523341879) (lf 13577312605488510795824) (lf 918829986595913774)) (node (node (lf 14563877013) (lf 104464745218086) (lf 14563877013) (lf 14563877013)) (lf 121510062301381) (lf 3490079) (lf 139646433263670)) (node (lf 123156108083344) (lf 12691900407449987498056) (lf 3441023) (lf 1144046255204139120)) (node (lf 91882494582086001678942224) (lf 108203214782563847118798918) (lf 123153624596487) (lf 5903651735997144842254)))) (node (node (node (node (lf 1335443) (lf 122055320911886) (lf 1335443) (lf 1335443)) (lf 93696104730989123407855638) (lf 131957033337000) (lf 6711312428)) (node (node (lf 5436219409) (lf 108861986488346) (lf 5436219409) (lf 5436219409)) (lf 104465954111648) (lf 8523800631) (lf 9371954891426951331886)) (node (node (lf 2214764557) (lf 114361826410556) (lf 2214764557) (lf 2214764557)) (lf 130856783577230) (lf 3211591) (lf 1035930177198932026)) (node (lf 7046766629) (lf 1810637) (lf 95666437537838) (lf 8117261023746805940236))) (node (node (node (lf 1171591) (lf 96766955749396) (lf 1171591) (lf 1171591)) (lf 105016045559963) (lf 7584194605) (lf 102262903357484)) (node (node (lf 1220629) (lf 7969876233336327274528) (lf 1220629) (lf 1220629)) (lf 14430052551) (lf 14093884496544902529118) (lf 1080987063388209204)) (node (node (lf 4228128795) (lf 8117540278809540624454) (lf 4228128795) (lf 4228128795)) (lf 5839151171) (lf 3391845) (lf 1080976068808933452)) (node (lf 12550758563) (lf 53332690018337) (lf 8053489671) (lf 7010591487311040937996))) (node (node (node (lf 1646737) (lf 84672461881366) (lf 1646737) (lf 1646737)) (lf 68723570810925) (lf 1974511) (lf 8322318380)) (node (node (lf 5972893719) (lf 103365099356196) (lf 5972893719) (lf 5972893719)) (lf 15638012101) (lf 3293449) (lf 117654455762998)) (node (lf 6375858199) (lf 103367511432038939215052822) (lf 3187075) (lf 1035951067651424352)) (node (lf 34637770711055) (lf 123709890896033) (lf 1035930175722176519) (lf 127552744914956))) (node (node (node (lf 79174300680324) (lf 8191210135125922136086) (lf 79174300680324) (lf 79174300680324)) (lf 17114325167) (lf 132507057660081) (lf 1144009971319881774)) (node (node (lf 7969822190145161576596) (lf 103365904662576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 121510062301325) (lf 3522861) (lf 1144046255204073526)) (node (lf 1351717) (lf 15101272279) (lf 95666437472263) (lf 5460875833932270125068)) (node (lf 16174686377) (lf 128108608413863) (lf 8926494820) (lf 8117288046444081840142)))) (node (node (node (node (lf 106501) (lf 82473304375316) (lf 106501) (lf 106501)) (lf 66524279136309) (lf 909387) (lf 102258474139692)) (node (node (lf 14026940559) (lf 122056126218266) (lf 14026940559) (lf 14026940559)) (lf 5570601027) (lf 66527500640313) (lf 6711328820)) (node (node (lf 6241394701) (lf 122058407919676) (lf 6241394701) (lf 6241394701)) (lf 62128917192781) (lf 3244369) (lf 9372026955618059157562)) (node (lf 11342766245) (lf 8523620447) (lf 1080959577006932014) (lf 7010483400919983849484))) (node (node (node (lf 598041) (lf 103364025614356) (lf 598041) (lf 598041)) (lf 104466222637210) (lf 8389500973) (lf 1008923970718318636)) (node (node (lf 83572884127876) (lf 114359947362336) (lf 83572884127876) (lf 83572884127876)) (lf 5436416071) (lf 115457101795695841518534718) (lf 131949717749812)) (node (node (lf 6375612439) (lf 118761215164496) (lf 6375612439) (lf 6375612439)) (lf 1777813) (lf 3457387) (lf 8855446079352376918102)) (node (lf 33538393350157) (lf 53332555735073) (lf 112159112134710) (lf 103363488743436))) (node (node (node (lf 7379454317793767374980) (lf 87970996813846) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 1564735) (lf 16040911023) (lf 131949449314348)) (node (node (lf 5972959257) (lf 127554355527716) (lf 5972959257) (lf 5972959257)) (lf 42336231399437) (lf 3162391) (lf 1080987063388209206)) (node (lf 10551960982613844508686) (lf 122060287959238) (lf 3416479) (lf 123153624793184)) (node (lf 97318524477583) (lf 1013430876934635680) (lf 112159112495180) (lf 81373390077966))) (node (node (node (lf 1171471) (lf 118757322850326) (lf 1171471) (lf 1171471)) (lf 12819341489) (lf 1085497268139327664) (lf 837765194913890350)) (node (node (lf 12550627467) (lf 122057602613296) (lf 12550627467) (lf 12550627467)) (lf 1062963875027648652) (lf 3424565) (lf 8486421110491804434490)) (node (lf 11275640964) (lf 14967087259) (lf 102263507337260) (lf 5903624713299868942348)) (node (lf 3959857203) (lf 1908841) (lf 1144046255204073477) (lf 91268994875406))))) (node (node (node (node (node (lf 1138821) (lf 103363622961166) (lf 1138821) (lf 1138821)) (lf 33538661720085) (lf 66528037642341) (lf 139646903238780)) (node (node (lf 3288473615) (lf 8191075029336124031002) (lf 3288473615) (lf 3288473615)) (lf 12685090993) (lf 13651140118577370775602) (lf 8265060175009817395246)) (node (node (lf 6241394715) (lf 127555697705016) (lf 6241394715) (lf 6241394715)) (lf 16040845521) (lf 3473723) (lf 8486511182484352008250)) (node (lf 1035920284480454790) (lf 1810525) (lf 8926298156) (lf 8117234002149041668108))) (node (node (node (lf 1220741) (lf 6789122476433113088020) (lf 1220741) (lf 1220741)) (lf 1531963) (lf 1958125) (lf 126450682740780)) (node (node (lf 14027071633) (lf 6936804522011184791584) (lf 14027071633) (lf 14027071633)) (lf 11953832472922519257092) (lf 1040507) (lf 1080966172666970164)) (node (node (lf 6241624077) (lf 122058542137406) (lf 6241624077) (lf 6241624077)) (lf 16174948557) (lf 3211609) (lf 963882478497087564)) (node (lf 12416589993) (lf 1827031) (lf 117656670355508) (lf 7969732107153134878732))) (node (node (node (lf 1646727) (lf 114359142055956) (lf 1646727) (lf 1646727)) (lf 33539064504365) (lf 8523751535) (lf 123152013983788)) (node (node (lf 83573018345606) (lf 6936723459416915230756) (lf 83573018345606) (lf 83573018345606)) (lf 5973352521) (lf 140203706269886) (lf 1144016568389681206)) (node (node (lf 4228079639) (lf 127557845188696) (lf 4228079639) (lf 4228079639)) (lf 120960776175764) (lf 3424627) (lf 9372026971011221946454)) (node (lf 90673421238057828838834188) (lf 12986944727638820388896) (lf 131948911968261) (lf 7969876222341210996748))) (node (node (node (lf 10403045515) (lf 96767089967126) (lf 10403045515) (lf 10403045515)) (lf 8523341883) (lf 62129454063665) (lf 837765192095268910)) (node (node (lf 14563877015) (lf 8560118003799113007142) (lf 14563877015) (lf 14563877015)) (lf 100344827939109294114947084) (lf 3490077) (lf 131948912345142)) (node (lf 794657) (lf 1777753) (lf 3359103) (lf 1080990362728530022)) (node (lf 8781505959783715651726) (lf 13134568226422340206628) (lf 123153356161029) (lf 8117243010447808053262)))) (node (node (node (node (lf 1204359) (lf 108861181181966) (lf 1204359) (lf 1204359)) (lf 31339772698647) (lf 131957033582760) (lf 102258474123308)) (node (node (lf 5435957261) (lf 101165404979226) (lf 5435957261) (lf 5435957261)) (lf 104466222612656) (lf 8121147447) (lf 8855446057362144362542)) (node (node (lf 4093861901) (lf 8117459208518689669180) (lf 4093861901) (lf 4093861901)) (lf 130856783577286) (lf 3547567) (lf 1035930175722520634)) (node (lf 7046766631) (lf 8389369933) (lf 8926494764) (lf 7010438364923710062604))) (node (node (node (lf 188423) (lf 87970862596116) (lf 188423) (lf 188423)) (lf 94905178124558541550600218) (lf 1941613) (lf 139646432886828)) (node (node (lf 10134659219) (lf 8117423164328507850784) (lf 10134659219) (lf 10134659219)) (lf 12027664485213765386246) (lf 1711436586065559612) (lf 1080976068271767604)) (node (node (lf 10478164998020239884300) (lf 118760409858116) (lf 10478164998020239884300) (lf 10478164998020239884300)) (lf 132506252353737) (lf 3408225) (lf 1008918474770874444)) (node (lf 3959791659) (lf 1843297) (lf 126452763508788) (lf 6936723446222775697420))) (node (node (node (lf 1646725) (lf 127553281785876) (lf 1646725) (lf 1646725)) (lf 68723570860077) (lf 8523735087) (lf 126450683117612)) (node (node (lf 1253401) (lf 6936804524210208047140) (lf 1253401) (lf 1253401)) (lf 14564270279) (lf 3178761) (lf 112158508154934)) (node (lf 6375858203) (lf 48934106488855) (lf 3424633) (lf 123153356193888)) (node (lf 34637904994343) (lf 123710025113761) (lf 8926494774) (lf 118756651761676))) (node (node (node (lf 5167521805) (lf 8117414151631694954518) (lf 5167521805) (lf 5167521805)) (lf 8523341871) (lf 132507191877809) (lf 1008901980485500974)) (node (node (lf 12416458905) (lf 120957419880486) (lf 12416458905) (lf 12416458905)) (lf 130306155323589) (lf 3522847) (lf 1080990361923141686)) (node (lf 11208532131) (lf 12691792317210438467608) (lf 3473791) (lf 1144046255204171888)) (node (lf 11216124826914795094032) (lf 108203214782563847118798886) (lf 1144037459580928096) (lf 7010456380421731205134)))) (node (node (node (node (lf 1597587) (lf 127552879132686) (lf 1597587) (lf 1597587)) (lf 93696104730988573316399126) (lf 909421) (lf 131948911951916)) (node (node (lf 9731956877) (lf 114359544709146) (lf 9731956877) (lf 9731956877)) (lf 103366442483872) (lf 7986798679) (lf 1080959576134516782)) (node (node (lf 4093911061) (lf 8117540273311982485564) (lf 4093911061) (lf 4093911061)) (lf 130856783495310) (lf 3260743) (lf 9371981919621785370682)) (node (lf 3825606697) (lf 1826911) (lf 918829990421299246) (lf 84671790792716))) (node (node (node (lf 1237127) (lf 6936804515414115024916) (lf 1237127) (lf 1237127)) (lf 103916399583387) (lf 8389501029) (lf 1144016568389681196)) (node (node (lf 3556974613) (lf 107762877497376) (lf 3556974613) (lf 3556974613)) (lf 15503909063) (lf 14093884496544902529086) (lf 123153356161076)) (node (node (lf 6375612443) (lf 118760544075846) (lf 6375612443) (lf 6375612443)) (lf 1810649) (lf 3424613) (lf 1080976069077368908)) (node (lf 12550758539) (lf 53332689952801) (lf 8926494772) (lf 101164465455116))) (node (node (node (lf 1384601) (lf 7010483406417541988374) (lf 1384601) (lf 1384601)) (lf 8389107765) (lf 16175194287) (lf 139646433263660)) (node (node (lf 2214797333) (lf 104464611000356) (lf 2214797333) (lf 2214797333)) (lf 14564335817) (lf 3326217) (lf 1080981565829988406)) (node (lf 6375858191) (lf 122610110881943) (lf 3219847) (lf 1080987063925211232)) (node (lf 91277957943850287122169894) (lf 123709622460577) (lf 102263507877946) (lf 5903624714399380570126))) (node (node (node (lf 918813498284261508) (lf 104463671476246) (lf 918813498284261508) (lf 918813498284261508)) (lf 140200551866543) (lf 1085498367919587504) (lf 7527109347266800336942)) (node (node (lf 1269787) (lf 104465416306736) (lf 1269787) (lf 1269787)) (lf 130305886822541) (lf 3457327) (lf 8322482230)) (node (lf 55528894341157) (lf 15101272265) (lf 95666437472300) (lf 5903597691702104670220)) (node (lf 16174686353) (lf 130857454854342) (lf 139646903238756) (lf 8191075022739054264334)))) (node (node (node (node (lf 172037) (lf 6789095454835348815892) (lf 172037) (lf 172037)) (lf 66524279136297) (lf 909355) (lf 112155286749228)) (node (node (lf 10805715085) (lf 127553684439066) (lf 10805715085) (lf 10805715085)) (lf 13356277955) (lf 1693419988264484952) (lf 131948911968308)) (node (node (lf 6241624097) (lf 127555966140476) (lf 6241624097) (lf 6241624097)) (lf 53331750395921) (lf 3260753) (lf 1144016568390221882)) (node (lf 11879653543) (lf 8523604055) (lf 1144009971790233646) (lf 8117288045344570212364))) (node (node (node (lf 79791760605869320014184452) (lf 8117423157731438084116) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 855787295844155546) (lf 7315497005) (lf 117654455762988)) (node (node (lf 1237015) (lf 118757993938976) (lf 1237015) (lf 1237015)) (lf 5973286983) (lf 17114710238) (lf 1144046255204073524)) (node (node (lf 4228128783) (lf 120960238452816) (lf 4228128783) (lf 4228128783)) (lf 1810629) (lf 3285391) (lf 1008923972329013334)) (node (lf 33538124849165) (lf 53332287299617) (lf 117656670355510) (lf 7969849200743446724620))) (node (node (node (lf 1006739467) (lf 6789140491931134230550) (lf 1006739467) (lf 1006739467)) (lf 4228341815) (lf 2089199) (lf 131949717749804)) (node (node (lf 5973155865) (lf 6789194543922755797030) (lf 5973155865) (lf 5973155865)) (lf 51132727140421) (lf 3277079) (lf 123153356161078)) (node (lf 10551960982613844475918) (lf 999917878962077846) (lf 3441021) (lf 1144037459111116896)) (node (lf 105015240155279) (lf 827491) (lf 112158508154885) (lf 5682272792713718054926))) (node (node (node (lf 9961448974183116652550) (lf 120956346138646) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12819341473) (lf 974947) (lf 8855274920576303972398)) (node (node (lf 102264984453258) (lf 103366441533496) (lf 102264984453258) (lf 102264984453258)) (lf 1062970472298815628) (lf 3473717) (lf 8855355991966666555450)) (node (lf 1368103) (lf 1818844) (lf 112159112134700) (lf 6051198665889813790732)) (node (lf 3557187603) (lf 66527500755045) (lf 1144046255673950320) (lf 96766553096206))))))
set_option maxRecDepth 524288 in
private def p13755 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x124c1cb852d12a126de1b583c28a5b14bc29684c9129e129420b84b4936b25e425649b3888610b24d3c4ad135208b2377c13110ed172e06383628b8f068c0c2421992ca086227dc2570961086636e85690b8e086402c805502da172a153c2a709f600fa2e3c3a3072e1bbc36e86f109160e9c2e386d6917322fc45c834f10b92656033808092af13242a6421992ca086229ac0b308070394063421992ae100c36e8569043214d24abc39708060eac37a82198dde26942b6850d0922086437886e7120b0ffc250440392ca100a299c8c5117e12744544497899e13540f7440d8a662532201c40d0dba15a420186d7092e1bc41b5894501e2172e0b388c2892f1bbc20186d7092e1b742b486f10b8f0dac1d586f5134a15b428689a7093d100e36e8569081a033c02b86ef0b8e172c1a486f108260e9c482894d0a66066c20180f101da039c461884d110205ac0558947818a1374255440d92ca10322aec38f0d99103636e8569081a1572230c39506fd09d613a84610989103636e83a70dae1bc41bd836b0de21bbc373840d07fe251a207c167081d1e561c48769887612922b4c397073a14d629a86f48abb1bc437786e7081a0ffc4a64551814e05b21c9c39306fd153e1d485348a931fe409d87ea8a8b02cc06341f1899e13540f8454388760e244c3453f86d6127a0d2c1a502f106a60d484128a6b117c25f4533920a12744a242fb88be26ca0b0c4a902c101a601a8068807700ec17d453184a2255a1f0c3e1132914ae08c8794889312a43b4422f895208ba0ebc44903ad147e253853087cb0f7c1f243ed87c20fb2153c023054d031601780c48173007c05c407f805a01fa158c03305610ace01982b2855f00cc15744b9894e12e21f7c3e107dd138e2ae84e28a33157429a44e98ad213a228bc53f0a3d143e29f851689eb143c27a44ef8a1e13ba276c53309d9139e29984e6884b151421245118a8a150a286c5510a9d13f62a884fc89f7143428844d78a1a146226ac52b09f5121e2a48486807f135c01f44cf89aa00fa255c4cf007d08ae254822a846712a4119422d895208b2118c4a90461129625284aa8963129425843e787be0f9a4bac03712e920ae193882a88f3110423c496d87560dfa13bc46104ed033601b80cc92d3009c4b4495d804e25b20c2c0390309061e01c8186857300ec15c41898072062203cc02500f102f601380bc819300dc06440cb806e032a040c035010101de012807680f7009403d40c7806e031a0bcc02902f105f6014817c855700ac15541bd894a25720dcc1bd03721eb24d9c3ab097d269e1ff86e680d30204034842c932b112c1f74973887205dc0e1483f8f8220fc08a88ae8f2b040408a87949057115418a45398f3a20ac09188ae88f3115419384788653115419484788a07129429c44b78ab215a428184b68ab7269c2ad4481894a1202266c4cd0a05231e21b84ad894a12b2430c8cf10c2083c46344f38a8a13ca23bc45508ed12be25284ae8ed306c43b44557905e1e840848888890312b44b984808a73265428144ff841214e42a284fe8aab0e5c1c2454b885611e2228c45309810fe622883f88a3b151429c44d18a96134401f4325864a147401f45378a6e15442af44dd8aaa137226dc55709b518c612586308c6f186c125863686630cc402e45018aa214022a3c5510a8e121a26cc55509b126c6053805c89a700fc26985288a3b13442a5851c8bf317dc2fc805c935f07dc0fa805c845f06bc127822e83cf115c0f349ad871a059c1e2498388c2260a4d5c4590981268e25482610a6125de24d89a28a471544291450b8a1e142a29dc5450a75159e254826112ed12de254820104be08aa240c5670a06129c25b8481045526a64aa8558934f157429749a58922112c25a49a38186085a4d0c3950705267e269803e84ef09dc26244cd899a13c24cec447096914f622b8478884b14f4212499b87220dfa4ccc45703c5265e03987d2899313242ad4995899a15642564993836609c411f4991836610b225dc4a70975263e02a805902d9263622984c48a63125425c44cb899614c24c5c1b30475033605980cc9313113c253849504d612da4c3c4a7095625e44c2c4a70922112c25b43f187c20fc24c1c2770981260603987c28a37151428d4541929e15024bfc4a7096d25f6458897b908604543e2497992e6159a0ebc1ad03d6075a4bbc201045525d607380c6896b129c25a49738ad2156227bc54509ed134e29f84d282f700a40ce817a92e3009c075805c82f705bc0bd42fb92e20ae4181829f05f525c616582cd05f525be22d842c92db02c405e496b847210b24b4c0b101d602f203ac02500e9144e0ce803902de061a282c039033e0622275c5550a25058611981610a0a1574275496788c209d426044bd894e125413684bc92cb0e441d1837e92ab15a42814765887e25521f4c3df08720fa232cc6590ec9258e4a7852c82b7030c0ad4961874e0dfa4afc3a70709257621e82550959255e1ce84a701f20e344ab84cd0ab212ba4adc56b12b315742824957894e140c2b3822d090212e24aac073038d1da60fe822a8cb319643b343e982ee0fa232cc38d0ed212241ce84a70cb215642668567097209b437746598ed2129c255843d0cb1254e10e84a292a3059c1e1494f8ad2159a207c07302551036206805b081d) (q (ReplayFast.packedGroup 6 0x129c20d4421917e21f409888988837106c24385470a1615b44f8441b8842106a503c807028222b24c8c45713211cde39b8478940b230442581150fa1280e48e88071403054c43849f3846e10b217fc441064e0bfa457c80910e604e445742fd864e0bf24f1c9e1062526de03987b9046a1f024dac4630629075e0c081d687df1114200848b07dd10fe231830e802f004c00b80fe838b01cc21f81c4907720ec3dc8115115526c60908123115520fe0d9823e8f0b028403d4539907e14e408c811d0f09267e05184c692e7118c0f1454d80c601e21f3c43707cd12de25b84ac88d7101c2a683448863111c2188345080e11aa2b2c4ad12f2273a27ac255035a07ac0de897309ea15924b1c9b512fd0cc619783308893278c4d4844886e3087424784a0864b10cc1b84001857e000206ec0dd0649103e1c5840e8833125420c44ef891211ea23fc39f09dd056e1cf815a8837106c23f43a984020ea223ec44708f91f7601b87dc920b03544db412f872e04ba415c39d139d18ee245890487af03c41eb42d585aa0aaa1f2c43107c9017e041805e89bf10cc31d43e189220f820c3c02d030d106613089f30acd0ea60d7826104550dc64da847c86db0ea425f403d882e1064324400586da00f41b84003814601ea000c033069e0014001800109be031240bc0a1098d204604d8994901f01ac216419d814e0cca0b7c16f0339203622a87fd888210b23fdc0fb00311f7607189b08e6f110441581db83b617ce04d80688b6b25741a345ad80aa258a277c15b09de15cc25e4513873e144a2a0c0e30a89144e4e7815b09da15c20f3c1f303cd143e04f84c780c601d2159c0c5098e0aca03bc09f00ed0eb61d689fa87af0b5c1eb837a858300cc16041e1800e003402e406580ca10b2073c35701ce27620edc1db03c210b20e4c05700b20fd420941c1838210640e444d3879205b2001c50f133e000c15742b180460b144cf409789d60ac2030c09700c20202267c4310a8103862738508815f038405742d385a60aaa241c0a30e6d0d16223848912fd061e01781870fd50cf6269836e830f00cc40780310ffa061c1fa8817099e05ec40187fb068a204419d833d101a16b43ee41878066203c01887fd1402061c00a84831022144c3fd84cf10060d1440b82d108210d162f9849d101a16d41a282050fb9280601887fd0a261fec019880f00b6015c500881106b20ae400b80c8940300c43fe81a11006068c40b8057093a16d410287dd015f02bc05e45f3893a0f8c2f945ad840a0f8c2d645c7836a08ea1fbc3fb0b8e0fda4ffc0ed12b927f604c8994898309cc4c6447d892a25fa229c453098111ee4da84b4884f11f4213847a92af12944ab849e93f7117c26249f98ac2144423449f780a2031a4fac2b706b9130613984c093e7142c2b9897e93e325fc20f822a897f114c25f49ef81ee0e0a2a0c4470912101c2a0897e93db259433d415b84da056a4f5c433095911ae235856e93d310cc252454d89c615b21f2c40707c9146628c854c88d7144423549e3849612b22a0c54108d1196632c8752813b0ccc04e831693c3018404b80748907039c24149b7815602e2270c2f9085913560da8240899f03940d08224898f135c270445988b2131a0f6c4cf09aa07b24bbc3bf128925d602b837a92c701441bd473785ea0cca1a8c35110f91abe078837a8d1f119c4a644d1816625d2160c2c109a106760ce818489070d64064407f80c601da02fc05f00fd11fe23f84830c9325fc4ad822a800b267c01f84df09ae031400282ae864b0b1c1df80930649138e28684a0842b14dc1f241e9897607964b183c482bf10f4258412f87220df41c389e1074e19243ac874502ce124c34782450d7a197c10c826d072a1cdc4e78073087e07ec061856f0ada15ac2b884f30a02138c2768977042a04bc0af817f13c6081403e8699039206cc23181e903c91a3e249838713261a644e68571099626dc3b54649874e27841be83870d5e1cf424986b50c92270c2ac894f139a1a3c13889e78366090a357c219139e15ac2648387072a12bc3ca86ae93c30eac3b783a713c1279604f807a93c707ec13481ad042a08143b249e18e8e1d6c0b383870eda0dac1e1852f072a132431d84a48197038c06549df812e01ea3f9c1450fe5277624484b893b710ec25849d9816603224ebc1fb042910ae215824293ab12244e349d388b60adc1fb42d985b210524e8c17707cd273e136851e939b09bc25c4449849611224e5c0a502d927260bb82088c7710ec31d49c7894a25e425c49c3887a270a4e2c0e1018d18ee21e863a9387095425849c184be1c720dbc1b7047d12be12b84ae9373039c06546a78d4e1af4124871a8d4f095c12886a6935b014c02b816c8c2f185c12b82530cbd185e35e82590c2d24ce07786f582da014c11246d7818e1a7e02883328ad303e4116455d81c6031a298c2670a610e4e21b84a4867f019403a4219843226e44dd86f5067e0e4c1cf86d708b60dfc15b835d07a20c3a1c9c6f313720cfc1c883930aba252219fc6f3137208644dd86f50dba15a41bf8385070e03dc37884890a5a0e5419f869f0d9a24cc3ca8167135a095c17089bf8ac6139c09549bd8a5a25461b589509377116425f49b987461bcc36e89b90de1262e138898a93730e9c36b836b071a0eac37a83a70dae) (ReplayFast.packedGroup 6 0x80424a841a82eb1d7c002870b0902001438581af0c9505be139823c82cb06ac11240e5836a090a002c6b70eba192c0de8559129e0014139827106a61d7a002c6b70eba192c0de8559129e1584002869109ee10c432583350ebe114c4d587570dbe075c3aa40058d6e1d7432581bd0ab2253c002843113061d7c2aa8438800b03940ba80050472192c13982710ebe1b7c3488495035a05940b780730e5e20343ab843503d6070c23084f1072e0ad20b7c2b101f6001411a80e504e205bc0b2818105d70e9c23042b181f6001411a80e504e205bc0b281810d221b7c11c864b0e7e0334061878d102e203443281eb0ead060634886df0a9a1ebc15881810f661d54107878d12b603320b2c4b50c950396002823501f6192c072872f0a9a01cc25a86df05620bac4e2816501d202f2175c7b30f4a1e0c10286b68563100c14181658f361e34061813d0e7e0e9c3dd40e58d6e001411c84b7000a192c12986df04e61d7c21883250eb903764df89c2800b1b7c1d6875f01f610c432585e90bce10741a4875d097211ac21e82590e5e153423f838f00e6031c26886b7019e038c07287bf083e1e743da8005064a15840b2821b0a52146c06e82b105d511ae07b84310c961d7412c84b90e5e15341c7807308d60df43e186b7027a26fc20f44b98c961d7412c83ad0ebe10c4485864b04b210c411b8325096f20343ab447f8862192c397854d00e61e3a20ec6df075a1d7c07b84310e7e03341cf80c310ea0df4439841d0eae111c23f8163023a04643c7881b102e25a414a441d886221cc3258455083a21b425ac2590eb9107611b875d0ffa0e3c39743ad875a1b7c325875d04b210c439f80cd0186107443644a990e204e44034485900204e4434446b8862192c397854d136d10e628f86de886310c436f826912ce1a42218c75f04da1b7a20fc38f087613ea20eca0b08be0eac11a84c4882f09b44b1422b890a107c20b85030455106613983ac87f3200c4358139115108be127822f1352231a1f3c251134d0f96246853e846303e411843e184da19b21efc5610abe14ec28683e1041618ea1e3c44f0a790f1622a830e87531c6c01886f286bb093431643538d220cd64c486de864f028403f426184c21b7a190c44709750bfe12784b682c3030c0b042fd88ae1ff215ac94f13990aae22f830e82b3111c1cf8493096902fe1878097859e0ae201dc9650e0e059c38a838d00761c4404b86fd063a0aac2ac856309d2132c1e283c7072e0e6c1ce8367070a1c0438b835d01ee0eb422f82b506c2097405f80b302b201f436b831485572594383871500761c44219838d09620964319409792ca1c1c38a803b0e220e341ca82ab0ad613241c9870e80771c5401d83950dfa2594383838d02ce115404b8701074e257c17f8717073a0bf41e183c506ce0c6418a806701fe02cc1b042ff812e0db4380409792ca1c1c1cd871500760e5437e838d02ce0bf41e1836b0e2500ee04b86fd08c211044b082ff064e115401d89e2812f025c4b68716812f025c38942fd92ca1c1c38a838d0a5e13243b4409792ca1c1c38a839d071a1224296809685572594383896106fe1c041d582ab0e2d05a6183842c812f12244b28707073a17542e9843b0f2a271c2af85230a1a2584380836b07860f0424f84a302d205ac09d831b03360d541a984ab066a025a174c81502722202155c39909262672109c38f129107660fd821282e3067c0b881d903090a9e074895c853b004402880bc8467270c12a817713ea157a116c3e70a6e0e4a110c1151361087e22082fc842f10e44e84213887227440bb84fe838b10e41ff89d10a3218ea0d8ca09012105fe1238662825b0e9413a40e181f20244070840e8123080412f8568807b0a7c1554031807a02440d8821f035e00c410082610ad625644d080f7142208b2018c2010ada071424782610a0200c42b589590a1a06c40968217043e06bc30c848f043a0dc4109863b07fa05fc1fc865a838b071410fc20104c215ac4ac80f90465085e324865e838b06c40d78654825b06c401e8261141e177c0964031806200bc10b403d807a06c61288566807b00f44b2864c807b123c4b2824d007904b613083450ade14742b6848f040212a41ef843108d6133c1f28547012a088410f8321053a0a9a06bc36b12a502461ce89a2807b0ea4285857313460e5c0d784190a12139c28384f30a36111c20e85ed0bd60804130803d036212e42308387070a1cc407b81c500e61d94096812b05ce0ba40c880d701220b0c24b4567891e159a507c31d099d0e0607b8380838b06bc0e286488acf0804130803d095a159c50744cd80a6014411241c5899a0712509c10f0f412846124861893af08744eb4a0f807a258a2b3c559083e25542b349a781f2269a506c20104651cde22a873694170eac1c24a09935212c2192c447064927d627e820892e31104015802505f9069e0d3897092ff03bc0b64301805600941804649849a0ea225cc26104020dfc1c1839701ee192425c495b874e0d944af480f84aa258a324c95b04650d9615b89f509a20d921f7c18107dd0fb620083ec88f307cc23c407780c601da29ec26f12fd09960f9853c8363099422781b10c91145e40780fe8647145c19143e187fe0f82224c43d089127c648c891f093a23fa243c3ab13f50fc60c083f08837))) (q (ReplayFast.packedGroup 6 0x23c2013c027004a00a412388610f6620dc0dd88f1050a045445340d7803601c42dc85b70b2615e4229843d035a168417f85a2816f23d43d881bf119900ae084888a8037006c01585b7016e05dc2fa40b7803600ac0138025005220cc3d68073024617841ca88da8057163c00dc0710056006c2ac894f02ea0e5405b401b816e0e1c4f4801a8057035c01585610f2900ae024804f12ca006c23282db0666009406b831d0f9a00ac49682dd005223643b98447037a10cc25380710a221094234846d07c617c42cd81cd068906f62b584c90f29035e4b280710b3202dc1c3801b13d215644a789890b8102de4b284808037035c03881c70b2615dc2cd81bd02ee158428e83e9042e0a9403885770b2606f42b084f30a3609542ba843b004e009400d802900e60e3c3b284b70efe07042118391016e06641738599063e125a0e3c1c70b0e15e412b88c70ab2253c4c4857a838f071c2d581bd0ab2253c4c485c2838f096406b8073118e15644a789890ac213cc06b81ad0876071c0bb85a0838b124c1cc847a81af035c0e289710afd07162c580d7887a01c40e2849501ae16742d8826b089e203a06bc07103b2035c0de81fb043a09542af855909fa253c104898902ee166a0ecc0250056087c2ee41c58b92035c0de8559129e01c44b881758bba165c24483c681af10f403885930b661694227830f04b213ba064c10302021e22038c965080e01c42ec847f08ae16f42d285e1071a07ec10e82330afd01c60e283fd08ae11fc1ff849f00960094014802b009e076403885790b5e274c1bd85a700e60dac3e383e30f4d01c623f849f08ae07140ba84890f2a157c27e83ff07fa01c44e985890b8a05dc12a821d03f60822038c04d009608943ca855f0a1a0024027837b019201c42bd80d70b0101c62058409004a00a40bb8071093a01cc3d3407182ee1e542af850d0712009c012801b005208cc3d188310946217c0fd81ff00e203441b5822d805e251a0ecc45700960094014804d0b6e163c1128431083d07162408387038a127c22b847f045a163c2db82b50b9e10c40ec422d82ea12243ca855f066e143415b83e5094216fc10e85a6838b115c23f81750912127c1b3822d130a08b41ef87950b1e10c40e285b687bf15841ef851d0af6085c2d0422d8bf616242d7817704590d9e1b384b50b1d127e22b847f00960094014804d0b82161403985a9044a05dc10e87a286cf009c015856d0ad61434264849f07260d9c1c38346856f012c00482b6896b15bc28e82170b6d11fe20385dd02ea001422b860307120e4c2ac894f073a273c2e642b7856e172a22bc5e5080e176c2fa87950ab2253c0ba839d02ea273c2e14407809e012c013802b072a11fa187c39708c105d60138029009a013c4b3860502ea17fc20385f7082a115c30385b9109e23741038205061e231a22bc9670c0a123c2e8440780960124026804f080e17e20bac96708ae12d40ba85e2896b259c25a85f682eb0e540ba87fc896b259c3038591096a0e442dc8177096f0094014838f00e61ea225ac9670bde16440258049004a00a40b6816700e61e640bb85b88903012c013802b009e11fe1a3896106f505360a6814510b511ae3fb81490fc110e60138029104e228410388a6886b22143f988568863173c2db821d0c05107e0bb82cb80e61e8a01ec2cb007910761d5846087b30e441ec433581d2134a14dc29b055d026e04d833488370d3c1b743cb8796029c20cc0f102d9105e04f816c875b03a40b640ed81da0d9616b837a85eb0bd400143538c7a01cc390434b813205b219ac1df132905fe19a871f02fe1b020f0c1e100e90cd631b8255049e1aaa192c325111204443d04325820e04743cb4301860220bc08e878886030464180430f89c6157a180c1230f410b3e4608943077e24fa15ac2530b6d0ac6456811d0f7909861de83bb127908e621d840113f21da2117c2cf05ae0c3a115c25713d5084e109822b0ede25941ce87588457084c117896504560e5c1ce846112be1ad412b872d087608e41b28752847308642258491082d08be109822b12ca0e7c1ce873c845708bc1158746845f08bc4b2895f072e03dc35f84610e721d6c20f856309ce103c330422f84b21982115c39b12ca1d6a109c21312ca1c241cd854f0e05084e139839713f506061a5834f110105d6214830082b7056c39a846107561db4117818104721aec3b5825702e90606109838d0ed5056e0c08719042608ac11c826104e609c43b686970de2113c09784bd0ae213b40b383a70e8627bc0ad42618cba0ac4039826085630b6c2a6838484c308e43e9422b8cba084c115838501ee0e2c03981670ed6096406e86ba845709841d5822a84c3060438c826105b60ac42a6812f07050ac632e807304260e2c0c0871904c204bc3e042618cba0b6c1c282390a9a260211cc1810e32084c1ce839b0eda10643a1418185f61db410985310ed50586100816082eb1db40ba89790301084e0028391042508ae117876c84270e8c3b581d70eda08ac23082130e6908be13686f084570e7c4b0874283af0e944cd4181830212c20dbc081132a06da0e1c45f062d060621e865c82eb147c37840058eba0014385864b02ea1a4407c8263045e1d3a0bac96702ea10f43254175800a1c2c128875f000a1c2c130875f000a1c2c0ba822b0dbe) (q (ReplayFast.packedGroup 6 0x79a212c43d084910e612c860e87770e2c39442cf8776246a130c2cf04c222fc1dc88bc877724641dd88ac886f27840018314822b21343e9811511850b7616e87f4886b1d6c38480310db90876370821d0d7110c63b082150ea104e6218813b02722022218c873027e1f9a1e1c38d0786156c2574425886e013a211c20d1071107e09a892684d7097c1358232883b05540ab87ea8837210c3e28109112500ae0158834866f0cdc20d814702961faa20dc7f102a2215219bc80b10ee0514449419b866e25820cac1090549062e0ca819b031605ec46443d18f9a048c42342e985d20f42205c7970f22051c3e24301908620940a3881c85d30c041744409924a21fc0a88812842b10dc10a440781c60d2a062c0d10189017e0cb805e87ff03a420b4239888a08e21f8c23505290f1e1e3892087d31e2c091881887cb1ddc09187d687c3250434788fc86af0d5c1b3812307410f6e42681230fa501d640b822080cb019403a43d7867e08fa192c325111221740a488c2864b0fc4098813711010c7e19288c10fa2040c44d4301828204f43f542d785ae0fa441742d782320f92009c41d0025025e1808a048027119400982d712d9004e1d589bb04ea004c23283db012d02fe12d8296812f16b404b401388be0f5c18f80990102004c05f43db87220f6a1e8c85d1186054c3fc4371811a023c47c4009801222b216bc2d707a20dc2064c55701920f8441242df8236045c3c4414d85be05341f8c855027a22721f7c4a911590c4e01e831287d3047c41e43e5824a22b21dac81705290b2e08081171121041e165810707690b2e165888887c7042408587bc87c304543cb43df9106219c233887a878f119c494420f8422083c48043b790ee218c105886a876b246c082889a87431ec43ea84670f990dee1bd8893027621521bdc1350ddd0d9e1b3883486e307fc1bd4367909e119c4234357927e23ec233894a85cf0b9c1ab87f1027221521abc13302621faa1a2c30106890ad615a888a845f08bc452434586ae2302117c8350202222a0fdc17303f5041e08c811f020e208204bc45f063e0204009822f012e0d12198c85902a21fd216ec3310fb507ee16e81fa805b00bc01643578a56208c081878680b7016c4ba434588be0274155422186ae0d14110877d024e20b21abc3570236045c08f878686af20ec08c811d0f05088609282210f3d0d163cd822110510cc608a81190ef50b8e21989f913d500b6019802c8043007c010801d0efd0b8617182e0863f117c18a42e1886a0b843f6815110a1017e0c9819b119500a601484d900bd0c3e3ff888b028a219a17fc8a50ffe04e443342b5914a04c443341c38386202c458813910ed0a6e14d82b485c70b84171813f02761f7a17dc25f0ce90b9e44487f9028a217210ac215118d063e17882d4805b00b43f240c5815603120c5c2e7031e06640c588e6831f0b9c46f818f11e50b9e0c6819b032e23820cfc19f03090b9613783e085c7214c44281390fdd0b86170814b026a051c3f042e1886a04cc09887e2829b0b7c0a68131026e1fa216fc2df029a11aa16fc7ed10a2054c44341c7838e0b843e882df0f910b8617082e31261071e49687cd05ca24fa0dcc193032e233205bc0b70372071a015c02b0f610b76154801885b7230409387a085972304086882e8583066c00f80d905810536099814c83470efc44b405d88b60c4a01cc0390346017215bc1af14190ad64bb8940854b222c44b8467113d0a6e1db83b51279098e136826f0cc9092e131826f0d8d08ce342826d0cd5085e4ad803a809f092c32a8233042e013c2b584c9095e185210bc217073a195a027c04f04ba085c32b851f0c49092e4b28646809f25943238625042e195c329826d073a249c02783a70c7d013e1b580c31246013c43b4233871a195210fc0cb10ed085e1d586250ca612fc13a860b1376193c328840107de14ec2a983710c29082622683f083ff016434f40d581aa0afc20d41fb854200620f2c7910f9e0d3c3e541d980c603fa003c0070661074600387dc839b001c4d74019800e006202ec00700b9071e3de81bb11a9070e2a48151027e217206ec25701b9058612f8160809703c402540d78742266a035c06b01ad0706071816c837f038c26941bd85760a6a0dac3ab0385038612680e08003035400041ad835a22c446181570ff106b60d68927027e20520d6c1430282202a048c251012105d643f88130272230206bc007036a1fea038c0b313ee265202ac30d0859013e1ab89b8809b0c342f9404b931e0dea024c7b70faa12743e74029803a020c255402780aa014c209402583ca0c8200dc38f07161d82005c1fb043a2722004c83d022a1ef2003c01b000e0bec2ff80090b22006c30380710b3e13d42fb400980360bec2dc400781ae012c0268007044a114c00d804b00920094014804d009e18142e885910bf225c410e81770596178a003c25b005201c402580090016013400385b30b1a180c12a8185044a17342f88177018e2182003c01b01ae001c2c8801b0c0e095402580490052013402785d1044a087446781770bf1001e06b804b009a114c11280070bae15f42dd8255043a23fa003c0710016114412e804b0012031c0268185000e173c2ca84490af5001e00380710092020410e80270b1e15dc125848511ca200421c81d1050a) (ReplayFast.packedGroup 6 0x39406480af030a015419c84210562039c09d804d061611cc0818341093a001401c88b90045039e0d180c881bf09fc02a834300af00640644055863e00661be8018805300a41c5838d03b100a60b9826f0d0e0e3c34940198032044c00c801b84e2064200cc37d00ae0a2c012823500360c344fe823703c605ec04c8419080e0c2c1848019051226b44c782a7048a0aac12482f5037200a41e880de80531f4443f893f1272023c000401b8032015c144828b131e0a9c0128235046e0914155824900360bd402a8029054e0bd41e889ad131e037e17a8249000a12741a382a3043a08540be841505961aca014c0df030e1f4447d8813127e065c0e982c7005101560ce8169068d006e4c7819b0d5d00661be802508a6015c144828b135a263c1538025046a08dc122801b006a0c2404c830b080e27f4033805500ba109c20c816d085e0fac0c183fd019e00941cb80fb074e006414c82a10546039c17a83d1027e10c43a085650da5039e155824905ea21fc425893f127202ac106822d069e0aca00dc02503ce015c22a82a7004a08d411b87fd01ce0d1c3fe803d01ce0a9c18989ad131e07441b182ab05ea102400d813f05f21a3209fc1e5024621141a7881c81cf0a9c07383cb0676102415581c700360b94345401b84de09a400d86d081fb0bcc4f94057804a03ec07e813f046a08dc1dd80af12ba25a402b804300a20a540fc81c300aa0c2c0ee844302fa07ea0ecc73b04de1a2209fc3bb12d202bc0128235052a07cc40881c28273076429c813f02a20fa409c41d985ba0b0c1f2418b91da083c43b40258316076412d829d004a0b3c08241d984b6062c15381d906fa02840c841a3815e070a0c5c025049a062c05281c1034627841428336849b068c0c5802505160e820d1c025102e068a123c91b12320ee448a41a386fa00940c5828b0219062e12d818b020304040d183c7105d062e12d80eb86fa045a012c0eb004a062c26689a100f5062e0758025099a131a075c025031603ac37a80250316091c12d8292848f25a413d8104831700940c5802512660eea0bfc24d08ed02fe22483ac804b0eac012405d8822109a012c25b0872099405f898f135a058c1fd8397051e034c12e80250742027c20c89e102fe104c02e83f3067e13844f2417f88820d9c152810b05bd009606983870632120c17d817f048e0094353444981320cda220c15b0d4e27c21e8c3b907a10bd64a187cf02462122132c0bf0872112417a844d13ca1104132828e889b027c0e089e104fe0cda17ac2f50705112612d843907f60e8221cc0bf0a1e096c1be83fb02190996132827887f70fec20fc34307050fee15380be853b268414e41d981620762167c0a50759040e3ea88c50206227a0c5c9330191041608282ce821f043c0c542df922a23d4233891e8597241c427820511b9046e10888e8820b04145098888820b041408d8796856322a444781030f6d095604681f08493240c41c81230f6d044e153810d8562092409381250f11034e08680d30226049441242498f7a048c41e410d912220f4086891a83470b2c0858888815b002416f87a1024220ba01cc2550206068a011c8a910ba22244588249117a22dc3d088a3015a008c047818d00710f1e082882481a7212c44d810b123500e60698038823320d4452811911f50eee1be80968743028417d41cf924a23bc48188fb0fa2236c10581cf03761822198c4290a950b5e15f82c51255043e16b810f0242207a16bc78102161e4a161c11d02321dd2126c0eb02c908b616382bd126900e6106822c804f00e41fa80268493092445d82c51165092616382c311690286126824905ad01960508064864720e444781090f6d0bee44883e310790be61c683ba85ef250c4a288490f9e0df4084889885af094421c425385ee0b5a126c249049a1aa2124c2530492095c31a42db85b6096412b861a853b01e414e807a85ef095c12c861085b71b04129866285af1ac4129864285a3025c4ff831e859f22b43de810311210ac63e8891b0242212a155c7c5124a048c421424d8492093430c418388ba060c1fd42a9855a0c64155429b923221c41a6891c849f231c256843d009d040641e88ad020222420c8c7bd049e246a08bc2d7022e246a0c5c7b3106e0424446405f80be062c468819111e509861e388f680cb0be4032419586ce06541d041db871e1cb20e4c18d032e238a01cc2d1039200e20c5c199031506de41f81b681ab03540ed41a38346222212ac7a1077e1f3206ac29b01a9076e14d88be82eb107c461413b88ea11bc0ed40d591860ecc45e4093924e04ec440406386fe0e0c066826102ea018c18589e1061201ac48b88ab10de244c3dc890f058e024c1a780d50c7a14a4039832280d701ac12b82590c2505d6066806302e904e609c8331115d018e1c1806304e20ac2127c11d115905a6177816882e7006c399406380c6093a035c64d04a61ae2031c0fb098e0144029854d00c616d40be898b05520bdc035801912de05ca127c261098e01444ec89e107de091e127824704aa18c2127c6b90d4a093c30942478c9a091c3864001841a0002130c38304c2267c167827185b6046c08f87d0822f0b5c46081171095092e125827080ff028c03f427193820862125c26d04310626134824a82e706240b9423385f608ca0f3c1b304e2)))) (q (q (ReplayFast.packedGroup 6 0x20f4068801f005e0cf447f8085123200cc43880bd107a03441b785250a4e137426d80c504362412032c085123202f416382c50592019448a890d123e0b540c782ed0219036648e828301a5022e141890a810b02140458033017a0f341e98a0313c20432045c0d90115036e0198a0281b300cc438808501e2036c448814501b1036e04280f1017a105c1be810c81b30d2c4034009817a278400440d382aa242a065c461005902f60658891010a02f404c88070066051443840bd81a600cc43880cb1122021419a80bc81a7032c448891b01a604443de40d381962244019887113c2051440340cb854e0212054c3d50aa1022e042808b01a6201a045c91d00662802042c08b006621c445680a900360df404240a98262224204fc03307dd022e01989e107dd02160198871115a04f448e403f811602143de4033806622b404f891d140e04dc448853501c900ce0578033107a27840544033807e245404f891d030e201c044803302ae242a019c033123220f406d801f007e2454163809f123a0ecc065834905060a1447f80a3032e0cf2054c3e3021d029e1828910807f00fc05381c0807f043c04f83d5070100ce4dc837501c6154404f89b906b2244448a82bd0a8200cc1a480af107a007c07582850146025419d890d037a135c14188ff0152036401f40eb923a22440a7890a81a7026420c409f813e1504075409f81d602bc41e889101a60f8c04f81be821f150444840a991fe064c05488d481d702bc0758100817b052448e4085810a278440340a991fe06340bd88ea80cb0afc1628911053e2432023c8411036054c3ec4045921221b40a988048087010c13682690d29010e337826f0dc5010618380648077247442681210fa5006607b816302660dec09a880b13720c2400c4037806e19e434089650cf60dac333839b02ce0f0c34140378d0600dc1758676806f259433d8681006e19fc1c4831d0472085a01bc9ed006e0db43424037807615ac26480368077256c01d839d134900de33e838d072500d608f8512801b0034054400f801a069a003c007001b010c0208045008e07840218041027e05b4092800f006a00dc08782e106fa02f4006410f821e04fc0208125025e010c0b6837d046a006a097c043008204fc097410f8086010409f816d021d0036007800d068a03fc01a8037068a088411a8138827f0e8c092c965024904ee1ed8948825f05b401a800f001a03fc01b80010299049e4a28181127504960218041006a00dc0b682e8821f00d408741238932082208ec8b1112604dc493411985a20f7200cc0191161044e04c83ac821727cc28b40a38146229408c886712ca044c187888b028e23dc04c827f075a042c47a41138146229408c8867024623f40a981550ffe23dc4f081130f6220d4090811c8247028c452837d11f604943ff89e10f620a9c0918834824b0df447d80a3114a0464433896502a223dc13f88f5024a049c41a83ff0f61047613f88f48233038c4b2816d023209fc47b8541111602640a587fe823323d42a0888b015e042e085883482270524153888a8147058c0898867056a0bfc09e88fd13c21ec408e80a28227044c47e8141026e1ffc44580b30806019c0b1806901fd044e0b180af02320df411740a386fa23ea03dc0a305e201ea087c03705cd02de06180b681530de41bb81cc802f0eac140827d050a117c50580e5062a0c5c05482cd002d031e05782e680cb01943c2402d92ca1c8417c87290d5a095c31c80c70ac2156429d894f12aa043c37d802d0e5620ac364402d8e521ab412b82730e4e000426084590e4a1c8c200848b088a00b415482e2821f07f40d78230820f0bbc216410382ea2272073c1a112e50396148809b052d01d603a832481bf249c458813d10ed03260c48232818f18e44e186ac816f123c4eb4017941627ec2a789bb04ea09cc4ca8017057206d203cc1a90a6501d64ca82e8802f005c1c2406987e20a5a031c2510361015e223844b0ecd015610989a4809b09b423e40398d9a00c437f402d888a0fb2015c075020d00a61e6837e804b09644bc815e80471f1446b81bb11ed006649083bf12450006000801913410006000801913c2279403d807900a2004406382e680330004287800113c200641da853503850066012823501d625744ff837d00860e9c03140018002006420f402184e6121a000c019004a00040b78057135a00640128001132624cc0108023051e02940fc4023935a263c0b1825d050a0094086812f021a0e1c00c82fb072e0b6c035844703d20c6420a819480030eac0128057003209fc01089e7051200640128323135a09fc0728179051606e420d898f030a008c0e7812f000210ac014400188360cdc180840b01320c24185810906e2106442a889900022252014c1d101960d6c0ca83f70825008e4d080288043008400c895e8043006420f80230032009411e80190046009412080190046009401c8933132613544d68185131e1abc065804d050a034c1c381790042043c22a8465072e10a4198832900d21544181802d019e0bec12981c9016e0bdc01581e506d20952026c06b05f500e600c81050047006401280df0046263c4d6828b009a0cdc00c8025061200e2026c1d10071008e06f80250032008c14380c9048610a40bf40398662090a011c0df052a07cc0fa8019004a) (q (ReplayFast.packedGroup 6 0xdf4230402f802209f404d8817001209c4057802e80c3077c0304081802a001414a406792fe0052028c9e1048a02140828067010e0204028895c810f091403380b1131603fa042c965022501e61ce82da80b309b4134860c801b109c006404f864227740ad40058002001413e8011009e03340194005800a09f40088032800b0e1400284610022000c2a284d103fe0352002c28704fa118404280af000a00444ef8003009e04544be854509a2050c4ad805900f1021613e80848097066c014c0290095020e493881502a22202029c053008d00ce01980de80f70d24061821e809b0e740f44025810e00941cb82770e960e740414025810e0094010874a804b1d240268005071a12cc03d80250c81013604381d70e961d243208259087a01341d18088809b06cc3a4880d009a056a044c4630c8200b421b8996810f1c1404480050c82021c3a583ab0db2038406540898e0a021c096874a810f1d24298808392ca001203dc74b10561b6203ac5350485014e03986ce80530f4c014404f823a040c0a1814f111101362568559129e056402686d8808f011c4b28622808f011c2a78052808f18bc1ce862d008e15ac264838d0726013a023c0470c4218bc4d2895b0c4d011e1a4804680a7188402986290c5a0e6c315838d12a2156c4f440538c56188431680530c3e0e243ca856309960e6c4a8405387561cda023c62d0c5e0e343108399092614b44a8862a808301043b0839b0e9901061ce839f0e8100de1d4876e806700cc04988c2806705540a1885c803b150426883d8802f007403981ec80271bac00986c312ca1b6c00b85310dd9005e00b8052802700cc4b286db00261b9c02086cb0712276c2ac894f006e114c3764037802e1b541ce89a5006d010600b82eb0da9005e3758041002e1bb41c68399092626f4374403384b2013a00bc6eb0dd201d41fe80470632005c29784c9006501d6375842500820dac246838d12ad005e02086e906d6005c375838d0781011e00986e7084e0eac03d401787360102009c0170db6011c376807501061b54009839b128a0dac3744083808e153c3764075808e0eac37640538a9e1b5200bc0470dda0e944fd80470dda0e9413a8671002e028c0f5804e808f011c36d869d0dd60e74223843304ae11ec0e28491006e1b52023c69d008e15ac264822b0dd5011e0ac80d70da901064b286da806f256c3724033809e0964127402f86fa0ba2015c309060a0d7a007c0ef001d007e00880a2801f007c287801f054e0a24015800f00220594213402b81520432007c225003e0a2400482a70356014c14482830022143c00786170056130c269804706ad00ae4fe82a70a820b6c08684d3006609b401b401f899a0a241418009014200bc0db8336801f0a0c00880410366039c112400d881a0f840ad400792d208f2001c00301060034000400383ea0044041800100ea0f7400384750656000c237800f002200ac1a2828701ea02cc085400f8022020c000807507ba0cbc0fb800f03ea001c23784750176007c1c1408380ea0dfa03dc017131901d6008807b03e607dc04180af00e9020e041801103e601ec40b8811010a09f40564085802206b2041c38500f70e440004065812a02343e64047879e0002022c2d7125e0aec49b403f84b6010200fc517021625ac00ac28f052200460088045050a000426140118516007c008803f002900de1378036807f029402283ad0516007c0088285008e0b6c01f826f131600de339825704c5005600a825106b9005630e82590d89004600880e9008a272a008c28b051a0a140088015005e007c0c58171047e143c01f402f8a8208f200ac28b0081004614580a5051a0a14017801500ca002403d85410aba0044040823d11d2223c401822903aa00da03dc285051a0a2c017801500ca046c4354065833e14142e389ab04d6032200ac28b001200bc032828d00f6081c469817b034a23a400a82110aba21aa03dc28d0516020c435821111d207740a88802805f01ec017806504060a2c041820d010a143c0908790810b0a2c032802f040601ec041820d051a0a141db81dd066d020e2a0899312ce09b412f86aa80f7082c106828b050a01ec2e3819f047a1504431407b84be09a401b406580ca011405281c080cb0a14421881d051a108a022c28b050a0114153823d0081011e28783d6808b0a141458041014a0e4411d833f021901060508008807f1f1409088428067011402381210f861de40a9878e805f0a2c004c009003e00fc456401f8012021405e801f100e02240418087122a1ef447a802f008201ec1a3402f81b6007e4f080090f7a023447a808f122a00cc4388309123a0a140694009801200cc5018065075e0002004c065010a2464045891d0766245400482bf014d0026042891900ca022c48e83b3122a0ec448d803305360c144888009055e06f414c890d05da0b4a004c0850066022c14d891910e202f441e80ab01a2007c017851509d6136c29280b906e6002447f82230955022e03280850612091c1be889113c21ef405e8109107901960428919006621c4032829b069e24441858065010a00cc14d809f100e21c405e814511220df4287810c80cb00cc43880650012201c1f781510115002605e800913c2031404c810d079225fa062c03301b221c2032c065010a24640198871017a) (ReplayFast.packedGroup 5 0x11c009817700fe02164b2800080ff25943d5839d0dc1006e042801b046a00fa00dc3cf07220024138801b00fd021618483cf0722267c0d1809680370e4419684c70035018e031812710f20d3449b408381061074405815310ed01a6137826d0ce500be040802f00d101f61ce8644809b03f4026407b8a82090a03bc2630d4609a4334400d87be00340aa8261006101464f0805101590196007801480c70ab40c08351024d00664cc80188007000c00c4061878a006202ec05d0031009e232802680b7079c00c405985fa006202bc4651365015623c8018809f264400c404d88ca027201cc471003100de2328332806b119420a4031884e0062014c059008d006601482190072013c4d080cd12ca006439e80c308c20e5c07b8395009a00dc3ad887f006a1592014c021003201344b2803704321c24100825f07cd0066027839512da015410c8039009e26840668461072a25940ad803104960dac061801910fe21f413c802f00b60b6401481cb0146220c42e819902d60ef40f7887b09f20c241b280ed060603cc40e887905820fe202ac04f08c20e5c02b404f92ca015401c804f006e01340ad8061094a158c265855912aa0864048821312a21c0a030c96500aa013c02680370432018c3844055844e084c02a8057804200dc026815b071a12942b184cb0ab2253c01c8219105625443a3405592ca0154010875a80ab25941138213009a056c10c803704da013c4ea404d884a00da018c15b0072086438180310e8d0066061839b00f621dc49388b1019a0064449403984320e9c2a7896508c2256c32c804d0496056c21a80390e3a080402a4039806e150c01c4055806e1ce438e843b07cd01364b0838712b6257c230854f12ca056c113821301f6196402685fd0c021d6c39c8167118600442ae898f135a067403b80a31102104c4a080650fa603044a6831b00e610140f8404d806e137c026404f806e0e340ed404d806e12944c3855904ce253c02a403780c2013401b839d0a9e1dba026c037074e021434c804f0ede00dc4ad805712c20e1c4af80f70432259413684bd0eb215c40b384ed02ba01f44da83190099021601b895f01ee013c3b7895b0ece12444e6857109da15bc29d826f00ae25841c3821912ca048c3ac82ad02ce057403e8311063207a2027c54f006f1bcc3a2804f0ede25943ac839b004225943ac871b006e056a027c26d0e8a0e7c0ad86bd016e14042b6804e80c325943ac40378432089c3a2836b006e03e4061849b00c20d54156865f035e058403e81b480c3097c2908959056e197a017c27d002200bc0828061018e0402017c27d002200bc0568117064e))) (q (ReplayFast.packedGroup 4 0x97400383910706004440b800d00360462006c0110025001e001801104ba0014040899304ba205c00380ac800706cc12e8965004e01ec00182a7017d000e00e80270096259412e81b300f6091400b800f131e26b40b181b304ba00044b98463000600d402b81070019000e000838501ee000c010804f00aa10bc018803d06fe0d8401c83870962158c273812b00c600940168353081a01cc03e4017803a009c025800f12ca263c4d6825d036601ec0008083070a02644f0816d12e6033c0bd8019009e00c401583050072017c02a804b0396007c0318045004a00b4024806f00e6160c00b403180ba00c41fa80608033118c0d989730032263c182804d068d009e4b2800112ca06cc12e808100ea00ca00ec25d00ca0a4a009c01d0065000e010800300250036006803080271dc413686f68007000c010800b80d2004a001c25d0366021400181ad00f6020a001c021000602144b28385036609744f0800b001e00444c78113080e026420c801508c625cc00c8037005603f4020813a803310fc013800c801725941c2825d005e14d401940038042000c00c81b3010a198c02c873b0d820b6c4b283850ec203dc20784e509fa1d8c00586f88033000c01080138d3609a437c400384ba09bc1368673000606cc02d801900b227840bd80530d42) (q (ReplayFast.packedGroup 3 0xc13f8009004201e4035400392ca004c0018011000a005429a80010065000e4b280130016001c0258002800f004c4b2800b0a820264000808280072594009800b00ce004c4b2800b0a1e1504001823705120a9c000808313fa25cc0bd8361000d002e0018081116213344b484c712f5001e01188771086249c46b8901124608141a68610800725940078021000600340058965008600a421e8077071a13ec2b184e702ce091400380f701ba04a403680b50776000c003825d002e01c4019401784ba06b2009c965001f00041c2400d80060084004800b04b200a2003c085000609741c289fd010615041c240038006) (ReplayFast.packedGroup 1 0x12ca0014000803f070a000c11a8009005e14d402882e88007000c01f4005807e000c13f80850026143c153803b12ca)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13755 : (runProg 6 (evenMask 217) (s13755,get4 s13755 0) p13755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h86 h91 h96 h103 h106 h109 h122 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u101 := (R u117 (R u109 (R u103 Z1911 103) 109) 117)
  have good : Claims4 f s13755 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6982,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1248 57),Z2671,Z4719⟩,⟨⟨(R Z328 u79 79),(R (R Z7291 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u96 Z1637 96),(R u57 Z2922 57),(R Z5232 u124 124)⟩,⟨⟨(R u14 Z653 14),(R (R Z7704 u64 64) u128 128),(R u14 Z653 14),(R u14 Z653 14)⟩,(R Z1975 u101 101),Z3575,Z5554⟩,⟨Z935,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z4154 u86 86),Z6737⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z7058,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1404,(R u53 Z2732 53),(R (R Z5093 u86 86) u91 91)⟩,⟨⟨(R u68 Z372 68),Z7400,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R (R Z1706 u101 101) u105 105) u113 113),(R (R Z3074 u58 58) u64 64),(R (R (R Z5325 u90 90) u91 91) u126 126)⟩,⟨⟨(R u14 Z669 14),(R (R Z7786 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,Z2047,Z3718,Z5673⟩,⟨(R u68 Z1004 68),(R u109 Z2428 109),(R (R Z4254 u90 90) u91 91),(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z7142,(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1498 u89 89) u125 125),(R u117 Z2782 117),(R (R Z5162 u86 86) u124 124)⟩,⟨⟨(R u15 Z499 15),(R (R Z7485 u64 64) u128 128),(R u15 Z499 15),(R u15 Z499 15)⟩,(R u4 Z1828 4),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5417 u90 90) u126 126)⟩,⟨⟨(R u15 Z714 15),(R (R Z7841 u64 64) u128 128),(R u15 Z714 15),(R u15 Z714 15)⟩,(R u106 Z2180 106),Z3826,(R Z5800 u126 126)⟩,⟨Z1097,(R Z2475 u64 64),(R Z4342 u91 91),Z6852⟩⟩,⟨⟨⟨(R u65 Z202 65),Z7205,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1566,(R u117 Z2847 117),(R Z5189 u86 86)⟩,⟨⟨(R u68 Z574 68),Z7576,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1937,Z3430,(R (R Z5492 u91 91) u126 126)⟩,⟨(R u15 Z731 15),(R (R Z2238 u105 105) u123 123),Z3877,(R Z5852 u126 126)⟩,⟨Z1165,(R u57 (R u53 Z2518 53) 57),(R Z4506 u126 126),Z6902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7005,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1310 u58 58),Z2680,(R (R Z5058 u86 86) u91 91)⟩,⟨⟨(R u4 Z341 4),(R (R Z7306 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u96 Z1644 96),(R u57 Z3000 57),(R Z5256 u126 126)⟩,⟨⟨(R u14 Z657 14),Z7738,(R u14 Z657 14),(R u14 Z657 14)⟩,(R u103 Z2012 103),Z3595,Z5568⟩,⟨(R Z968 u91 91),Z2362,(R Z4170 u86 86),(R (R Z6747 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z7072,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1450,(R u117 Z2741 117),(R (R Z5098 u86 86) u91 91)⟩,⟨⟨(R u68 Z379 68),(R (R Z7443 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u106 Z1743 106),(R u57 (R u53 Z3123 53) 57),(R (R Z5338 u90 90) u126 126)⟩,⟨⟨(R u14 Z675 14),(R (R Z7796 u64 64) u128 128),(R u14 Z675 14),(R u14 Z675 14)⟩,(R u103 Z2066 103),Z3729,(R Z5678 u126 126)⟩,⟨(R u68 Z1015 68),(R u109 Z2439 109),(R Z4286 u90 90),Z6802⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z7166 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u14 Z1506 14),(R u53 Z2810 53),(R Z5174 u86 86)⟩,⟨⟨(R Z543 u91 91),Z7501,(R Z543 u91 91),(R Z543 u91 91)⟩,(R u4 Z1838 4),Z3331,(R Z5445 u91 91)⟩,⟨⟨(R u15 Z718 15),(R (R Z7850 u64 64) u128 128),(R u15 Z718 15),(R u15 Z718 15)⟩,Z2189,Z3841,(R (R Z5814 u124 124) u126 126)⟩,⟨Z1102,Z2484,(R Z4354 u91 91),(R (R Z6862 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z7238,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u15 Z1570 15),(R Z2880 u64 64),(R Z5207 u90 90)⟩,⟨⟨(R u68 Z583 68),(R (R Z7587 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1949,Z3460,(R (R (R Z5496 u91 91) u114 114) u124 124)⟩,⟨(R u15 Z765 15),Z2247,Z3881,Z5865⟩,⟨Z1182,(R Z2585 u58 58),(R Z4663 u124 124),Z6914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7030 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1358,(R (R Z2716 u114 114) u124 124),(R (R Z5079 u86 86) u90 90)⟩,⟨⟨(R u4 Z351 4),(R (R Z7361 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R u96 Z1655 96) u128 128),(R u57 Z3010 57),(R Z5295 u124 124)⟩,⟨⟨(R u14 Z661 14),(R (R Z7753 u64 64) u128 128),(R u14 Z661 14),(R u14 Z661 14)⟩,(R u103 (R Z2025 u101 101) 103),Z3641,Z5577⟩,⟨(R u4 Z982 4),(R u109 (R u106 Z2375 106) 109),(R Z4186 u86 86),(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z7084,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1472,(R u53 Z2754 53),(R Z5108 u86 86)⟩,⟨⟨(R u65 Z418 65),(R (R Z7460 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1788 u39 39),(R Z3182 u64 64),(R (R Z5388 u90 90) u126 126)⟩,⟨⟨(R u15 Z706 15),(R (R Z7814 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,Z2076,Z3762,(R Z5691 u126 126)⟩,⟨(R u53 Z1038 53),Z2455,(R Z4298 u90 90),(R (R Z6828 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z7173,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u14 Z1510 14),(R u117 Z2833 117),(R (R Z5179 u86 86) u114 114)⟩,⟨⟨(R u4 Z548 4),Z7520,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1854 68),Z3353,(R Z5453 u91 91)⟩,⟨(R u15 Z722 15),Z2207,Z3861,(R Z5842 u114 114)⟩,⟨Z1135,Z2491,(R Z4366 u91 91),(R (R Z6880 u64 64) u128 128)⟩⟩,⟨⟨⟨Z244,(R (R Z7256 u64 64) u128 128),Z244,Z244⟩,(R u96 Z1581 96),Z2897,(R (R Z5216 u91 91) u114 114)⟩,⟨⟨(R u68 Z590 68),Z7633,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1963,Z3527,(R (R Z5503 u91 91) u124 124)⟩,⟨(R u65 Z849 65),(R Z2265 u42 42),Z3885,(R (R Z5872 u124 124) u126 126)⟩,⟨(R Z1208 u32 32),Z2639,(R (R Z4682 u114 114) u124 124),(R (R Z6931 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7038,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1394,(R u53 Z2725 53),(R (R (R Z5086 u86 86) u90 90) u126 126)⟩,⟨⟨(R u68 Z365 68),(R (R Z7391 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1659,(R u57 Z3014 57),(R Z5308 u126 126)⟩,⟨⟨(R u14 Z665 14),(R (R Z7762 u64 64) u128 128),(R u14 Z665 14),(R u14 Z665 14)⟩,Z2030,Z3651,(R Z5581 u124 124)⟩,⟨(R u4 Z989 4),Z2407,Z4226,Z6779⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7127 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1487,(R u53 Z2760 53),(R Z5129 u86 86)⟩,⟨⟨(R Z464 u42 42),(R (R Z7473 u64 64) u128 128),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1815,(R Z3234 u64 64),(R (R Z5401 u90 90) u126 126)⟩,⟨⟨(R u15 Z710 15),(R (R Z7829 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,(R u106 Z2175 106),Z3780,Z5704⟩,⟨Z1087,Z2465,(R Z4310 u90 90),Z6844⟩⟩,⟨⟨⟨(R u68 Z172 68),Z7198,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u14 Z1520 14),(R u117 Z2843 117),(R Z5183 u86 86)⟩,⟨⟨(R u4 Z560 4),(R (R Z7556 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1864 68),Z3382,(R (R Z5478 u91 91) u124 124)⟩,⟨(R u15 Z726 15),Z2224,Z3873,(R Z5848 u126 126)⟩,⟨Z1156,(R Z2503 u128 128),Z4486,Z6892⟩⟩,⟨⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z7277 u64 64) u128 128),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,(R (R Z1605 u79 79) u91 91),(R Z2909 u128 128),Z5226⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z7677 u64 64) u128 128),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,Z1970,Z3547,(R (R Z5508 u91 91) u126 126)⟩,⟨(R (R Z911 u86 86) u90 90),(R u106 Z2281 106),(R (R Z4126 u86 86) u90 90),Z6722⟩,⟨(R Z1231 u86 86),(R (R Z2661 u113 113) u123 123),(R Z4692 u114 114),(R (R Z6945 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6991 u64 64) u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1300,Z2674,(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u4 Z335 4),(R (R Z7292 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u96 Z1638 96),(R u57 Z2927 57),(R Z5233 u126 126)⟩,⟨⟨(R u14 Z654 14),(R (R Z7729 u64 64) u128 128),(R u14 Z654 14),(R u14 Z654 14)⟩,(R u103 Z2008 103),Z3589,Z5555⟩,⟨Z956,(R (R u109 (R (R Z2346 u101 101) u105 105) 109) u125 125),(R Z4155 u86 86),Z6738⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z7064,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1409,(R u53 Z2735 53),(R (R Z5095 u86 86) u91 91)⟩,⟨⟨(R u68 Z373 68),(R (R Z7422 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1712,(R (R Z3075 u58 58) u64 64),(R (R Z5326 u90 90) u91 91)⟩,⟨⟨(R u14 Z670 14),(R (R Z7790 u64 64) u128 128),(R u14 Z670 14),(R u14 Z670 14)⟩,(R Z2052 u39 39),Z3719,Z5675⟩,⟨(R u68 Z1006 68),(R u109 (R u103 Z2429 103) 109),(R Z4258 u90 90),Z6795⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7144 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1499 u89 89) u125 125),(R (R (R Z2805 u86 86) u114 114) u126 126),(R (R Z5163 u86 86) u126 126)⟩,⟨⟨(R u15 Z512 15),(R (R Z7487 u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,(R u4 Z1831 4),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z5425 u91 91) u114 114)⟩,⟨⟨(R u15 Z715 15),(R (R Z7845 u64 64) u128 128),(R u15 Z715 15),(R u15 Z715 15)⟩,(R u122 (R u106 Z2181 106) 122),Z3829,(R Z5811 u124 124)⟩,⟨Z1098,(R Z2477 u64 64),(R (R Z4346 u91 91) u114 114),Z6853⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7226 u64 64) u128 128),(R u65 Z206 65),(R u65 Z206 65)⟩,(R u15 Z1567 15),(R u117 (R u103 Z2848 103) 117),(R (R Z5192 u86 86) u126 126)⟩,⟨⟨(R u68 Z577 68),(R (R Z7577 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1939,Z3452,(R Z5493 u91 91)⟩,⟨Z758,(R (R Z2239 u105 105) u123 123),Z3878,(R (R Z5862 u114 114) u126 126)⟩,⟨Z1177,Z2576,Z4510,Z6908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7008 u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1346,Z2681,(R (R Z5067 u86 86) u114 114)⟩,⟨⟨(R u4 Z345 4),(R (R Z7342 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u96 Z1646 96),(R u57 Z3001 57),Z5257⟩,⟨⟨(R u14 Z658 14),(R (R Z7740 u64 64) u128 128),(R u14 Z658 14),(R u14 Z658 14)⟩,(R u103 Z2021 103),Z3596,(R Z5569 u124 124)⟩,⟨(R u4 Z976 4),(R u14 Z2363 14),(R Z4174 u86 86),Z6749⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z7073,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1469,(R u117 Z2745 117),(R (R (R Z5099 u86 86) u91 91) u124 124)⟩,⟨⟨(R u1 Z389 1),Z7449,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1761 u114 114),(R (R Z3179 u58 58) u64 64),(R Z5339 u90 90)⟩,⟨⟨(R u14 Z676 14),(R (R Z7802 u64 64) u128 128),(R u14 Z676 14),(R u14 Z676 14)⟩,Z2070,Z3756,Z5679⟩,⟨(R u68 Z1016 68),(R u109 (R u103 Z2441 103) 109),(R (R Z4290 u90 90) u114 114),Z6803⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7169 u64 64) u128 128),(R u68 Z165 68),(R u68 Z165 68)⟩,Z1507,(R u53 Z2817 53),(R (R Z5175 u86 86) u124 124)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z7510,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u68 Z1848 68),Z3337,(R (R Z5448 u91 91) u114 114)⟩,⟨⟨(R u15 Z719 15),(R (R Z7851 u64 64) u128 128),(R u15 Z719 15),(R u15 Z719 15)⟩,Z2194,Z3854,(R Z5815 u124 124)⟩,⟨Z1129,Z2485,(R Z4355 u91 91),(R (R Z6868 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z7247 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,Z1571,(R Z2881 u64 64),(R Z5208 u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R Z7596 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1950,Z3462,(R (R (R Z5497 u91 91) u114 114) u126 126)⟩,⟨(R u15 Z767 15),Z2248,Z3882,(R (R Z5869 u124 124) u126 126)⟩,⟨Z1186,Z2613,(R Z4665 u126 126),(R (R Z6916 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7033 u64 64) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1363,(R Z2717 u124 124),(R (R Z5081 u86 86) u90 90)⟩,⟨⟨(R u4 Z352 4),(R (R Z7369 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R u96 Z1656 96) u128 128),(R u57 Z3011 57),(R Z5296 u126 126)⟩,⟨⟨(R u14 Z662 14),Z7755,(R u14 Z662 14),(R u14 Z662 14)⟩,(R u103 (R Z2026 u101 101) 103),Z3642,(R Z5578 u124 124)⟩,⟨(R u4 Z984 4),(R u109 Z2376 109),(R Z4190 u90 90),Z6768⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7094 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1473,(R u53 Z2755 53),(R Z5110 u86 86)⟩,⟨⟨(R u65 Z424 65),Z7462,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1789,Z3211,(R (R Z5397 u90 90) u114 114)⟩,⟨⟨(R u15 Z707 15),(R (R Z7816 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,Z2082,Z3763,Z5692⟩,⟨(R u117 Z1064 117),Z2459,(R (R Z4302 u90 90) u124 124),Z6829⟩⟩,⟨⟨⟨(R u68 Z169 68),Z7179,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u14 Z1517 14),(R u117 Z2834 117),(R (R (R Z5180 u86 86) u114 114) u124 124)⟩,⟨⟨(R u4 Z554 4),(R (R Z7521 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1857 68),Z3355,(R Z5474 u91 91)⟩,⟨(R u15 Z723 15),Z2212,Z3862,Z5843⟩,⟨Z1137,Z2493,Z4401,(R (R Z6882 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u14 Z248 14),Z7261,(R u14 Z248 14),(R u14 Z248 14)⟩,(R u96 Z1583 96),Z2898,(R (R Z5220 u91 91) u126 126)⟩,⟨⟨(R u68 Z592 68),Z7641,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1964,Z3531,(R (R Z5504 u91 91) u126 126)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2266 u42 42),Z3886,(R (R Z6669 u64 64) u128 128)⟩,⟨(R u96 Z1217 96),Z2645,(R (R Z4683 u114 114) u124 124),Z6937⟩⟩⟩,⟨⟨⟨⟨Z35,Z7044,Z35,Z35⟩,Z1396,(R u53 Z2726 53),(R (R Z5087 u86 86) u90 90)⟩,⟨⟨(R u68 Z366 68),(R (R Z7394 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u1 Z1663 1),(R u57 Z3015 57),(R Z5312 u126 126)⟩,⟨⟨(R u14 Z666 14),(R (R Z7765 u64 64) u128 128),(R u14 Z666 14),(R u14 Z666 14)⟩,Z2041,Z3675,(R Z5582 u126 126)⟩,⟨(R u4 Z990 4),(R u15 Z2408 15),(R Z4230 u114 114),Z6783⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z7133,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1495 u89 89) u125 125),(R u53 Z2761 53),(R Z5134 u86 86)⟩,⟨⟨(R u106 Z470 106),Z7474,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u4 Z1822 4),(R Z3235 u64 64),(R (R Z5412 u90 90) u124 124)⟩,⟨⟨(R u15 Z711 15),(R (R Z7831 u64 64) u128 128),(R u15 Z711 15),(R u15 Z711 15)⟩,(R u122 (R u106 Z2176 106) 122),Z3789,(R Z5707 u126 126)⟩,⟨Z1088,Z2467,(R Z4314 u91 91),Z6845⟩⟩,⟨⟨⟨(R u68 Z173 68),Z7199,(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R (R (R Z1551 u78 78) u86 86) u90 90) u126 126),(R u117 (R u103 Z2844 103) 117),(R (R Z5185 u86 86) u126 126)⟩,⟨⟨(R u4 Z561 4),(R (R Z7563 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1924,Z3413,(R (R Z5488 u91 91) u114 114)⟩,⟨(R u15 Z728 15),Z2233,Z3874,Z5849⟩,⟨Z1158,(R Z2504 u128 128),(R Z4490 u114 114),Z6897⟩⟩,⟨⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z7282 u64 64) u128 128),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,(R u96 Z1633 96),(R Z2910 u128 128),Z5228⟩,⟨⟨(R u109 Z644 109),(R (R Z7684 u64 64) u128 128),(R u109 Z644 109),(R u109 Z644 109)⟩,(R Z1971 u101 101),Z3550,Z5523⟩,⟨(R (R Z913 u86 86) u114 114),(R Z2293 u124 124),(R (R Z4130 u86 86) u91 91),Z6727⟩,⟨(R u57 Z1239 57),(R (R Z2665 u113 113) u123 123),(R Z4702 u126 126),(R (R Z6958 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6992,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1302,Z2675,(R Z4726 u124 124)⟩,⟨⟨(R u4 Z339 4),Z7298,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u96 Z1640 96),(R u57 Z2928 57),Z5234⟩,⟨⟨(R u14 Z655 14),(R (R Z7731 u64 64) u128 128),(R u14 Z655 14),(R u14 Z655 14)⟩,(R u103 Z2010 103),Z3591,(R Z5556 u124 124)⟩,⟨(R Z964 u91 91),(R (R u109 (R (R Z2347 u101 101) u105 105) 109) u125 125),(R Z4162 u86 86),Z6739⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7067 u64 64) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),(R u53 Z2736 53),(R (R (R Z5096 u86 86) u91 91) u114 114)⟩,⟨⟨(R u68 Z377 68),(R (R Z7433 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1724,(R u57 (R u53 Z3110 53) 57),(R Z5333 u90 90)⟩,⟨⟨(R u14 Z671 14),(R (R Z7793 u64 64) u128 128),(R u14 Z671 14),(R u14 Z671 14)⟩,(R Z2055 u39 39),Z3725,Z5676⟩,⟨(R u68 Z1008 68),(R u109 Z2430 109),(R Z4266 u90 90),Z6796⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z7157 u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,Z1500,(R u53 Z2807 53),(R Z5164 u86 86)⟩,⟨⟨Z517,(R (R Z7488 u64 64) u128 128),Z517,Z517⟩,(R u4 Z1833 4),(R (R Z3261 u125 125) u128 128),(R (R Z5429 u91 91) u126 126)⟩,⟨⟨(R u15 Z716 15),(R (R Z7847 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u122 (R u106 Z2182 106) 122),Z3830,(R Z5812 u126 126)⟩,⟨Z1100,(R Z2478 u64 64),(R Z4350 u91 91),(R (R Z6855 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z7228,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1568,Z2859,(R (R Z5193 u90 90) u91 91)⟩,⟨⟨(R u68 Z580 68),Z7578,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1942,Z3454,(R (R Z5494 u91 91) u114 114)⟩,⟨(R u15 (R u14 Z760 14) 15),(R (R Z2241 u105 105) u123 123),Z3879,(R Z5863 u124 124)⟩,⟨Z1178,(R Z2581 u58 58),(R Z4650 u114 114),Z6910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7015 u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1347,(R (R Z2713 u114 114) u124 124),(R Z5072 u86 86)⟩,⟨⟨(R u4 Z346 4),Z7343,(R u4 Z346 4),(R u4 Z346 4)⟩,(R u96 Z1649 96),(R u57 Z3002 57),Z5278⟩,⟨⟨(R u14 Z659 14),(R (R Z7747 u64 64) u128 128),(R u14 Z659 14),(R u14 Z659 14)⟩,(R u103 Z2023 103),Z3613,(R Z5570 u126 126)⟩,⟨(R u4 Z978 4),(R u14 Z2364 14),(R (R Z4178 u86 86) u124 124),Z6754⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z7078,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1470,(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),(R (R (R Z5100 u86 86) u91 91) u126 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z7452 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1765,(R (R Z3180 u58 58) u64 64),(R Z5354 u90 90)⟩,⟨⟨(R u14 Z677 14),(R (R Z7807 u64 64) u128 128),(R u14 Z677 14),(R u14 Z677 14)⟩,Z2071,Z3758,Z5689⟩,⟨(R u53 Z1027 53),(R u103 Z2444 103),(R (R Z4291 u90 90) u114 114),(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7171 u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u14 Z1508 14),(R u53 Z2819 53),(R (R Z5176 u86 86) u126 126)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z7511 u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u68 Z1851 68),Z3341,(R Z5450 u91 91)⟩,⟨⟨(R u15 Z720 15),(R (R Z7852 u64 64) u128 128),(R u15 Z720 15),(R u15 Z720 15)⟩,Z2196,Z3859,(R Z5816 u126 126)⟩,⟨Z1131,Z2487,(R (R Z4358 u91 91) u124 124),(R (R Z6873 u64 64) u128 128)⟩⟩,⟨⟨⟨Z228,Z7248,Z228,Z228⟩,(R u15 Z1572 15),(R Z2883 u64 64),(R Z5210 u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R Z7604 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1961,Z3465,(R (R Z5498 u91 91) u114 114)⟩,⟨(R (R Z806 u78 78) u79 79),(R Z2263 u42 42),Z3883,(R Z5870 u124 124)⟩,⟨Z1205,Z2634,(R Z4667 u126 126),Z6917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7035 u64 64) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1364,(R (R Z2718 u114 114) u124 124),(R (R (R Z5082 u86 86) u90 90) u114 114)⟩,⟨⟨(R u4 Z353 4),(R (R Z7382 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R u96 Z1657 96) u128 128),(R u57 Z3012 57),Z5297⟩,⟨⟨(R u14 Z663 14),(R (R Z7758 u64 64) u128 128),(R u14 Z663 14),(R u14 Z663 14)⟩,(R u103 (R Z2027 u101 101) 103),Z3644,(R Z5579 u126 126)⟩,⟨(R u4 Z986 4),(R u109 (R u106 Z2379 106) 109),(R Z4194 u91 91),Z6775⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1476,(R u53 Z2757 53),(R (R Z5113 u86 86) u126 126)⟩,⟨⟨Z440,Z7463,Z440,Z440⟩,(R u103 Z1796 103),(R Z3232 u64 64),(R Z5399 u90 90)⟩,⟨⟨(R u15 Z708 15),Z7823,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u57 Z2097 57),Z3776,(R Z5702 u124 124)⟩,⟨(R u117 Z1067 117),Z2461,(R (R Z4303 u90 90) u124 124),Z6830⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z7187 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1518,(R u117 (R u103 Z2835 103) 117),(R (R (R Z5181 u86 86) u114 114) u126 126)⟩,⟨⟨(R u4 Z555 4),(R (R Z7530 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1860 68),Z3357,(R (R Z5475 u91 91) u114 114)⟩,⟨(R u15 Z724 15),Z2214,Z3866,(R Z5844 u124 124)⟩,⟨Z1146,Z2495,Z4403,(R (R Z6883 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z275 u78 78) u86 86),Z7262,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,(R u96 Z1588 96),Z2901,(R Z5221 u91 91)⟩,⟨⟨Z595,(R (R Z7651 u64 64) u128 128),Z595,Z595⟩,Z1965,Z3534,(R Z5505 u91 91)⟩,⟨Z864,(R u106 Z2269 106),Z3907,Z6713⟩,⟨(R u96 Z1226 96),Z2649,(R (R Z4686 u114 114) u126 126),Z6942⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7052 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1398,(R u53 Z2728 53),(R (R Z5088 u86 86) u91 91)⟩,⟨⟨(R u68 Z367 68),(R (R Z7396 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u1 Z1668 1),Z3072,(R (R (R Z5321 u90 90) u91 91) u114 114)⟩,⟨⟨(R u14 Z667 14),(R (R Z7767 u64 64) u128 128),(R u14 Z667 14),(R u14 Z667 14)⟩,Z2044,Z3691,Z5583⟩,⟨(R u68 Z999 68),(R u15 Z2411 15),Z4238,Z6784⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z7136 u64 64) u128 128),(R u4 Z156 4),(R u4 Z156 4)⟩,(R (R Z1496 u89 89) u125 125),(R u53 Z2762 53),(R Z5158 u86 86)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z7478 u64 64) u128 128),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u4 Z1825 4),Z3237,(R (R Z5413 u90 90) u126 126)⟩,⟨⟨(R u15 Z712 15),(R (R Z7836 u64 64) u128 128),(R u15 Z712 15),(R u15 Z712 15)⟩,(R u122 (R u106 Z2178 106) 122),Z3806,Z5798⟩,⟨Z1090,Z2469,(R Z4322 u91 91),(R (R Z6847 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z7201 u64 64) u128 128),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1553,(R u117 Z2845 117),(R (R Z5187 u86 86) u124 124)⟩,⟨⟨(R u4 Z564 4),(R (R Z7566 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1931,Z3422,(R Z5490 u91 91)⟩,⟨(R u15 Z729 15),(R (R Z2236 u105 105) u123 123),Z3875,(R (R Z5850 u124 124) u126 126)⟩,⟨Z1161,(R Z2506 u128 128),(R Z4502 u124 124),(R (R Z6900 u64 64) u128 128)⟩⟩,⟨⟨⟨Z281,(R (R Z7286 u64 64) u128 128),Z281,Z281⟩,(R u96 Z1634 96),(R Z2911 u128 128),(R Z5229 u114 114)⟩,⟨⟨(R u109 Z645 109),(R (R Z7686 u64 64) u128 128),(R u109 Z645 109),(R u109 Z645 109)⟩,(R Z1973 u101 101),Z3566,Z5527⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R u109 Z2325 109),(R Z4134 u86 86),Z6733⟩,⟨(R u57 Z1242 57),Z2666,Z4717,(R (R Z6970 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7000 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1305,Z2677,(R Z4730 u126 126)⟩,⟨⟨(R u4 Z340 4),Z7304,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u96 Z1643 96),(R (R u57 Z2929 57) u58 58),Z5251⟩,⟨⟨(R u14 Z656 14),(R (R Z7732 u64 64) u128 128),(R u14 Z656 14),(R u14 Z656 14)⟩,(R u103 Z2011 103),Z3594,Z5567⟩,⟨(R Z967 u91 91),Z2348,(R (R Z4166 u86 86) u114 114),Z6744⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z7071,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1447,(R u117 Z2737 117),(R (R Z5097 u86 86) u91 91)⟩,⟨⟨(R u68 Z378 68),Z7434,(R u68 Z378 68),(R u68 Z378 68)⟩,(R Z1734 u42 42),(R u57 (R u53 Z3116 53) 57),(R Z5336 u90 90)⟩,⟨⟨(R u14 Z672 14),(R (R Z7795 u64 64) u128 128),(R u14 Z672 14),(R u14 Z672 14)⟩,(R u103 Z2059 103),Z3726,(R Z5677 u124 124)⟩,⟨(R u68 Z1013 68),(R u109 (R u103 Z2438 103) 109),(R Z4278 u90 90),Z6801⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7162 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1505,(R u53 Z2808 53),(R (R Z5172 u86 86) u114 114)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z7491,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u4 Z1836 4),(R (R Z3263 u123 123) u125 125),(R Z5430 u91 91)⟩,⟨⟨(R u15 Z717 15),(R (R Z7848 u64 64) u128 128),(R u15 Z717 15),(R u15 Z717 15)⟩,(R u106 (R Z2184 u105 105) 106),Z3837,Z5813⟩,⟨Z1101,(R Z2480 u64 64),(R Z4353 u91 91),Z6858⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z7237 u64 64) u128 128),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u15 Z1569 15),Z2878,(R Z5194 u90 90)⟩,⟨⟨(R u68 Z581 68),Z7586,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1948,Z3456,(R (R Z5495 u91 91) u114 114)⟩,⟨(R u15 (R u14 Z762 14) 15),Z2242,Z3880,(R Z5864 u126 126)⟩,⟨Z1179,(R Z2582 u58 58),(R Z4661 u124 124),Z6913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7021 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1349,(R (R Z2714 u114 114) u124 124),(R (R Z5074 u86 86) u90 90)⟩,⟨⟨(R u4 Z347 4),(R (R Z7352 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R u96 Z1654 96) u128 128),(R u57 Z3003 57),Z5294⟩,⟨⟨(R u14 Z660 14),Z7750,(R u14 Z660 14),(R u14 Z660 14)⟩,(R u103 (R Z2024 u101 101) 103),Z3620,(R Z5572 u114 114)⟩,⟨(R u4 Z980 4),(R u14 Z2368 14),(R (R Z4182 u86 86) u126 126),Z6755⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1471,Z2753,(R (R Z5101 u86 86) u91 91)⟩,⟨⟨(R u65 Z415 65),Z7457,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1787 u39 39),(R (R Z3181 u58 58) u64 64),(R Z5359 u90 90)⟩,⟨⟨(R u14 Z678 14),(R (R Z7811 u64 64) u128 128),(R u14 Z678 14),(R u14 Z678 14)⟩,Z2073,Z3759,(R Z5690 u124 124)⟩,⟨(R u53 Z1032 53),Z2454,(R Z4294 u90 90),Z6808⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7172 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1509,(R u53 Z2821 53),(R (R Z5178 u86 86) u114 114)⟩,⟨⟨Z546,Z7512,Z546,Z546⟩,(R u68 Z1853 68),Z3351,(R (R Z5452 u91 91) u126 126)⟩,⟨(R u15 Z721 15),Z2198,Z3860,(R (R Z5840 u114 114) u124 124)⟩,⟨Z1134,Z2489,(R (R Z4362 u91 91) u126 126),(R (R Z6877 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u14 Z243 14),Z7253,(R u14 Z243 14),(R u14 Z243 14)⟩,(R u15 Z1573 15),Z2895,(R Z5215 u91 91)⟩,⟨⟨(R u68 Z589 68),(R (R Z7629 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1962,Z3467,(R Z5499 u91 91)⟩,⟨(R u65 Z840 65),(R Z2264 u42 42),Z3884,(R Z5871 u126 126)⟩,⟨(R Z1207 u32 32),Z2635,Z4670,Z6923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7036 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1367,(R u53 Z2721 53),(R (R Z5084 u86 86) u90 90)⟩,⟨⟨(R u68 Z361 68),(R (R Z7387 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R u96 Z1658 96) u128 128),(R u57 Z3013 57),(R Z5307 u124 124)⟩,⟨⟨(R u14 Z664 14),Z7759,(R u14 Z664 14),(R u14 Z664 14)⟩,(R u103 (R Z2029 u101 101) 103),Z3647,Z5580⟩,⟨(R u4 Z987 4),Z2401,Z4206,(R (R Z6778 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z7118,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1481,(R u53 Z2758 53),(R Z5114 u86 86)⟩,⟨⟨(R u14 Z452 14),(R (R Z7467 u64 64) u128 128),(R u14 Z452 14),(R u14 Z452 14)⟩,(R u103 Z1808 103),(R Z3233 u64 64),(R (R Z5400 u90 90) u124 124)⟩,⟨⟨(R u15 Z709 15),(R (R Z7826 u64 64) u128 128),(R u15 Z709 15),(R u15 Z709 15)⟩,(R u122 (R u106 Z2174 106) 122),Z3778,(R Z5703 u126 126)⟩,⟨(R u117 Z1069 117),Z2463,(R (R Z4306 u90 90) u126 126),(R (R Z6838 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z7193,(R u68 Z171 68),(R u68 Z171 68)⟩,(R u14 Z1519 14),(R u117 Z2836 117),(R (R Z5182 u86 86) u114 114)⟩,⟨⟨(R u4 Z557 4),(R (R Z7538 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1862 68),Z3359,(R Z5477 u91 91)⟩,⟨(R u15 Z725 15),Z2222,Z3868,(R Z5847 u124 124)⟩,⟨Z1151,Z2498,(R Z4414 u126 126),Z6886⟩⟩,⟨⟨⟨(R Z277 u86 86),(R (R Z7264 u64 64) u128 128),(R Z277 u86 86),(R Z277 u86 86)⟩,Z1594,(R Z2907 u128 128),Z5223⟩,⟨⟨Z599,(R (R Z7659 u64 64) u128 128),Z599,Z599⟩,Z1969,Z3540,(R (R (R Z5506 u91 91) u124 124) u126 126)⟩,⟨Z882,(R u106 Z2279 106),(R Z4122 u86 86),Z6716⟩,⟨(R u96 Z1228 96),(R (R Z2660 u113 113) u123 123),(R Z4690 u114 114),Z6943⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z7057,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1403,(R u53 Z2729 53),(R (R Z5090 u86 86) u91 91)⟩,⟨⟨(R u68 Z371 68),(R (R Z7397 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u65 Z1689 65),(R (R Z3073 u58 58) u64 64),(R (R Z5323 u90 90) u91 91)⟩,⟨⟨(R u14 Z668 14),(R (R Z7768 u64 64) u128 128),(R u14 Z668 14),(R u14 Z668 14)⟩,Z2045,Z3692,(R Z5586 u126 126)⟩,⟨(R u68 Z1002 68),(R u15 Z2420 15),Z4250,Z6789⟩⟩,⟨⟨⟨(R u4 Z158 4),Z7141,(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1497 u125 125),(R u53 Z2763 53),(R (R Z5159 u86 86) u114 114)⟩,⟨⟨Z493,(R (R Z7482 u64 64) u128 128),Z493,Z493⟩,(R u4 Z1827 4),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5414 u90 90)⟩,⟨⟨(R u15 Z713 15),(R (R Z7839 u64 64) u128 128),(R u15 Z713 15),(R u15 Z713 15)⟩,(R u122 (R u106 Z2179 106) 122),Z3823,(R Z5799 u124 124)⟩,⟨Z1093,Z2472,(R Z4334 u91 91),Z6851⟩⟩,⟨⟨⟨(R u1 Z176 1),Z7204,(R u1 Z176 1),(R u1 Z176 1)⟩,(R u15 Z1565 15),(R u117 (R u103 Z2846 103) 117),(R (R Z5188 u86 86) u126 126)⟩,⟨⟨(R u4 Z566 4),Z7567,(R u4 Z566 4),(R u4 Z566 4)⟩,Z1935,Z3427,(R (R Z5491 u91 91) u124 124)⟩,⟨(R u15 Z730 15),(R Z2237 u105 105),Z3876,(R Z5851 u124 124)⟩,⟨Z1163,(R u57 (R u53 Z2512 53) 57),(R Z4505 u126 126),Z6901⟩⟩,⟨⟨⟨(R Z304 u39 39),(R (R Z7289 u64 64) u128 128),(R Z304 u39 39),(R Z304 u39 39)⟩,(R u96 Z1635 96),(R u57 Z2920 57),Z5231⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z7696 u64 64) u128 128),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R Z1974 u101 101),Z3568,Z5528⟩,⟨Z917,(R (R u109 (R (R Z2342 u101 101) u105 105) 109) u125 125),(R Z4142 u86 86),Z6734⟩,⟨(R u57 Z1245 57),Z2668,Z4718,(R (R Z6981 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13755 ok13755)
