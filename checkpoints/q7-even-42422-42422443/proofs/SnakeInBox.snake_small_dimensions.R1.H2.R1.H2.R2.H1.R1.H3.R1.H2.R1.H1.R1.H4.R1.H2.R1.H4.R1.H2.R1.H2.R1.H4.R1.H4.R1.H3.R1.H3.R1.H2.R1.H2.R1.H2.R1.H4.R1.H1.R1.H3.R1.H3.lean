import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s29515 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 8486322021408760414342) (lf 9298185932829023305780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 963880284776317062) (lf 1022435874480783408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676941) (lf 999900283083882528) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 1035926879402246196) (lf 9597722763) (lf 9597722763)) (node (lf 11142049619144025096206) (lf 1026932871938031692) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 62127843434573) (lf 855771899526119436) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 1044957171689521208) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 14630469639) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 9298194958719975735382) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272265) (lf 999895883829346318) (lf 15101272265) (lf 15101272265)) (lf 9408965512754617893054)) (node (node (lf 846764701211852940) (lf 8043699246124900122670) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548349) (lf 1022435872601735188) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798918) (lf 8560009908611962896406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408183))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1008906378532208694) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 1022435875286089788) (lf 13490512069) (lf 13490512069)) (node (lf 17114734831) (lf 7969885240535582031904) (lf 17114734831) (lf 17114734831))) (node (node (lf 13758472331) (lf 1035927978913873974) (lf 13758472331) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 9298185946023162839116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 7674674273965792755724) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798647) (lf 122060287754328) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 16912539772) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 9298240003512342544486) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8389353549) (lf 7969930266636251168782) (lf 8389353549) (lf 8389353549)) (lf 3383707)) (node (node (lf 270353) (lf 9371954891426951331886) (lf 270353) (lf 270353)) (node (lf 140200551866543) (lf 138003608682518) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282160193960348811304) (lf 936853186164686870) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473729))) (node (node (node (lf 122887) (lf 819750798753185838) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 8855464076158700388406) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 1022435875957178438) (lf 14698520779) (lf 14698520779)) (node (lf 16175177961) (lf 7674638259462424887334) (lf 16175177961) (lf 16175177961))) (node (node (lf 1140973581) (lf 1135009369605242938) (lf 1140973581) (lf 1140973581)) (node (lf 1080961229026295952) (lf 1135039055815114830) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587207) (lf 855765302590472206) (lf 48934106587207) (lf 48934106587207)) (lf 2007273)) (node (node (lf 5973155865) (lf 1080987064931844192) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 1022431474018287628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401054597152) (lf 6936696429023057936404) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195157)) (node (node (lf 8338730055520019054755) (lf 112162266251316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441184869865881632) (lf 1022425977802244128) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 892971) (lf 855780696558796826) (lf 892971) (lf 892971)) (lf 3490127))) (node (node (node (lf 1384583) (lf 1080959577006932014) (lf 1384583) (lf 1384583)) (node (lf 15906250893) (lf 126456320278586) (lf 15906250893) (lf 15906250893)) (node (lf 130306155323589) (lf 8559928838321111941132) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 936853187909517360) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 1135019265344110668) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 6125039686479826386958) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 14698111123) (lf 1144046255673950320) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 1022431474152505358) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 999907978860085268) (lf 1859779) (lf 1859779)) (lf 3326245)) (node (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 1022413883576811558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 6789149504627947126816) (lf 1859787) (lf 1859787)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 9371981916323250487348) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575395639430) (lf 124807321944120) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941709) (lf 7969840204539308245024) (lf 1941709) (lf 1941709))) (node (node (lf 10403045515) (lf 1135006071204577332) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 123158993305676) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434513) (lf 999887087601975308) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852564533) (lf 972881985733853244) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182836929063844724740) (lf 15301640197) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 9371972930014716657754) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696388194831515674) (lf 855787292823355406) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 17114734817)) (node (node (lf 103364428988556) (lf 1008901980485697582) (lf 103364428988556) (lf 103364428988556)) (node (lf 8389107765) (lf 1022405086409916438) (lf 8389107765) (lf 8389107765)) (node (lf 128108608413863) (lf 855775198732140566) (lf 128108608413863) (lf 128108608413863)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 119858981978166) (lf 15637749925) (lf 15637749925)) (node (lf 14027399365) (lf 114361960783952) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 999913477223612448) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 1135007169977434119) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715618958) (lf 15033172046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069898653840) (lf 936853185493598220) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023639) (lf 7969930296323065118788) (lf 2023639) (lf 2023639))) (node (node (lf 963870386017198214) (lf 17046757502) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091751) (lf 1022398488668962828) (lf 105015777091751) (lf 105015777091751)) (node (lf 140202699612375) (lf 8560262105793049591822) (lf 140202699612375) (lf 140202699612375)) (lf 3260681)) (node (node (lf 15100813465) (lf 819754093462863924) (lf 15100813465) (lf 15100813465)) (node (lf 139650796044470) (lf 1022418280818081818) (lf 139650796044470) (lf 139650796044470)) (node (lf 16175145191) (lf 999906879482658838) (lf 16175145191) (lf 16175145191)) (lf 3195205))) (node (node (node (lf 1171591) (lf 918829990555516974) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 918836583800078394) (lf 12550758539) (lf 12550758539)) (node (lf 981896882577490058) (lf 124809469624400) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16175145169) (lf 1044939578295517222) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214731789) (lf 112159112151116) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 126458199326806) (lf 3557187619) (lf 3557187619)) (node (lf 12618104419007622332438) (lf 6124994650483552600078) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1908921)) (node (node (lf 14563877015) (lf 1080989263955099748) (lf 14563877015) (lf 14563877015)) (node (lf 3825655833) (lf 1022398488803180558) (lf 3825655833) (lf 3825655833)) (node (lf 15101321425) (lf 999887088138846228) (lf 15101321425) (lf 15101321425)) (lf 3326229)) (node (node (lf 10773348921001831055364) (lf 8486421107193269551156) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624713411) (lf 1044959918857977888) (lf 13624713411) (lf 13624713411)) (node (lf 811051) (lf 972881983452151834) (lf 811051) (lf 811051)) (lf 3424599))) (node (node (node (lf 1384581) (lf 1144009971924451374) (lf 1384581) (lf 1384581)) (node (lf 15906349197) (lf 8486466146488078221370) (lf 15906349197) (lf 15906349197)) (node (lf 936861435992506508) (lf 999880490532110348) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 999913478297354288) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 123154362794062) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571222) (lf 7305631307199385174030) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1720444884832141422)) (node (node (lf 120409073868947) (lf 98967723868206) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104750433446215706) (lf 1022399588717477908) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 107598678076773038304280644) (lf 855768601662275606) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 138550545711156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 1022424878693253158) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 7969741125347505913888) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 3288670245) (lf 102266795671606) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1022431476971077688) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 936853186835775520) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 837769595174993974) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221927) (lf 138552156323916) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192777) (lf 6936723446222775697420) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549861) (lf 7969930291925018607676) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 15436128358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 9298185957018279116896) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 972881982646845454) (lf 120410684874907) (lf 120410684874907)) (lf 139654890127584)) (node (node (lf 2214780943) (lf 131953073193006) (lf 2214780943) (lf 2214780943)) (node (lf 16980091067) (lf 1022418280549646358) (lf 16980091067) (lf 16980091067)) (node (lf 8781695141208057757862) (lf 999895884366217238) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440955))) (node (node (node (lf 172037) (lf 3408255) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 131953610063926) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 16846143678) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 1044957170078908448) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5301723147) (lf 12482723845) (lf 5301723147) (lf 5301723147)) (node (lf 7583703081) (lf 16912449614) (lf 7583703081) (lf 7583703081)) (node (lf 6107619411) (lf 7674728317161321299980) (lf 6107619411) (lf 6107619411)) (node (lf 17114783927) (lf 7969930297422576746566) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797335) (lf 1008926169741606917) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669463) (lf 1022407284762116108) (lf 135802102669463) (lf 135802102669463)) (node (lf 139653010940122) (lf 855766402504769556) (lf 139653010940122) (lf 139653010940122)) (lf 3244301)) (node (node (lf 2617548835) (lf 8486322028001467220020) (lf 2617548835) (lf 2617548835)) (node (lf 4094107697) (lf 1022407286104293408) (lf 4094107697) (lf 4094107697)) (node (lf 16175145189) (lf 999917874599100438) (lf 16175145189) (lf 16175145189)) (lf 3162439))) (node (node (node (lf 204817) (lf 11678031918) (lf 204817) (lf 204817)) (node (lf 12684976293) (lf 12482887738) (lf 12684976293) (lf 12684976293)) (node (lf 44535388872717) (lf 127558584352872) (lf 44535388872717) (lf 44535388872717)) (node (lf 8892402629997261095088) (lf 999913477626265638) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436088337) (lf 13691314252) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 123159932829786) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 7305586271203111387150) (lf 122610110881991) (lf 122610110881991)) (lf 1024123)) (node (node (lf 12416458905) (lf 1144039658134208519) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974313) (lf 1022407284896333838) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622460577) (lf 855780696156143636) (lf 123709622460577) (lf 123709622460577)) (lf 3326231)) (node (node (lf 125905424130211) (lf 12080234548) (lf 125905424130211) (lf 125905424130211)) (node (lf 14161633475) (lf 1022420480512458788) (lf 14161633475) (lf 14161633475)) (node (lf 1941731) (lf 1044957169676255258) (lf 1941731) (lf 1941731)) (lf 3227993))) (node (node (node (lf 1646737) (lf 98964972617780) (lf 1646737) (lf 1646737)) (node (lf 1062952877965000844) (lf 9298140900131284402234) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1062963875027648652) (lf 855766401967898636) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023651) (lf 7674692312553558081592) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 131950455947342) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593222676) (lf 138554572243056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 8560009904213916385294) (lf 1777753) (lf 1777753)) (lf 1720444884832141422)) (node (node (lf 12684894363) (lf 8043600166933097791534) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559963) (lf 1022413882368851988) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474179749) (lf 6493974572352735019030) (lf 128108474179749) (lf 128108474179749)) (lf 3440943)) (node (node (lf 96218610196643) (lf 8412697181293080428596) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630151012419) (lf 1022435873809694758) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194637) (lf 7674638256163890004000) (lf 7584194637) (lf 7584194637)) (lf 3424615)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 8265060179407863906358) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 124807321976892) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 7305793446681575456800) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 12214902838) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 8412724216084984234060) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556937) (lf 7305703363693911605260) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 122059079794758) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838921751) (lf 16107217008) (lf 5838921751) (lf 5838921751)) (node (lf 31339772698647) (lf 9372081019704308629600) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020317460381850) (lf 999906878945787918) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3416479)) (node (node (lf 157232310435854) (lf 8265123225404600696878) (lf 157232310435854) (lf 157232310435854)) (node (lf 16980091061) (lf 1022425977131155478) (lf 16980091061) (lf 16980091061)) (node (lf 62129454243941) (lf 855787293360226326) (lf 62129454243941) (lf 62129454243941)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3539327) (lf 1220741) (lf 1220741)) (node (lf 1433771) (lf 9298122883533751631926) (lf 1433771) (lf 1433771)) (node (lf 6107537483) (lf 1022435875822960708) (lf 6107537483) (lf 6107537483)) (node (lf 16175194345) (lf 122058542710820) (lf 16175194345) (lf 16175194345))) (node (node (lf 79174434898054) (lf 1008908580172857402) (lf 79174434898054) (lf 79174434898054)) (node (lf 11879702673) (lf 1026943867054456910) (lf 11879702673) (lf 11879702673)) (node (lf 14698569923) (lf 7969930265536739541004) (lf 14698569923) (lf 14698569923)) (node (lf 2023657) (lf 999917878491414608) (lf 2023657) (lf 2023657))) (node (node (lf 3825410069) (lf 1135026961187028997) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 1022420478901846028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288977) (lf 7674539170375017906196) (lf 6510288977) (lf 6510288977)) (lf 3162383)) (node (node (lf 12013838499) (lf 8264979113515059462196) (lf 12013838499) (lf 12013838499)) (node (lf 175925887434800) (lf 1022420480244023328) (lf 175925887434800) (lf 175925887434800)) (node (lf 16175145129) (lf 855771900465643546) (lf 16175145129) (lf 16175145129)) (lf 3359055))) (node (node (node (lf 598057) (lf 1026916381478387758) (lf 598057) (lf 598057)) (node (lf 11879620749) (lf 117660227125306) (lf 11879620749) (lf 11879620749)) (node (lf 100344827885064449117683724) (lf 6936615359831718608908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974947) (lf 999900284157624368) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 1026932874152804428) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 138553095848026) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 855768601125404686) (lf 135804250415255) (lf 135804250415255)) (lf 2072827)) (node (node (lf 1269787) (lf 1144040758115811430) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 124807321600014) (lf 12416639129) (lf 12416639129)) (node (lf 827491) (lf 7674674278363839266836) (lf 827491) (lf 827491)) (lf 3178789)) (node (node (lf 12148088997) (lf 1080962874132250676) (lf 12148088997) (lf 12148088997)) (node (lf 125907571876035) (lf 936838889090973732) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958115) (lf 6936714450018637217824) (lf 1958115) (lf 1958115)) (lf 3359067))) (node (node (node (lf 7379454317793767374980) (lf 12080701492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189349415) (lf 9298185936127558189114) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551566) (lf 6051252709085342334988) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056403) (lf 122058542874680) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 14362386518) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995749) (lf 9298140915524447191126) (lf 103915996995749) (lf 103915996995749)) (node (lf 1549291054346862616) (lf 7305658328797149446158) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 17114718399)) (node (node (lf 10805747853) (lf 102266258800686) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150620029082) (lf 1022424877485293588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003056068993060733092) (lf 7305631311597431685142) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309873)) (node (node (lf 127005875298467) (lf 8855446060660679245876) (lf 127005875298467) (lf 127005875298467)) (node (lf 118210990497987) (lf 124807321878576) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175177957) (lf 855785095008026656) (lf 16175177957) (lf 16175177957)) (lf 3342697))))) (node (node (node (node (node (lf 548871) (lf 3375473) (lf 548871) (lf 548871)) (node (lf 8486322024707362447494) (lf 9371972909123995729972) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035937878814244998) (lf 124809469362224) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941733) (lf 8560118000500578123808) (lf 1941733) (lf 1941733))) (node (node (lf 10403029131) (lf 1080962875541815348) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842871013457958) (lf 1135019264605536332) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 44535523155985) (lf 7231844329804901122060) (lf 44535523155985) (lf 44535523155985)) (node (lf 2007157) (lf 882809993186279484) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 9298167939321234718810) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272217) (lf 855785093800067086) (lf 15101272217) (lf 15101272217)) (lf 2089213)) (node (node (lf 87971266199692) (lf 8265060175009817395246) (lf 87971266199692) (lf 87971266199692)) (node (lf 4094124085) (lf 124809469132820) (lf 4094124085) (lf 4094124085)) (node (lf 108203214782563847118798886) (lf 6125057705276382412822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 1035927976699084854) (lf 15637749927) (lf 15637749927)) (node (lf 14027399367) (lf 1044959920737026108) (lf 14027399367) (lf 14027399367)) (node (lf 16175194287) (lf 999907979665391648) (lf 16175194287) (lf 16175194287))) (node (node (lf 13758472331) (lf 1080963975187660854) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 9298194953222417596492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898653896) (lf 855787292689137676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986667575) (lf 127558248546408) (lf 7986667575) (lf 7986667575))) (node (node (lf 819738705199775878) (lf 17046683653) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091763) (lf 9372081023002843512934) (lf 105015777091763) (lf 105015777091763)) (node (lf 8389402701) (lf 999913476015652878) (lf 8389402701) (lf 8389402701)) (lf 3178761)) (node (node (lf 794657) (lf 9298185929530488422446) (lf 794657) (lf 794657)) (node (lf 140200551833775) (lf 1044959918186889238) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282160193960214593576) (lf 972881983183716374) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506497))) (node (node (node (lf 188423) (lf 837765197128482862) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 9298194941127789690934) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 124809469542470) (lf 13758980235) (lf 13758980235)) (node (lf 16175177937) (lf 855787294433968166) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731791) (lf 1135009369739460666) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 7674512145478718750734) (lf 48934106488855) (lf 48934106488855)) (lf 2007257)) (node (node (lf 10268893333) (lf 1135030260460388448) (lf 10268893333) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1022435872064864268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025179345) (lf 855771900062990356) (lf 123710025179345) (lf 123710025179345)) (lf 3227925)) (node (node (lf 1351717) (lf 8043699249423435006004) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1022431475360464928) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 999895884634652698) (lf 909411) (lf 909411)) (lf 3211601))) (node (node (node (lf 1646727) (lf 1135002772535476270) (lf 1646727) (lf 1646727)) (node (lf 12684927117) (lf 131953878499386) (lf 12684927117) (lf 12684927117)) (node (lf 114912724033677) (lf 5903624713299868942348) (lf 114912724033677) (lf 114912724033677)) (node (lf 111830139851395718072385586) (lf 122058542809136) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 638981) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653068439) (lf 6493974567954688507918) (lf 135804653068439) (lf 135804653068439)) (lf 14020088513050675347516)) (node (node (lf 12550627467) (lf 1144052852743716988) (lf 12550627467) (lf 12550627467)) (node (lf 33539064422427) (lf 1022435872199081998) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859747) (lf 999913476418306068) (lf 1859747) (lf 1859747)) (lf 3162407)) (node (node (lf 56628540153895) (lf 125356405981236) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 1022418281623388198) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 6936723457217891975200) (lf 1859755) (lf 1859755)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 9372026952319524274228) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 1022424879901212728) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 999902482107170848) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 1144013270325116980) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 125358016593996) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418185) (lf 8560009903114404757516) (lf 62127843418185) (lf 62127843418185)) (node (lf 2072821) (lf 122058542907452) (lf 2072821) (lf 2072821))) (node (node (lf 1243022086067363844) (lf 15301910628) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 6936804533563976614036) (lf 9298194960918998990938) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610245066955) (lf 999902480899211278) (lf 122610245066955) (lf 122610245066955)) (lf 2072817)) (node (node (lf 103364831641740) (lf 1135002771931119662) (lf 103364831641740) (lf 103364831641740)) (node (lf 12685107381) (lf 1022407285433204758) (lf 12685107381) (lf 12685107381)) (node (lf 131407143297191) (lf 7305658333195195957270) (lf 131407143297191) (lf 131407143297191)) (lf 3309881))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 123157516910646) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 124808529952848) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 8560226086891635212320) (lf 1974385) (lf 1974385))) (node (node (lf 1679501) (lf 1135007170716205110) (lf 1679501) (lf 1679501)) (node (lf 8781505959233624260750) (lf 15301640270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898621072) (lf 972881982512627724) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2023607) (lf 999913479639531588) (lf 2023607) (lf 2023607))) (node (node (lf 963870385950048390) (lf 1026938371845161046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091735) (lf 1022399588180606988) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144037465621479638) (lf 1044957168870948878) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293449)) (node (node (lf 15100813457) (lf 100067638165556) (lf 15100813457) (lf 15100813457)) (node (lf 139650796044462) (lf 124807321698330) (lf 139650796044462) (lf 139650796044462)) (node (lf 132506789404873) (lf 999907978994302998) (lf 132506789404873) (lf 132506789404873)) (lf 3227973))) (node (node (node (lf 1237127) (lf 95666437734446) (lf 1237127) (lf 1237127)) (node (lf 11879669925) (lf 112162668904506) (lf 11879669925) (lf 11879669925)) (node (lf 1679437) (lf 1044959922079203408) (lf 1679437) (lf 1679437)) (node (lf 16175145137) (lf 7674728331454972461094) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288473613) (lf 112159246368844) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 6493929531958414721038) (lf 122610110882003) (lf 122610110882003)) (lf 1777849)) (node (node (lf 10805780629) (lf 1135032459349426276) (lf 10805780629) (lf 10805780629)) (node (lf 3825639465) (lf 1022399588314824718) (lf 3825639465) (lf 3825639465)) (node (lf 123710025113761) (lf 8560009907512451268628) (lf 123710025113761) (lf 123710025113761)) (lf 3162391)) (node (node (lf 88255274414891845003001860) (lf 8855355988668131672116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 1022408385884373028) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 122058542628890) (lf 614443) (lf 614443)) (lf 3490135))) (node (node (node (lf 1646725) (lf 819754097288069172) (lf 1646725) (lf 1646725)) (node (lf 846773498378748044) (lf 9298122885732774887482) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707800064226900869260) (lf 5903633720499123699724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007251) (lf 8560226095687728234544) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 125353386082382) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 139653278580836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 7674566188674247294990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720444884832141422)) (node (node (lf 981886983751221386) (lf 8043591159733843034158) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11585104749883086422042) (lf 1022405086275698708) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280612) (lf 7305604289999667413014) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326247)) (node (node (lf 88859811120682653817520134) (lf 139650057355316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 1022425978204897318) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 8560036935707285307424) (lf 1941613) (lf 1941613)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 3825541157) (lf 9297996782744185028662) (lf 3825541157) (lf 3825541157)) (node (lf 7047028807) (lf 1022435875017654328) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 972881983854805024) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 837769595309211702) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 139651667968076) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192721) (lf 855775198061051916) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549813) (lf 999913479102660668) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 15435874311) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9371972933313251541088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967331868874) (lf 122058542530574) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162371)) (node (node (lf 1812127759) (lf 138550143057966) (lf 1812127759) (lf 1812127759)) (node (lf 16980091067) (lf 1022420479572934678) (lf 16980091067) (lf 16980091067)) (node (lf 9076843046387410583718) (lf 855785094336938006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473723))) (node (node (node (lf 303109) (lf 3441023) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 138550679928886) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 127558584090728) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 7674593222366639472676) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301985295) (lf 12483338298) (lf 5301985295) (lf 5301985295)) (node (lf 7583703057) (lf 17046683726) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 999906878811570188) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 8560226107782356140102) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 1008926169741606919) (lf 3825410071) (lf 3825410071)) (node (lf 105015642841255) (lf 1022408384273760268) (lf 105015642841255) (lf 105015642841255)) (node (lf 139653010940118) (lf 7674521155976508391444) (lf 139653010940118) (lf 139653010940118)) (lf 3260685)) (node (node (lf 2886000675) (lf 9297978767246163886132) (lf 2886000675) (lf 2886000675)) (node (lf 4094107681) (lf 1022408385615937568) (lf 4094107681) (lf 4094107681)) (node (lf 15638241481) (lf 1044957169407819798) (lf 15638241481) (lf 15638241481)) (lf 3293511))) (node (node (node (lf 335889) (lf 11678048302) (lf 335889) (lf 335889)) (node (lf 11476967565) (lf 1008908577555464250) (lf 11476967565) (lf 11476967565)) (node (lf 5436448781) (lf 5903597691702104670220) (lf 5436448781) (lf 5436448781)) (node (lf 974965) (lf 999917875672842278) (lf 974965) (lf 974965))) (node (node (lf 5436219409) (lf 981896878013235276) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 125358956118106) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 7674521152677973508110) (lf 135804653084887) (lf 135804653084887)) (lf 1040507)) (node (node (lf 14563942553) (lf 1144039658738401380) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974297) (lf 1022408384407977998) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272225) (lf 7674638249566820237332) (lf 15101272225) (lf 15101272225)) (lf 3408159)) (node (node (lf 12148056227) (lf 1008905279020580916) (lf 12148056227) (lf 12148056227)) (node (lf 8338874188302428700867) (lf 124807321780260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056429) (lf 6125057710773940551712) (lf 2056429) (lf 2056429)) (lf 3277145))) (node (node (node (lf 1384601) (lf 98965106835508) (lf 1384601) (lf 1384601)) (node (lf 1062952877562298508) (lf 8855446063959214129210) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 44535523106831) (lf 7674521151578461880332) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023635) (lf 999902483717783608) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 138547525812302) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 139654083887216) (lf 103916265447603) (lf 103916265447603)) (node (lf 12691792317210438467608) (lf 6125057700878335901710) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114783967)) (node (node (lf 10403094669) (lf 9297978763947629002798) (lf 10403094669) (lf 10403094669)) (node (lf 103916399648923) (lf 1022418280415428628) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074085041039229124) (lf 6789122477532624715798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457327)) (node (node (lf 100616656707747) (lf 8486484157588052852788) (lf 100616656707747) (lf 100616656707747)) (node (lf 56630687948871) (lf 1044959919260631078) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 999895885037305888) (lf 8389501029) (lf 8389501029)) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 8412634131997808754742) (lf 7046897705) (lf 7046897705)) (node (lf 5973352521) (lf 1022424880169648188) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 7674728328156437577760) (lf 8523735087) (lf 8523735087))) (node (node (lf 1207006482650996740) (lf 12214919222) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 131404458746023) (lf 9298167931624653324364) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178579145) (lf 7674638245168773726220) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523800663) (lf 972891881472720976) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 16107233392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437233557518980268054) (lf 9298194966416557129828) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 9224371956382669815962) (lf 8560172033800502018062) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3449251)) (node (node (lf 157231907782670) (lf 9298140893534214635566) (lf 157231907782670) (lf 157231907782670)) (node (lf 2072765) (lf 1022431474689376278) (lf 2072765) (lf 2072765)) (node (lf 62129454243913) (lf 7674692293861860409366) (lf 62129454243913) (lf 62129454243913)) (lf 3375425))) (node (node (node (lf 1351813) (lf 1105925) (lf 1351813) (lf 1351813)) (node (lf 1400995) (lf 8265123229802647207990) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 124809469526084) (lf 6107553867) (lf 6107553867)) (node (lf 16175194321) (lf 7674728330355460833316) (lf 16175194321) (lf 16175194321))) (node (node (lf 95667176464518) (lf 1026922978548154426) (lf 95667176464518) (lf 95667176464518)) (node (lf 16174686383) (lf 1135030259721961550) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 999913475881435148) (lf 14698569875) (lf 14698569875)) (node (lf 2023641) (lf 8560262142076933308496) (lf 2023641) (lf 2023641))) (node (node (lf 5972893717) (lf 1135026961187028999) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 124807321583628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288929) (lf 6051252713483388846100) (lf 6510288929) (lf 6510288929)) (lf 3211535)) (node (node (lf 11476983971) (lf 9297996781644673400884) (lf 11476983971) (lf 11476983971)) (node (lf 175925887434784) (lf 124807321747488) (lf 175925887434784) (lf 175925887434784)) (node (lf 8855486620552901755048) (lf 7305631313796454940698) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408207))) (node (node (node (lf 79791760605869320014184452) (lf 1026916381612605486) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906250917) (lf 119859250413626) (lf 15906250917) (lf 15906250917)) (node (lf 114912724082885) (lf 855762003921321996) (lf 114912724082885) (lf 114912724082885)) (node (lf 974931) (lf 855787295105056816) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 1080976069681348684) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 139652607492186) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 7305604285601620901902) (lf 122609976631495) (lf 122609976631495)) (lf 2089211)) (node (node (lf 3959644179) (lf 1144040758250029158) (lf 3959644179) (lf 3959644179)) (node (lf 12416622761) (lf 1022424877082640398) (lf 12416622761) (lf 12416622761)) (node (lf 843875) (lf 855787293226008596) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 15369314469) (lf 1135006070466002996) (lf 15369314469) (lf 15369314469)) (node (lf 125907840311491) (lf 1022431475628900388) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056431) (lf 855774099891585056) (lf 2056431) (lf 2056431)) (lf 3391835))) (node (node (node (lf 1006739467) (lf 981883683873701940) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 9372080998813587701818) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 6125039685380314759180) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1859795) (lf 1044939579503476792) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 14362402902) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 9298167937122211463254) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 7674593210272011567118) (lf 15101272279) (lf 15101272279)) (lf 17114587327)) (node (node (lf 12684894357) (lf 9371783754641110941742) (lf 12684894357) (lf 12684894357)) (node (lf 9224227824150619963546) (lf 1022425976996937748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074083391570215076) (lf 7674566193072293806102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424565)) (node (node (lf 127005875364007) (lf 9298167918430513791028) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520195) (lf 1022424879364341808) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177933) (lf 7231952427191074488352) (lf 16175177933) (lf 16175177933)) (lf 3359083))))) (node (node (node (node (node (lf 155659) (lf 3408241) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 8855473082258443518004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 1044959919931719728) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484301) (lf 855787294031314976) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 1080962875676033076) (lf 11476770955) (lf 11476770955)) (node (lf 11142328842871013457934) (lf 117661435084876) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 62127843434569) (lf 7674566187574735667212) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566565) (lf 891817192441036860) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 15033475168) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 9371954915616207143002) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 7674674275065304383502) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2089201)) (node (node (lf 103364831690900) (lf 9298077843139431333934) (lf 103364831690900) (lf 103364831690900)) (node (lf 8389107771) (lf 1044959918052671508) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563297027211302) (lf 855774099220496406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473719))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 1135007169977630774) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 124807724646468) (lf 14564270279) (lf 14564270279)) (node (lf 17114718439) (lf 8560181050895361425440) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187981) (lf 1135007169977434117) (lf 1187981) (lf 1187981)) (node (lf 8781442908838841073806) (lf 9372081008709192351820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008921229187940496) (lf 7231970430594467725324) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2089207) (lf 7674737355146901635140) (lf 2089207) (lf 2089207))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957927) (lf 124807724097604) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195735) (lf 8560226076996030562318) (lf 123710025195735) (lf 123710025195735)) (lf 3211529)) (node (node (lf 6509830169) (lf 9298194936729743179822) (lf 6509830169) (lf 6509830169)) (node (lf 105015844192430) (lf 1022405086678351898) (lf 105015844192430) (lf 105015844192430)) (node (lf 132506789404901) (lf 122058542596118) (lf 132506789404901) (lf 132506789404901)) (lf 3522881))) (node (node (node (lf 319495) (lf 837765197262700590) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 9298239977124063477814) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 1044959921408114758) (lf 14698504387) (lf 14698504387)) (node (lf 16175177905) (lf 999902482509824038) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473615) (lf 1144016568860000314) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 123159664394326) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788998) (lf 999880490666328078) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2007225)) (node (node (lf 10805780631) (lf 1144037459580928096) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 124809469067276) (lf 1515577) (lf 1515577)) (node (lf 15101321433) (lf 7674566191972782178324) (lf 15101321433) (lf 15101321433)) (lf 3277077)) (node (node (lf 55528894308389) (lf 8265060178308352278580) (lf 55528894308389) (lf 55528894308389)) (node (lf 5570617411) (lf 1022435873407041568) (lf 5570617411) (lf 5570617411)) (node (lf 909387) (lf 855787293628661786) (lf 909387) (lf 909387)) (lf 3244369))) (node (node (node (lf 1187973) (lf 1135002772669693998) (lf 1187973) (lf 1187973)) (node (lf 15906349221) (lf 138550948364346) (lf 15906349221) (lf 15906349221)) (node (lf 130306155323533) (lf 7231790286609372577804) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023669) (lf 7674728336952530599984) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 1089614) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 139653010145376) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 6789122473134578204686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703804)) (node (node (lf 14698111115) (lf 1144052852877934716) (lf 14698111115) (lf 14698111115)) (node (lf 11585104750433446281258) (lf 124809469083662) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1876069) (lf 1044957169273602068) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 56628540203047) (lf 126455917625396) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878448541828) (lf 1022420480646676518) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056395) (lf 855775199403229216) (lf 2056395) (lf 2056395)) (lf 3490145)))) (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (node (lf 3825541159) (lf 9372080995515052818484) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 1022425979412856888) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 882809991307231264) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 1144013269854748679) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 126457528238156) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192781) (lf 7674584201973245181964) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 1044939579771912252) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 15301927012) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 9298239996915272777818) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245066907) (lf 882809990099271694) (lf 122610245066907) (lf 122610245066907)) (lf 2072801)) (node (node (lf 2214813719) (lf 119858445107246) (lf 2214813719) (lf 2214813719)) (node (lf 12685107381) (lf 1022408384944848918) (lf 12685107381) (lf 12685107381)) (node (lf 9076870068535266394310) (lf 999890386807996438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 125356540198966) (lf 15637815465) (lf 15637815465)) (node (lf 15638012101) (lf 124809066823768) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 999917875270189088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1144014369970962486) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 15435874382) (lf 1450033) (lf 1450033)) (node (lf 8855446076609772716176) (lf 122058542514188) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114783975) (lf 8560226106682844512324) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1080981567373705302) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 1022401787203895308) (lf 135802505339063) (lf 135802505339063)) (node (lf 123160269373654) (lf 5903633724897170210836) (lf 123160269373654) (lf 123160269373654)) (lf 3326217)) (node (node (lf 123156108083344) (lf 7896026217641687826484) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796011694) (lf 1022424877887946778) (lf 139650796011694) (lf 139650796011694)) (node (lf 15638257865) (lf 7969930271034297679894) (lf 15638257865) (lf 15638257865)) (lf 3260741))) (node (node (node (lf 1368199) (lf 95666571952174) (lf 1368199) (lf 1368199)) (node (lf 12685025451) (lf 8265060181606887161914) (lf 12685025451) (lf 12685025451)) (node (lf 44535388921869) (lf 124809469689944) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789224625) (lf 999907980068044838) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 13690830853) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 138552827412566) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 6936651389728249266190) (lf 119311441748167) (lf 119311441748167)) (lf 15638143161)) (node (node (lf 12416393365) (lf 1135032459483644004) (lf 12416393365) (lf 12416393365)) (node (lf 3825639449) (lf 1022401787338113038) (lf 3825639449) (lf 3825639449)) (node (lf 15101321377) (lf 7231862348601457147924) (lf 15101321377) (lf 15101321377)) (lf 3211543)) (node (node (lf 10773348927599102173188) (lf 9298077846437966217268) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13624729795) (lf 1022413883442593828) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 7969930273233320935450) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841))) (node (node (node (lf 1253521) (lf 837768495663366196) (lf 1253521) (lf 1253521)) (node (lf 1062952877965000868) (lf 8265123232001670463546) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1062963875027697804) (lf 6493929530858903093260) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007219) (lf 999917876343930928) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 126452897726542) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 138553901154406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061472918) (lf 7969714093854136991758) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 210015244730486)) (node (node (lf 10805797013) (lf 9297969756748374245422) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559987) (lf 1022407285298987028) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598382910851810972958756) (lf 999883789738131478) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3359023)) (node (node (lf 88859811120685952419553286) (lf 9298122882434240004148) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 936839988602601510) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194661) (lf 6789194540624220913696) (lf 7584194661) (lf 7584194661)) (lf 3359079)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (node (lf 7046766629) (lf 918834384776822838) (lf 7046766629) (lf 7046766629)) (node (lf 5436416069) (lf 124809469427768) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 122058542678048) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155085) (lf 918834388602028086) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 8486466156383682871372) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553310987325458780586000) (lf 999890386136907788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16443547829) (lf 999917877149237308) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691192343) (lf 15436144742) (lf 3691192343) (lf 3691192343)) (node (lf 9002857885867424645268) (lf 9371981940512506298464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126021967331868826) (lf 1044939576684904462) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260675)) (node (node (lf 157232310468630) (lf 139649654702126) (lf 157232310468630) (lf 157232310468630)) (node (lf 1548469) (lf 124807321665558) (lf 1548469) (lf 1548469)) (node (lf 9076870067985174806694) (lf 7674674279463350894614) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506491))) (node (node (node (lf 565253) (lf 3473791) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 139650191573046) (lf 3959808043) (lf 3959808043)) (node (lf 8560262142083443769540) (lf 1022425980218163268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13577312605488242360368) (lf 8560036937906308562980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81605370723237347941498886) (lf 12483354682) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 1135024762163740750) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 7969885229540465754124) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 999917877820325958) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893719) (lf 1035947770123173978) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841239) (lf 1022413881831981068) (lf 105015642841239) (lf 105015642841239)) (node (lf 139652943790294) (lf 7969669061156398088212) (lf 139652943790294) (lf 139652943790294)) (lf 3293453)) (node (node (lf 11208532131) (lf 837768491972378676) (lf 11208532131) (lf 11208532131)) (node (lf 4094042145) (lf 1022413883174158368) (lf 4094042145) (lf 4094042145)) (node (lf 15638241449) (lf 6125039693076896153626) (lf 15638241449) (lf 15638241449)) (lf 3342663))) (node (node (node (lf 598033) (lf 981880385338818606) (lf 598033) (lf 598033)) (node (lf 12684976269) (lf 1080966172667134010) (lf 12684976269) (lf 12684976269)) (node (lf 7315497029) (lf 6493893502061884063756) (lf 7315497029) (lf 7315497029)) (node (lf 958547) (lf 855785096081768496) (lf 958547) (lf 958547))) (node (node (lf 9731956877) (lf 1008918475643289676) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 126458467762266) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881943) (lf 999881590177972238) (lf 122610110881943) (lf 122610110881943)) (lf 1007707)) (node (node (lf 14564139161) (lf 1135033558861054054) (lf 14564139161) (lf 14564139161)) (node (lf 12416639157) (lf 1022413881966198798) (lf 12416639157) (lf 12416639157)) (node (lf 15101206689) (lf 999895884231999508) (lf 15101206689) (lf 15101206689)) (lf 3490079)) (node (node (lf 15369281699) (lf 1026919677798498356) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 1022424878559035428) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 6493992592248802672672) (lf 1941707) (lf 1941707)) (lf 3293529))) (node (node (node (lf 1646745) (lf 12080021509) (lf 1646745) (lf 1646745)) (node (lf 1062952877964951692) (lf 9298167921729048674362) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12322920481182758551622) (lf 999881590043754508) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023603) (lf 936853188446388280) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 139647037456462) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 139654889193596) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205854838808) (lf 7674584203072756809742) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 17114783935)) (node (node (lf 12684845205) (lf 9371765740242601426990) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276699) (lf 1022420479438716948) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229092) (lf 855771900197208086) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506479)) (node (node (lf 100617059360931) (lf 9298140896832749518900) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 1022418282294476848) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 8560081971703559094304) (lf 7315693645) (lf 7315693645)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 9298077847537477845046) (lf 11342766245) (lf 11342766245)) (node (lf 7047094345) (lf 1022425979681292348) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 999906880153747488) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 981884783385329718) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 9371954907919625748556) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 8560081960708442816524) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523800631) (lf 122059750883408) (lf 8523800631) (lf 8523800631))) (node (node (lf 100615582834835) (lf 16912449541) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512781245968695334) (lf 9371981942711529554020) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6510305357) (lf 7674737325460087685134) (lf 6510305357) (lf 6510305357)) (lf 3514795)) (node (node (lf 1318945) (lf 8855446057362144362542) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 1022435872735952918) (lf 105015911309487) (lf 105015911309487)) (node (lf 62129454227529) (lf 999902481436082198) (lf 62129454227529) (lf 62129454227529)) (lf 3408193))) (node (node (node (lf 1613957) (lf 810743599364210734) (lf 1613957) (lf 1613957)) (node (lf 1532075) (lf 9298140897932261146678) (lf 1532075) (lf 1532075)) (node (lf 6107521035) (lf 1044959921273897028) (lf 6107521035) (lf 6107521035)) (node (lf 16175194289) (lf 999913477492047908) (lf 16175194289) (lf 16175194289))) (node (node (lf 95667109314694) (lf 1080966174076698682) (lf 95667109314694) (lf 95667109314694)) (node (lf 16174686377) (lf 1135032458745249870) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 8560226075896518934540) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023609) (lf 1044957173837004888) (lf 2023609) (lf 2023609))) (node (node (lf 3825475609) (lf 1135026961925505114) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925142) (lf 1022424876948422668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223393) (lf 6493974571253223391252) (lf 6510223393) (lf 6510223393)) (lf 3244303)) (node (node (lf 12013854883) (lf 9371783757939645825076) (lf 12013854883) (lf 12013854883)) (node (lf 175925887369248) (lf 138001461280800) (lf 175925887369248) (lf 175925887369248)) (node (lf 909421) (lf 999887088541499418) (lf 909421) (lf 909421)) (lf 3440975))) (node (node (node (lf 1187975) (lf 1035923580733145134) (lf 1187975) (lf 1187975)) (node (lf 12685025421) (lf 123157785346106) (lf 12685025421) (lf 12685025421)) (node (lf 114912724082829) (lf 7674485122781442850828) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 7674692308155511570480) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1080976068271767559) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 999883789201260558) (lf 122609976631447) (lf 122609976631447)) (lf 2056411)) (node (node (lf 6107389979) (lf 1135039056419192944) (lf 6107389979) (lf 6107389979)) (node (lf 12416622745) (lf 1022425976594284558) (lf 12416622745) (lf 12416622745)) (node (lf 1876195) (lf 122058542579732) (lf 1876195) (lf 1876195)) (lf 3260709)) (node (node (lf 15369412773) (lf 117659824472116) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 1022435873675477028) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958091) (lf 7674584212968361459744) (lf 1958091) (lf 1958091)) (lf 3490139))) (node (node (node (lf 1812045835) (lf 1008905281637974068) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 13690847308) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 6493974566855176880140) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 7674728341350577111096) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 14630469637) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 8486529212276024311894) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 855780695753490446) (lf 14564384969) (lf 14564384969)) (lf 140204310257855)) (node (node (lf 12684894349) (lf 918829986730311726) (lf 12684894349) (lf 12684894349)) (node (lf 9224218816401005428890) (lf 936830092997951508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 7969714098252183502870) (lf 1892455) (lf 1892455)) (lf 3522869)) (node (node (lf 6715398561535624495238) (lf 9371954894725486215220) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 1022425978875985968) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974509) (lf 7674674284960909033504) (lf 1974509) (lf 1974509)) (lf 3391851))))) (node (node (node (node (node (lf 286731) (lf 3441009) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 9298194940028278063156) (lf 1384489) (lf 1384489)) (node (lf 1035945575462789254) (lf 1022420481854636088) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2072813) (lf 7674692299359418548256) (lf 2072813) (lf 2072813))) (node (node (lf 13624254603) (lf 1135006071070359604) (lf 13624254603) (lf 13624254603)) (node (lf 11142328842871013425166) (lf 119860458373196) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 62128917192783) (lf 7969714092754625363980) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566517) (lf 936853188714823740) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243006692703223812) (lf 15033491552) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 134702591025301) (lf 9298185953719744233562) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 999900281875922958) (lf 1794139) (lf 1794139)) (lf 2089185)) (node (node (lf 103364831690892) (lf 11677581358) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570860085) (lf 1022401787874983958) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777095) (lf 7674584207470803320854) (lf 131407277777095) (lf 131407277777095)) (lf 3178809))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 117659958689846) (lf 12416524453) (lf 12416524453)) (node (lf 15638012103) (lf 124807858864198) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 7969930276531855818784) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758505101) (lf 1135007170581987382) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 14630469710) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080978823225868432) (lf 7969840193544191967244) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2023655) (lf 999907982081310788) (lf 2023655) (lf 2023655))) (node (node (lf 7896026202252887867526) (lf 17046683655) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 1022395190134030348) (lf 101717107957911) (lf 101717107957911)) (node (lf 140202833862875) (lf 999917874062229518) (lf 140202833862875) (lf 140202833862875)) (lf 3227913)) (node (node (lf 6509830161) (lf 9372080992216517935150) (lf 6509830161) (lf 6509830161)) (node (lf 1144019321196298414) (lf 1022413882771505178) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15638257893) (lf 1044939577221775382) (lf 15638257893) (lf 15638257893)) (lf 3547567))) (node (node (node (lf 581639) (lf 918829990421299246) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 9372080996614564446262) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 1022435876628267088) (lf 14698504331) (lf 14698504331)) (node (lf 132507057660081) (lf 122058542727206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788950) (lf 5903633721598635327502) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1908953)) (node (node (lf 12416393367) (lf 1144037459715145824) (lf 12416393367) (lf 12416393367)) (node (lf 3825655861) (lf 1044959917515800588) (lf 3825655861) (lf 3825655861)) (node (lf 123710025179297) (lf 7969714097152671875092) (lf 123710025179297) (lf 123710025179297)) (lf 3293461)) (node (node (lf 10773132748219717271556) (lf 8412634130898297126964) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13356277955) (lf 124809469231136) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 936853186433122330) (lf 909355) (lf 909355)) (lf 3342673))) (node (node (node (lf 1253509) (lf 1144009971790233646) (lf 1253509) (lf 1253509)) (node (lf 15906152589) (lf 139650460008506) (lf 15906152589) (lf 15906152589)) (node (lf 1062963875027697860) (lf 7674512144379207122956) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056437) (lf 999907980739133488) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 1105998) (lf 14027202705) (lf 14027202705)) (node (lf 31339638464533) (lf 131956697071716) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191327264458147414166) (lf 855771899660337166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 14698373275) (lf 6715425586424339398702) (lf 14698373275) (lf 14698373275)) (node (lf 11585104750433446281242) (lf 1044959917650018318) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 57731139018789) (lf 6493947550754970746902) (lf 57731139018789) (lf 57731139018789)) (lf 3227943)) (node (node (lf 88858040197222780681601030) (lf 131953475846196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878649892996) (lf 124807321796646) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 7231871362397781671968) (lf 1663147) (lf 1663147)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539313) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 837769591484006454) (lf 7046766631) (lf 7046766631)) (node (lf 5436416071) (lf 936849884207251512) (lf 5436416071) (lf 5436416071)) (node (lf 7584211023) (lf 891817190561988640) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 1144013270459334708) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 131955086458956) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418129) (lf 6494001588452941152268) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007221) (lf 999907981544439868) (lf 2007221) (lf 2007221))) (node (node (lf 12147957909) (lf 15435874309) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 9372081016405773746266) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245001371) (lf 936853185627815950) (lf 122610245001371) (lf 122610245001371)) (lf 1974497)) (node (node (lf 2214813711) (lf 123156980039726) (lf 2214813711) (lf 2214813711)) (node (lf 1548475) (lf 1022413882503069718) (lf 1548475) (lf 1548475)) (node (lf 9076870068535266394278) (lf 855780696290361366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 126456051843126) (lf 15637881001) (lf 15637881001)) (node (lf 14564335817) (lf 15235530942) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 8560262115688654241824) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301739535) (lf 918836587491065914) (lf 5301739535) (lf 5301739535)) (node (lf 7583703087) (lf 16107044942) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1044939576550686732) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 8560262135479863541828) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 1135024762163740677) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 1022405085738827788) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621479638) (lf 6789077440436839301140) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3195149)) (node (node (lf 1335331) (lf 8264961099116549947444) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298414) (lf 1022431474957811738) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15638257833) (lf 999913476552523798) (lf 15638257833) (lf 15638257833)) (lf 3342661))) (node (node (node (lf 1630343) (lf 11677319173) (lf 1630343) (lf 1630343)) (node (lf 11879669901) (lf 8855355991966666555450) (lf 11879669901) (lf 11879669901)) (node (lf 5436448837) (lf 1044959922616074328) (lf 5436448837) (lf 5436448837)) (node (lf 16174948529) (lf 7969930279830390702118) (lf 16174948529) (lf 16174948529))) (node (node (lf 3288604689) (lf 13691297868) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 139652339056726) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 855766402102116366) (lf 119311441748119) (lf 119311441748119)) (lf 1108019664322756792)) (node (node (lf 14563877013) (lf 1144039658604183652) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 1022405085873045518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272273) (lf 7674584206371291693076) (lf 15101272273) (lf 15101272273)) (lf 3293463)) (node (node (lf 11342749859) (lf 9371864822732938641460) (lf 11342749859) (lf 11342749859)) (node (lf 14161600707) (lf 1022418281489170468) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 999913476820959258) (lf 1958125) (lf 1958125)) (lf 3211609))) (node (node (node (lf 1384593) (lf 918833289090400308) (lf 1384593) (lf 1384593)) (node (lf 1062946280492531852) (lf 8412697184591615311930) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1062962225558880396) (lf 6789077436038792790028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 855787295641927736) (lf 2056439) (lf 2056439))) (node (node (lf 5570256915) (lf 131950321729614) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025196665124454420) (lf 139653412798566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 999887087736193038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210015244730478)) (node (node (lf 10805797005) (lf 9371756733043346669614) (lf 10805797005) (lf 10805797005)) (node (lf 105016045559979) (lf 1022408384810631188) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076771388835266596) (lf 6125039690877872898070) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408175)) (node (node (lf 88859811120685952352403462) (lf 8265123228703135580212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834057990211) (lf 1022431475763118118) (lf 47834057990211) (lf 47834057990211)) (node (lf 8389533805) (lf 855780696961450016) (lf 8389533805) (lf 8389533805)) (lf 3408231)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 112162400469046) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1044959920468590648) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 1044939577892864032) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206973497100812292) (lf 12214255621) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 131403519221903) (lf 9371927886321861476428) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553901350691461164236816) (lf 855780695619272716) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023543) (lf 122058945577028) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 16107044869) (lf 3691175955) (lf 3691175955)) (node (lf 1499191) (lf 9298240000213807661152) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 7674728318260832927758) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3293443)) (node (node (lf 157232310468622) (lf 9298122879135705120814) (lf 157232310468622) (lf 157232310468622)) (node (lf 16980091061) (lf 1022424877619511318) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 999900282412793878) (lf 1908841) (lf 1908841)) (lf 3522875))) (node (node (node (lf 1155205) (lf 3506559) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 8486466144289054965814) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 1022431477776384068) (lf 5302231115) (lf 5302231115)) (node (lf 13577312604388730732592) (lf 855787294299750436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 783705509597364358) (lf 1008908577555300357) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11879702697) (lf 1135026961187029070) (lf 11879702697) (lf 11879702697)) (node (lf 14430134419) (lf 999907978323214348) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 8560262136579375169606) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214797333) (lf 1080983766396960858) (lf 2214797333) (lf 2214797333)) (node (lf 105015642742935) (lf 1022418279878557708) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 999881590580625428) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 11476967587) (lf 102266661453876) (lf 11476967587) (lf 11476967587)) (node (lf 3825606689) (lf 1022418281220735008) (lf 3825606689) (lf 3825606689)) (node (lf 16175145161) (lf 6493974574551758274586) (lf 16175145161) (lf 16175145161)) (lf 3457357))) (node (node (node (lf 598041) (lf 1008901983103090734) (lf 598041) (lf 598041)) (node (lf 12685025445) (lf 1135009369000886330) (lf 12685025445) (lf 12685025445)) (node (lf 5167947789) (lf 6789041407241773760524) (lf 5167947789) (lf 5167947789)) (node (lf 958515) (lf 7674674293757002055728) (lf 958515) (lf 958515))) (node (node (lf 10805715087) (lf 1008918475777507404) (lf 10805715087) (lf 10805715087)) (node (lf 12282388643) (lf 131956025983066) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 6493947546356924235790) (lf 119311441649815) (lf 119311441649815)) (lf 1007675)) (node (node (lf 7969822190145161576596) (lf 1135033558995271782) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639145) (lf 1022420479036063758) (lf 12416639145) (lf 12416639145)) (node (lf 1013431976446263456) (lf 855785094202720276) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522847)) (node (node (lf 125906229436579) (lf 1035926877187457076) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953832472922519257092) (lf 1022425978070679588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941675) (lf 6789140497428692369440) (lf 1941675) (lf 1941675)) (lf 3342681))) (node (node (node (lf 1646761) (lf 12080685108) (lf 1646761) (lf 1646761)) (node (lf 1433647) (lf 9371954898024021098554) (lf 1433647) (lf 1433647)) (node (lf 100949364581849158054887438) (lf 6493947545257412608012) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056419) (lf 972881985465417784) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 14362001413) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8265123247394833252438) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438467608) (lf 855775198195269646) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114718431)) (node (node (lf 12684845197) (lf 837765193437495342) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 124807321649172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8707908163813707907236) (lf 7231844335302459260950) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3244337)) (node (node (lf 127005338427555) (lf 9371927873127721943092) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 1022420481317765168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501005) (lf 6936804522011184791584) (lf 8389501005) (lf 8389501005)) (lf 3309929)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 12214452278) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1022431477239513148) (lf 7047159881) (lf 7047159881)) (node (lf 16175194343) (lf 8560172043696106668064) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 1155211) (lf 1155211)) (node (lf 131404458745999) (lf 8855464088253328293964) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556881) (lf 855785093665849356) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798679) (lf 1044949475510779984) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782161559) (lf 16912523388) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512781245968695318) (lf 9372081021903331885156) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8389402715) (lf 999907978457432078) (lf 8389402715) (lf 8389402715)) (lf 3547567)) (node (node (lf 270361) (lf 9298167915131978907694) (lf 270361) (lf 270361)) (node (lf 140200551866551) (lf 124809469149206) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282128667113555558440) (lf 882809990636142614) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440961))) (node (node (node (lf 1105927) (lf 810743599498428462) (lf 1105927) (lf 1105927)) (node (lf 1400971) (lf 9298167919530025418806) (lf 1400971) (lf 1400971)) (node (lf 13758980291) (lf 1022431477910601798) (lf 13758980291) (lf 13758980291)) (node (lf 132507191877809) (lf 8560226089090658467876) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 1080966174210916410) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 1135033558256894030) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 999917873928011788) (lf 1761367) (lf 1761367)) (lf 16577667257)) (node (node (lf 5972959257) (lf 1026943869403299936) (lf 5972959257) (lf 5972959257)) (node (lf 9076626847213796245654) (lf 1022425976460066828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287299617) (lf 6789122476433113088020) (lf 53332287299617) (lf 53332287299617)) (lf 3178773)) (node (node (lf 12013887651) (lf 918833285265195060) (lf 12013887651) (lf 12013887651)) (node (lf 175925618933792) (lf 1022424878290599968) (lf 175925618933792) (lf 175925618933792)) (node (lf 893003) (lf 8560009910810986151962) (lf 893003) (lf 893003)) (lf 3457359))) (node (node (node (lf 1253511) (lf 1035923580867362862) (lf 1253511) (lf 1253511)) (node (lf 15906349233) (lf 125356808634426) (lf 15906349233) (lf 15906349233)) (node (lf 112713566560397) (lf 999877191997177868) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 999902483180912688) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 1135019265209892940) (lf 11879456909) (lf 11879456909)) (node (lf 6863008549520194945170) (lf 126458870415456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 8559982882616152113166) (lf 135804653068487) (lf 135804653068487)) (lf 2056379)) (node (node (lf 12550627475) (lf 1135039056553410672) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 936826794463068174) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 7674728321559367811092) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 8412526037914533249156) (lf 119858847760436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 918844288368394372) (lf 1044959919126413348) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 8560027928508030550048) (lf 1958059) (lf 1958059)) (lf 3539291))) (node (node (node (lf 2885902347) (lf 1026919680147488820) (lf 2885902347) (lf 2885902347)) (node (lf 61026184060967) (lf 1008918473160114252) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 6789122472035066576908) (lf 53331750412365) (lf 53331750412365)) (node (lf 1728691) (lf 999913478834225208) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 14630821978) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 9298185951520720978006) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 7674638246268285353998) (lf 14564384921) (lf 14564384921)) (lf 140203773386943)) (node (node (lf 12684796045) (lf 112161863598126) (lf 12684796045) (lf 12684796045)) (node (lf 9224227823600260169882) (lf 1022431474555158548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 999887088273063958) (lf 57731273252903) (lf 57731273252903)) (lf 3359031)) (node (node (lf 8486285992611741450374) (lf 8486529193584326639668) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 1022431476434206768) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484325) (lf 7969822190140798730272) (lf 16980484325) (lf 16980484325)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p29515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x407e01c803b16ea2f441738c06a03b00dc01d8272a0370e2c77cc03900761a3c77c4ed39da60eea80cc2351eb53b7e11a8edea02f16a43538ffe849b09342f44f5383c20ab4141478d8dc63d4c3c647bf90161efa80ac1a30775404e415871f07713e363688f8d0dc5404616f8680a00f1a3c803500f859e0e34189500d806e00ec15d823904dd402e1628347063940263b98792a00f00e401d82cd200d1db6417876ca00f0d54188500584122fca7f5cfeb00b5400e02d8feb013540061c788c09fff187c2c74ffd9e021e6a2b9c55d0ae51fc63f888190f7915ce34685b10ae51fae40587ea9ff7184c2c04727902e1c9c02d4fd580b63f540e34ff98fd220644124ff7828e01e27fac28d03fd1d2e40d874a9fe7140c03c4fdd82a23f72408c8231022198a394c72900b53fc67f681071fdf1f3c3a0c81d0e812a762908a9c9fdb105c27c4feb8e5e1c927f4c51f0a422a227f3cad915c614745484fe5858e0b2c4d94fe3863e20cc3c1c8190f053f8634488139032204c33147d1902e1f4239cc81b0e713f7e1d482a28f871f0c397c81d0e5d3f7607180789fb7039403c4fd9814a09c27ebc05b03923f563ad87248e531ca408388010e893f4e27c8f4780b63d1c3e947c5883604fc29f84f9092e1f4440b87c49fa30afc03c4fcf9da60ee27e6c15500f13f2e15d8623054d131e0998141098d3f261b48fbb0a113f1e25983cf08013f161a1833b01f2051c0924fb18dba145c28a85dd1f613f0e7d685190bd212ec25c823f1f8308ec0164fbf81ca06b403a84aa9db70e3c76d4fbd85ba0b6c7c04fbb8f2e1e9c3ef43218d460c827dcc0e303591f2640c87c89f6f1f9c3e0482d8f4e1e5a3f9c80b0fe51e36416878d0dd71b4c375865d06c93ed6780881e9f6718c415682a29f6319cc3804f5b8dae3d6a3dcc82f0f713d862ad8f609f5f036405c4fad8bc219ec28c432182320c827d5c3f30b013ea62cc86309f4f10b403c4fa58dbe3b241be8ecb05b60b747c14fa39e8e016a764c6df0bce091c1248ec88f171f843c547ff8962131a2e6c7ff0b993e86368869b0dd9208636f81670a2e14542f3867f06fd1c6638c88209f3f12043194f9d848617a27cdcf810bd13e6636f8243074218a41bb86750e013e4e3048f929f2f1e6c1de4f95847a0e3c7c9c0ab04e11f6641787d88ddf1b4c3774f918c321bba3f2c82110461e7238ec71d0fc913b607c812a89cf13b433984e69f1f186c7824f8d8f1e3e2e36986990c261baa2c2c55b0b093e26111821d0ae91fee2af856303fd1c8639087fb0b993e1e2e6881f105e1fea3eec71d0fb93dc636f8f709f0b208c3ed4f83888e11140164f81888610fc01644a989521f6a7bfc09107a204040164f7d9eca20ca7bdc5610ac600b27bcc69b0dd11ede40587b69eef208441188049eeb3b444014f738c123c927b8c3930dc93dbe30686e89edb0e3c1364f6b84860a9a7b4c55d0c063c927a8c0ab04dd1e3e7a9882c8e371b4c37888330e361e0c41887190f1e08d41658f5106ca3d9e1d8831c8ee31dc47b2c8190fe13d8e11a82828ffb1ff42e64f6187e616127afc0df05813d463788f5105053d7605582729eb70b2c1b24f598b9611e27abc23505960daa7aac14902451ba636986e89ea720bc40f477390161dca7a8c773101620d27a7c0bd0176008403681249e9b07f431382009e9703c40884f49809a07f43138f0c9e8f20043944f4585b21a0407e833c9e870f1c2014f41807608740da81de862b0cac1af430b861619b418a4f3f809a087c14681fc9e7b12cc28a4f3b81ee03d43404f39859e0dda79bc1230d6e049279ac2cd06793b1635a8ec49e6719d433f84e489a7132c26986809bdb3ccc6f6821b1be93cce10b82191c053cc6080850d09793cbe01c814d00f1162e2af858b0bd13cb6347830e9e53013c7944f2b9c1e104c70b4f279e4a17a436e816a9c4b087c10e826c9c3f3c9c70f84151c55386670c8e25081a387a70cc41308323862794c3cd08013c9e20e84191c353c9636f823d0bd1374e6e98deb0412377a6e9c20f042a374a791c329051a0e926eac219042a3752790c04d044201e278fc2390c123c7622085e889bf137c26d86809e37013c21380789e33157c36d86ad0d013c5e1af8f158d1e0c4a789c16d02e20c4a788c17902fa0c4a3adc81d0eb53c3610e8f0c9e1f05440d64f0d809a06d410047b190361ec2785c49900f13c263c788230ea53c1e05981969e0b1b4c34e86f09e0701b42824f01905e1e3277fc6d305961a741b58ee50dd512a638c88308947128c03884a89d8f3b1c28d4efd8da6186c11a86ef1dca0da277dc34707753be616783129def15742b94ef58d6e1a02779c6dd088214623d2c839077a1c7e38f87a49de304640ca4eef8d161b6430386e49ddb0f6c0164eeb83b201e2774c6df047a0df2773c6d31dcd3b863698ee10e42207c76e878f0e3220c4773c6ed0dde194c2de86e29dbb0d9c32b8edc9dcb20c4771c8230f1d3b86369878d105a0d9c32e86ec9dbf0b1c1b24edd86d217043714edb847a0dea76cc2d507591ff641187fc9daf0f1c210868d07c53b5636a815d06d13b4e3cd8ed1905e20b2767c69d0dd93b3638e88369d97146433f837c9d931464763c4b9097600b2762c55f0c4e07ec2ca4ec3879a1022760c6b10e013afe21b83f308e9) (ReplayFast.packedGroup 6 0x439611c8270a1c708e415350e18192026a86fc62907421c02863c1dd062527661c682cf2126431a4e5c9cb08fe2762863c38d218d3bee1c48efaa1bb10ec30e847aa1b70dcc340503f8d2a40fa86cd04b06f9435e3598680a10b1a3484250d5810200b2869c6a70b29434630c8f04a19f050c09150cd83ba15d2865cf7d20554326359858ea18f0b3c1bc50c58166187414250c3831a368a860c2ad1f290c861658320a17f02cc30e903ca17b179c13847ff82321a8c3ff50bb887602cc30e8478a1730b2c1b350b7829204a2101c221040542d62e58508a16701b425650b1859e0c3a774c38f1dd136c66d881911a4d42be2aa854f1c5942b613285e8a157051409150a983ba429e301857aa14b18041f150a382ce3e92850c441210d427e0b38ef2a13b181c84dc39b0dc942661b883a8a12f08f41bb5095859e1a02849c37d04860eb2848c08b0179423e11e8f38a11b074c136508b8882144a842c6a7210942261e583dea10f1824055846ca10b169c83ec58d0b26173c3138f8920fa07f2841c78f0dc5420640f8ed10ddd41fe313858ca0fb06d42ba507b858e0e1c83b5079878e100283bc6e31f6a0d9a83ac6250d5a1094219858ca0e7048c01080bca0e3088c0fe506f87ae1e6402d43dd8c020f7477b506d902220c2835c089016d41a607c9067828e048a832c22f0b75418e1c6837ca0c308ac1af505f8e4a1d8c0f3505d854e0aa41208200a0b7090c1bb50598f2e208a82bc2c706cd414604480bc9c5f37a42bf8e2ea07f0774186503982361d2c38a5003847217a27fdc0891f5d3fd604480b89fbb157411c86030bd1205623f88149f93036c05d4fc5845a16ea7e1c0f902453eae27384e5096e048a7aec5251e9f12cc2894f31846a0daa76fc0d901751c4e38987149dbb00bc8014ecf8dba3f0a765c6d71f913b1e02490509d7f157481f482fa05e3f1240ec6dd1d8d206e3688edc8f8b03443e248198d3e3eaa40bc6df1d95205630a8ebe8f83156c3e0480b8d5240e2404c6d71dbd20062ad8ffa8ff301347fa47f784563f7218ac14706291fb60258f4e8fd318247ae47e78da63b3a265c4cb1e610da636b83688ad315642b445818ab616020e4c0330391072e01981ca838f00cc0e343d7806a0f5a04bc02f012d02660178098813700bc04d411b8086046a084c031021102d602080b483d301140f441eb808a07aa0f3c04503cd07be02281ee821700c408541cd806607320f6c04503d9041e018810687eb011c1fa43f7808e0fda376c6d30dd9160e2ad85828f5b20bc3f6477f905e1dfa007c801001d1eae40087ac8ebb20043ae473390021cca3d3c8170f551d9e40b87668e87205c3a1477d8f4e1df23abc7a70ead1f2e3f387ca8eab1f9c3aa45cd901617323f0c80b10111dee40c877a8f5f20643f447998f321eba3ebc7990ff11f1e3cc87d68f6b1e643e347a98f321ed23bcc7e10fed1da63f087788ec71f843b4475f8fc21d7a396c81d0f511c4e40d87128e57206c3b14663902a198a02dc72d00b51c96395805a8e471c9402d47158e46016a007c715001d1c5e38b800ea0ab070c2b747978f2e1e9c41c86e8904705741b386610da60da42e5865d0b8e1ba43edc83110461f6c2844f918da63e421b2c6d706c90dae36b836a86cf1b5c1b345098daa14222b5c5590ad515b62ac856c8adf15642b75045809e4112821c04920853d560258f549f5f01247d74fff8abe3ffa7cac6091f29408e2fd90229f8f013c7e34edb8dbe3b6a7e5c2391f953cde0258f369e9308747a44f4d809a3d327c4c55d1f113d2e01c8f4a9e87013c7a144ed809613b2829c6191ef13cf636e8f3c9e731b7c79c41fd809a07f20ffc04d03fd08060268200840b01341024405809e1012204c04f0811100e02784028803013c2004407809e101a761c04f1d851c0636d87009d831b6c7604203809a080a28bc6dd0a2d145636e851486ff1b7c1bf451b8dba146a289c6dd0a25146636e85188383158c0e043d38ac20f4a05ec049017916562af8594824b012c09241278096049a095c04b025504a602581288177012405d40b7809202da05cc0490171044601c81108247012c09145758aba15d22bcc55d0af1164e2af85928b23157c2c8458f8abe163a2c6c55f0b19077e01d81de87c300f41f043df807a0f7a1f2c03d07c90f8e01e83e287cf00f41f343778dbe0dda1bcc6df06f10dee36f837a86fb1b7c1be45778aba15da2bdc55d0af51b9636c86e4a08f01248235035807640d22b9c5f90ae540362fe900c9f5b1b747d647fb809a1fea76bc03d1dad1c4e389800ea0a302dc045904f811a17a2826c4050ac20f3c340504b8bc609241238681209312d425b802c9d9b178c7664ff1827600d47f84ecd8bc2024c7bd47c18c26160a378c6d30c3211e43788ecd0f81411e06d9042a08b0f342015043811a02e2820c049009a0a9280bc55f03f6405a81fc5630bc6077c137503d886e11fc23c503b8d321a6c580503786b240da81cc359023e0cfa7f9c5011fe540de1ab8078a06b018400e81dea067344c74e84731d3140c67078ce708e63842817c04b009a0d0a815c55b0c2e1a84815502d8be61a14814c235205140ae0f28582a053186c3c6c6d10f191dc63b88282a04f1a142f986e38da21b8a812c55f202d408e01b803d093a11c2810c5470359)) (q (ReplayFast.packedGroup 6 0xcf28fcc5090fba20dc82951f7a1061ba240cc55b103147d67d685e8a3e705140924ec98cfe1434764837e8b3708542cd51f18a521c028f7c1191afd47b60a38128a3d7209c3f0862ea3d312cc27251e78e321b8a8f2c50d1f4943de35590f6a3c7180c13851e1886e11d287bc6df21ed477e2928f3ca3bb149484551db8dd2171c1b251d98d6616328ebc2d506ed475621683e6a3a7169c36751d187e6414c41a87bf08e9473e0ae910ea39b3ff41dc51cb8db61ac48e4c2cd0d01471e2cb82ad0c6147160da81fca387110422283e0a3830774301826ca37f054c8dec0e5035946ee169810d061d46e613a827103a608fc01651b78b3215a28dac6730d9d46ce089833ca3631aac1aa8f34a35f1a1c1c386e2a35b3dd4374505587aa41528d5c14f0a0946a62598ef2a19b180c86651a785ce071a8d2c127234703f407d8680a343189c151519f81d60422238c5cf0bba11aa234c4710baa11a28cec2d105ae0d7a8cdc2db048e0df28ccc40d0786041c3a483d6a32f15fc0f451958c0615d28c9c7a90ed54646064802f008603ac394518f8bae179c236518d860604428c5c6950af51d463d48750a3130f0c1eb5187808e010c6d551858c4a1c023b4c7250ed20ad22cdc045006606c42cd81e90e561d6438a859d03911e661eb87990e6d460e07384aca3030384255517f80ee01cc282446588ca12b2886c073221945f60a981aca2f7109c20351798b9e177423650038c12400a3a4c7990e9145de3158fbea2eb3c048b9c79b07753f5e0be826e8b3700cc2cd85991fad45c603b806f095545be07182c122db01cc0d6516b88261c9a8b4c0e70956459e03b82c0a2cb3bec3f291638bde1a1c8b0c3890dc545661669142a2ab1ad431381fb0b1d1e863f087a09e5717542f3826c9c1f181c349c6930dc9119622e84650bd10d061098033008604cc7d14339868219d419c4de5827603ac261811a8b0f182423741cb8816161c70b8f2b083238341e381cb08011d7e07f86808e8f03ac08341cb8396384c2688e148e6b06e40ef405780ae015402c81c70ebe1d1c39a8ce78212001404b446180ae0154003800908c12ef634685748e9f0cc419386808b0f072c3638e1288c3025c88881068397106c70881cb01b6339c3a7841b1c22072c0708c8101b6339c0738def082e38342088e0f078e107c70b840b0896100c2be85891bca459c0d88ddb08b715c41f141cba2b235d420b8e0d0822383c1e3804f0836384420f8e170396102c5dd8bbd1f4e088c114822f045a37946ed8df91bde06c418c91550896118c22d84611902458467384030b0e458c2f4516180aa016413e807b22ca079a3a7c41f1c2e105c70684111c1e0f1c20583e10ae2376c2b2841b1c220164201874f0afa16240738de51bde06c413e81e922c207228b3c05500b209f403d81e922cb02643978764a2b31044707840b082e38341e38e1509c210028abc741020d1d3e20185a5094d072e8ab8e13082e38342088e0f078e106c708841f1c2e015c02a805908160f7c1f1844b08c615942b88401080632046ed84bf0afa16246f281b10396350c0a1814d1aea37e418c81eb0eca1d8c397874f0236001404c41cba2ae384c2088e0f083e385c20584171c1a0f1c20185891bca06c420d8e1108b62ef45dd84610b0e17a4036810503960b9c6fc81471aea03ac8ac8ce722c7022c05c41cb80ae01640e5915f021545863958758a2bf1d7c3a3515d8c0617a41298574a2b3350c02b80550896118c640807b020e444404c515789fe102c8ab8e1122b2383420c840d1c2e383c203806d0b52456e2a784aaa2b313fc8ab8e1100da102c8ac854f094945668ac802b029235d40a78d4301d605546fc807300ae0f6c8ad87310e86042417082e703be376a8adc4ff22ae38442318c8122b2112c012806d00aa026403d80b919cd456620584ff20f23cac8ab8e11029235d40a78d4301d605546fc805700aa01641ef844b08c632041f185650ae2376c17381090e8a1ccc3ae8099000e072a8abc40b081e105470790791c1945561e383dea2a701ec05a51518e5e02628a7c08101aa02e2375ced11e021baa8a6c67d0ce20cfa32fc6d70cb217343c988350dd5196632c865f22971ba48a4cee506c9451e11281dea28b0b141a382eaa2871aac19d514181c63c3a7d3c03d1f4d44fe56f851f15a944f625984e894d329a41c28b00a2773fe42b451398cba0d926a6c031006a00cc6a641ed841607b289bcc4117e215fc6275135865604a2899c7250ef2168a898d04909d144be34c8f8b1efa2002896c10300590a1611a8284a257020405b51298362071a893c68713e1449601e803708d53c2611a8f071e120da2891c2cf1dd1448636f82d51de9447e11e837aa23b1a8c08c819908e61322885c2d52215446e0a28128a233035c05d51178c361ba288ac19319cd444e3bd82eca2231ccc3a2510f858e0e0c1b3510d80da0b02885c39d04860dfa883cfa3220d442608c86a32201441e3e984f4a097412c1bb510581f20492881c2d5073e43ea880c347058a0c7a87fc35521d943f616a90fb847a0e3c1bb4a5582320c7a527ca5508fe293a87cc385103543de16a8680a1eb172c1b550f382ba1bbc37685c70cba0daa878c387101143be30d86eea1db0b3479650eb8d821632874c2d703fd439e16683550619) (ReplayFast.packedGroup 6 0x3c12375c5eb0dd62b842f685ef15ba486c571445fa006117c13746eb8dd629742e0870b15c617dc54487051f2a2b9415682bb1552263c7c888350ee643127e0c0ab0aba1104767846f0bd205840b283db1f8147368e692b08dd74d2c4f086eb26a71c145725351857643929a7c2bf206d4d2e9a5934d9c1e2b8a9a5c395120e24142f985f715ba482454446eb858e0e0c37553499e020d92904c69503ba1fa4904823f047600b4169810d06254d1e1cd85fe8dd74d0434e869914562b7c80b898f0dd64d163858ae2a6874b642c653418b7a17048a5533f8d6a1652375c61b046a0e14375865d267b0d94988c82d26211bae1c2861b046a1bac40f902715ba1ba44188ee325620d944f086570dc617bc570933b8b6243327e6c22b1f993cfe1948f3ea63314e498c52e787be4b9c1f15339808604d43935337841e159c99ac1b103910a76122829d209d07e6026802d03f2048a999c0db1fe94cc627d84e68f4f03b409d810687af17f43284003806a1e9c393800307ad4cbe06c906a88c3118402b532d85ce042a995c72f25d14ca631584a6a64f173c2ef826ca64b1aa4277532381b602da990c091011e17a298fc2d100594c76070818aa63717ec2f4416982d200b27edc1451fb54c6620a844f0f571eac1eb50958dbe425298bcee91e4a4c560b1815f1ef53b1e14580d91d8d3dde7bb8632a6270abc31842a98846100a150c2a90bbe0a82348c5a722a917fe2ff8690a62320e4377530f90623b8c85c530d8a2e146425985329a3f349c2618d1ea6173bc43ab88391e094c260ea81c0a14b4294236530785aa416a982d2fb032d46de2f691b6a607035c7fa5105a53a441428c530189664bfe2948512a5fb1f9c77892fb8eaa20da97cc66d06794bde2f791aea5eb08fc04952f3846a3bfa75acd271d7211cc75a4747825e1d1a978c1470656048a977c72f25a54bb62b38ac68ebf04043af52e980f64ba2975c07300de06b2974c0c101314b9e3008574a5cb06c40f352e3884a01e2970c54b0359118e214846307bd4b7e31584a2a2af036c05c4275804202e2135c26b0bae09d2129c2530bd11d4608d875107ed13d627a91570f9d1eae3d584f2a5bb10b41f152dba426077a96cc3c708420f7a96bc42b0a094ade06692b6a5ab15340d652d380fa0262968c22f00f14b3e0a980d703594b36110835ea597468c09252c9889e0f5a963c0f102490cb619683230d014b161148f1aa2d7011c8b552c38026006c03c52c183720b7a182c011003201e217ac30505ea1a02673c72f19cd4afe22b8098a42310bc90852bd8d521a9c202506f808e0f0c837430785ea077a043c11105ee0c1c3404085810a021c2f452bb89aa4ad222dc42d08b51ca60188728a57301ec95bc45101314ad60a49104a56710bc2a784aca5630e0c40452af8d3a0d1c7e786e89c1f0e5c7074fe987960f927f3cfe91fce2b442918a869fd33fa47f3428b85160a5c2f452ad81da0b9c08452ab808a104c2bf872525531d8c0f552a78056009c1f1807502214a96038806f07c64a8e01581dea54303b494fc13b020e3fbc279529d89ba03f4092529b81f23d52781c0711e054a6625584a50bf611ba83cc42120f12dee5b7857f16f5389671287f9067a08025fbd29717ee0edc603529787660ed45fa529587663022949c0891ef54a262f19288a5230d54915528f809601348a6528d81b20b04149828f228549b6024805d05560b025b9d26d179e301c1748b72a517030c5b0509b8c0e19a484d528984e649d4138528796d604ec5e2528585ca04e408452838ace2f42935c1031ef5499e9338c3d082a312a802d26b200a2f7a940c2e9225149fe09f8137170149f63a28106a4f703548955279819249de03e8096a4eb15742b19146a4e7034c0628b60a4e30ba44f1526f863226aa936d26d16ea0b8c5b6526d85ca0b9c5e8526b842a083c5e55269806a00cc5ea5267883a106461b526583623f52931c0c901a22d02673c74119cd4986018803516f1497e06c925d85260b0292dc303245549063169240a4b34964602820b17e5496610c820f17c149162129244a0cb1934832525796f6130c5b4525581da3fc2929c40f0e4548ae2ae8563245549462b38bbea49f011c0218b98a49b19c433d855f0ac2100c275523da49a48f45e2524d8a7a14ec623524b8aba158c11481dea49315742b083e2a48f019403780e101ce3afa921d24317651de63bc8724a48b157c2b084d10809490e2bf8bc0a48309f43b4523f86322e2291ec5391785489601c9224a4772f7c5c282e7182d48e621483e2a46f15742af8aeb15e61664577523590623b8c1b352338aba157c03180610b7548c660b83b7180948be5e78567181548b60ff833ea457089c0ef5229988631342618b9ea44f08bc1af522581e6020c7bd52238aba157c910c07500e616ea90fc4310c9a487607384aaa4370e6c348c6910dc948660b281610059433634a90cc9e8f3d1c27952178b9e175c1535215837a0b7a909c6031ded484607284a4a41f0f1c1f147ab8f561f4a906d1a302453d2e110820086ef050c7a542db85b6091c1bb520b8b2a41c42c6497d891a121c4be52098c020f6c2bd52078c1209ca875c6a721d61a02902c0df01ce11aa901c6bd0d8a1a02323c6470c7e17a2900c4410a2d47fe2588508a3fb009c0ef51fb8d56))) (q (q (ReplayFast.packedGroup 6 0x51b611c8f92a8d70e54167823d262e1fa40e9921a8eff1dfc3cd54698ebe4c840b5534b847a4d2aa33c3a120b50d4e166810f06a60c3aa32c6250b194ede15793b6a8c710ac1f34285900a200c4078ee30eda1c7c1425461855e184431953e1807a00ec2bd41d783ae4f82a2fc0a5031551760e182eea8b71274850539383aa4e4aa2cc2cd2881515e0da826ea8ab110423651f58dba059c12191f4a8a70534088545182ce090c831544f82ce0e340c3544d824212dc081544b8b4a45523bec77d1055512631183aca1f70eb487d544784ee0eb29f2c46d27ca11ba7c1cf83288b17843405443883e3d1a7c1c2d11f0551061ca903ea87f4c7c340543d8a92421aa1dc62d1d4550e630480ab228a0ee40e182ad04dd50de27d86a9227950d6355868f06aa1b3a8dac66b2369418e167906294ab1a8c52a54338b2e0f5477b54318d4e1632a17c3ad211d50b633686750d9d50ae1a383b88ecf1d9c0f55429868e0bb2511c60f14455016026804f0b2915de2f3826e86d315dc42c4285855e18441b494050509509e03b81fea84b033c3b4542382ce448a3e1c7c3092950861c790a2a83f06d419f541d836a07fa2bbc6030aed506e0b391dea833183c31854178a9212649c283e28e2f1d8c38b541585ae4e4a808c02900564042a09c447088a4c7c01681d30619439e34790e6a8231af40434369846a0da2a07c3950156463c7c9540d89661a02a05c52523d150260c683baa80f0b640165405831e0ef29fdc60f27f5500e1f18468a80307ec19d53ff8d6a07ec19f53fd8c0a1a4a9fdc4810c5d4fe61d493a0a40f02ac9f89206a7ef165c8664f0b85a23c2a9fac6250d5a163a9f9c0f302214efe90493bea7e30e540d4810f279d481e30485df22f2481c80e81d9093d3c2e11d8f0aa7df17542f38272a7db0f2c9f1445f84724efc30482390aba42a40ee845ea77f157430190a9277e4f8a9f5d14f030d3ffe7ff816aa7d300ec01b826aa7cf05ac079818a9d8318a41d18ec0a7c3462c9f08574a7cb12641f153e3a15243349f0c42d07bd2a862f885ed15414f7e014816aa18f1a548634f1d8bf63c7276ccedb1db23ba29eec17304e54f6e0e98272a7b305cc181826aa7af03e497853d587664f4e6ce81911a154f467008d079a0e365a9e7c0ab0315423e1c5908ea79b048c036906aa79710ec2844f9f8c1e3e7a9e4ccfd278f06446c753c58742090c1bd53c38a2a145c33f85e706f93bb634a8eec9cab39bc72a83b51bf14f069788123021e0c3a9dfc3c90bd14ef62e785dd08cd4eee1e483e4a77310ac1f153b78c2218c29dac6a70b1d3bb63008ef71dda15d20ebc1d700594c1e1ce9306a7670f241ef5093a1260de29d8c05b0f6a12529d7c5750af210841e3860107bd4eb60a78110a757013c1ff802ca753177428d47ad8f5a200a9d3cff505414e960a48124a34307ec8d053a387a212f29d0c2a31f5e0aaa9cfc1f505493e267c481fea73b11a4236803d1f013ffe01284bc9ddb075c7764785846a0b2c0f2831d05061dcc3c24f538c3e19447a98ffea11b08ec846539b859a074c9c95399828e04929cbc2431e711dc630b82af0ee14e5682880bd01160df27adc69d1da23c0437485c71eb54e4e12081f503814e468aa8ec5084e3f1c7948518a71f409c40f8f011da21a142f9907706d219749c6c5c70dd14e2e2f986850ad53e0e33f82d31f06146a8e8c61123a14e269c292190a2a145c25d9387888e00b29c2c4b9088a144a2c3c4410156161a9c1c4411ee54e0601583cf26b53c2e0e981c0893f127c785537f888a111c90c802d021a06129bdd37b0cfe144a9bec30b1e5609ac0b98518a6f7145c289866b09720c340e992189f6b3ed437153798bfa4dde11e826c8ee307943b8902aa6eb0e1411a90271f6b3ed47ad4fb38c4e45540fd85971f654dce1c286e3103e3c0434e8f5b0b8e47da9a4c81f0b8e4d229b8c2390bfa17a2765c15d0dde1bb42e385c50cb63b2a9b7cec522aa4db621384009f530abc7d4536b8c2e16648e853698dc61e3e3c787e6a60b186c05993050dd1477625991dca6cf059c16a837ca28f1824903914704e143c68d78fb521e140ae2cc902aa6b30b54774446581c2119286cc6df21b1412e36f904aa62717949ac50838bde420a3d5c4170f5513d609d84f4a0df103483752ab841e4aaa043c14d010d49b6030926ca1d7157c875515d8aba4572826c04f20991c6e30d871a8f2f1a743cb51cd87064732904c395241147462f79312a32304c48c846598c3247422e1c5c30cb13afe2e88ebea6b718949ad53658c1a3c12996c13926593f6e0258fdaa55b04e495652b9818e4ae2940c20925014d8e09b8106a31310448c45361826a467a8cbc20f232d469e10991a6a15f1524857469387321a4a183c227060d4b1e0a192c6a42315449085129841244a2923c5d1248d4a262e89288a31b05348c6515986aa456240cc6151031454e0609152a26b051c89a47c18d321f02400c69910011fe610f87f89eaf1b5c7ab44cb8796132a8e2c21d2389483e210920ea6bf10ac92451858d5a4612854c69521514d7621190449e9306d47a44f4388423d0a3cbc7971eb54d6e356920aa6b31d7c048816aa6af0e0c15791cc9a0f0644683535587120abc8099162a6970e7c8eb531f85a64c7a90dcf811f7a057c1be5083a106) (ReplayFast.packedGroup 6 0x19c4334909b18a31b3c3888545246e3142aacc6cf09f61c42712c6710bc619f42e8855f0ac63892aabc6710cfa0a4c147833a97ef2fdc5dc8bb707622ed2aaac6710cf615342a984e49c4b38948a64feb977e2cf45d680c9026e3faaaa9d1bb013e3dea949c0f925252fe66048bf9076e2eeaaa8c42f095516167c58f7d0b09553e180835e9deb501c77a554d8b6e16e403c554b8966422a992c04f009612cc992553f8d5e12cca9f55499f162982aa3c06300be1412356c6250d5a5012aa2c6a728091e8615787a128c1550e2d494308efb1df417752c580764b12aa0c69d201554fe025804f09dd23be47888ef00594ebe35b82d70d014b8e34685a7275d435e02784b30dba1a0486b85611ef601ac20141eb863207aa867c0f1219d3d9e02792e29ec73d9c7b152d98bce175c96c553d82ce3b6aa41d4830bba47c2a53c1e1294d0a1e0d18efa85030a1c2e38280aa770c7c41683b306cd402630b9008aa73186c3c655378a4e4e22a66c18f1a254e3625894cd1d960dac418938caa6b3e2c7be87c0aa67108c2024f618d3e3d82a1fc68f0dba1784223943ea88b1b74a22851a9f071a3c36e84b30a521abc7c19482aa633eb436e85150a3211142238533280e1ac434041d7897212ec2ea81d6aa5f03641605373814211ba7c3c5590be63e1c81351498d0a4dca3c6c78d2a5e195c8a4552f8dd2194c3c6552d8bde1b8a9b6c5950b1e0f349b65009a03207948048282aa57342470281911b313d8630a8f60aa53020c016540d8dba5032a5cc6610cb619541c29349a68252e49a486e2aa4f1a3c01d80390621075e223844103ad4ebe3568625275e51923d0c7a107794ebe9d7858eaa4b0114932520d872a48323f2c7e520293d463048f509e0f057421d8f070ea63e1477185090cc23cc2a91c81f204d482e30f920aa6a317f49a853ffa7fe0eaaa90c38514cd547e2f38466a993532454849778c32186c4bb551d82ba065aa8dcf011da244e2a8cc69b0dd944e637786ed0b8e44e2a8bc83521dd1e263ae8788aa2b166440c54e78b32539aa89c69d23b554461c29028aa1f188c78e550d870a1c4aa85c6092a15500633686652801542e903946aaa13011c0228584a36746cc0ca5507904e1f848e847798962057428445a18ef21682a0bd0a10b0e4824a0b5505884a1012a81c2af1f3d540635486cea9ff11f48504fd98bfa3f62888d1110e8d4b4621892d0a9fb0abc1de54fb8c1a1bba9aac34726a953e63528700a4cb082493254f78252048c35491a29fd73fac93c54f58fc21e4aa79c0eb0e51470611c82bb072a4702892c4390b993e7636f8f9c9e3f1b7478f4f1d8dba3c72811d0232249161634c8584a86f1494a1b4aa18bde2a82183c1b9060d53c609b8728a9df265c4d283f313150fae31182bb08bd02c621b84810c1e11e423a80af01620faaa32c6ad28c953ae03a94eaa75f47149d754eda08a4c02a49d3e90dba524aa75c06d094d53a630784870c5d539e305862e8eeb3edc3ba54e59c260644688520d815609aa799c6db0d5e1a042778f3302924832a71c23506c93e7e2f88f9ea9c30aec1d354df85760a92a6ec2bb07ad536e1c182eaa9b30f1c1f04ecb9dc63e1476554d7890e18caa6ac48d0be218caa69c60d0c5d50ce36e855f0c4e3c7a8e3c47f23c11dae3e3876a88b318bca198458a1eb43348e391c09d9743d428445f58ab217d476554d18bba11ba765c6d70c3608d42e64a81890e12345404af9891a26fa411c11915f11c4e4118ee51d950fae1f58712a99f08e431182bb0545533641688390f2a1f7425886e90b8a1422a65c623054953262408ab0a98f034c39154c18c3653028edc2cb23b5531611c82a4a9871acc313858e8497092c12d85e8a98318644c554bf8606062a2d5c61f0b2116362d586b30c3e0ff42c652f38c364bcaa5ec0a1088611b28f1c23d23c552ee0a18126a1bb02cc6894695816643720ebc69503ad52e69a091f6a1af157c86b51d98c4e4762a5bc61f0d6616942c654b3803652caa5ac0fb0255524ea498fc0a107183484151258bf64492a59c05f02213cbe1158f2ea5b300f401b846ea227444c412507d9dee4b6483e50d78966435aa58d1a3025552be11c91c0895312a47bc54ad858e0bbaa55c6050dc9452e30d8235229552a62599120a94f02b415547218c3a10dc39054a58bbe09c2a51c5fd04dd52860fa833aa93f19fca0384450a3552761ed83d2a70f4e149c38512a9370594223851aa93307d49d054978c321ba2a4ac5fd04e1524e2ef8f928b0b184c2c2549187ca10d258bc0d701712a6e54d8abb09022c5a4fcc9f91389523e16a948d82ce3ba2a45c5291d81501e16b9406a913453c15254878bce1114223901d005927e64fc848113a55216357868083af4f840eb42f985f21a02a41c4b30a52146a32fc619086e197a8f8c6af23e14f269e48deea687187c2d293431ded51eea3d89b9071229d2a40c0d5208551fe16781672125170e36985c2a3b74d049b946638dba188c78f45c98f2217222e1c5c30cc6204c41685c99066476a2e1c5c90b8551f61c69306a8f70e141c189faa8f305dc2364f9d8c463e729b8c62326e151de0558186a8eb1104980516780e2459aa39c6db0c523c7a94cc39528dd4496035803d006e019494c9124a8cf0b3c1c69466a8e3193c235546f8576)) (q (ReplayFast.packedGroup 6 0xab415d8a9d078229ec4d391cd14192a76364809c8783268404e83550ba2178c94881c5105209cc1378b09168e2f7c80286cb0c9e1c3c62783c1027e04ec5e4817b17090f064148c4f1896106c0668bf3008a00bc04e83452a4a3b7434385f70781273e54b8b1893430e3c2f1809d0ba24a44139411d974e2ea41db8ba4813b2a744d0809d251e19f43348fd7062246e401b8927023a28344fb80ab0a42273a08ec829013a2a744d08bf7038a4a3c7eb91b9006e158c2b0923b1c4a029404f802d023a55328dcc09d134244b62f185d104dd3f5e5fb85e30ba22e1e0bf826e969b2e1c5a681911749389633d85e30cfa17442b1856104de05fc04f81772259268654e8829038a26847124eeb813e09ca712ce250c962f22712cfd70766192c60b49a1871e071404e89a0953b07142af85631c4a2a747754fd78c96308a775c09d251e071433885d90bc2178c33e85d106763bac7eb83ab203a4c5a7ebc1c505763892775c17d02e24d649b54e259c4a174404e85e304d9389604e85e30ba23f5a5e9cbd318120b9c5bb48c78bb217442aa8650813b19c433488c70d9e492c04e83950cd20d4a04ec1c50ce219a446386cf0c9616dc925803b251e19f41ca830f021a0272463c8c700764a3c0e285d90ba21b1c328870f24ea095c71248c7838a2c544638be18aa246fa58ac6710cd2192436748c7838a20a446386490c9e48c2463c649179120a60e286710abe19a42cb8af5118e1b3c278870f2ad23bac23e864f23722f849218b15237e2edc5da83b1204e20a438e8540a487071433485970ce21b3c3878be100764a3c9b9842f0ce219f42ae856303be3d049238073067e135c0d6924297c319c42cb86690d9e10bc0e2864f0e1e19f42ae934f1e820cfc26b855f17c2557a9a7c669038a193c33e934f2abb0e541874be1aaba0edc5fe857f17c155765f1857f18194d3e0ce830917ed46e60e286710cd2165c4638eeb0e1e1b3c8df81c50ce219a42cb88c71dd6193cab486cf26be48bc92883b7179b2f342b38bfa9fa302ac7b64eebaad2071433886690b2e231c38786cf251e17642e886512ac2052477584d71fa24d7c8dc4fd1807608947e851b98bb217442cb81c50ca218ac2af856323722a7610f8a9ca37348bc2cb9267062e3ee48dc44d78abe158426b84049dd719c42cb88c70cd21b3c2ec85d1038a1944ab081492ad21c3c31583170abe158c0388077081613f421584251dd61fe40d6934f237248ba9a7d5610cfa19a493a8257258e0c3a8dcc21b24d2494409e8bcb008a46e45ed8bd701a215fc2d051b98ace06c461b8c3501a24aaa5e5cbcb0ace2fa2775c5d90ba2165c0e286510ce219f42af85631dd53db62918a929dd70cec54ec2bb03fd253e2ae894f15392686338867d05760af412e87fb26d60cea04ecf7b0ba215848dc809d1dd5231e2e889a125222bd4ab485e31eda231c01b826e9edb178c2e89027070209b2463c9a106aa4a4440f8f01269e17442ec85e3111e410443492b11eda231a9a7d34f0b2e17440e285d913420d543289247206d4d3e2cb85d1038a17644d0870f0ca22bd4031849b266b249c54b5013885249224d0c2ad068a2bd41aa9013124a2682809c55d111e254c1c48a77a026409a4d0d291038a165c115862b0aba1c3c9a7807108160aec3fd90051342168c3fa875b2aba3c3c5d89335176526860e28af506aa1c3c1a285d90bc219f42e885f30d0a4c5c1e0c1c505760ab41e089fd14ee47344d043c1855a55ac4de8389078155ae156838507831b8c415871f03460f029a7d34f0389558e98a837caac319c433e855f0ac60cf43fc914ca6e70e547125251a4a22ec2712d43506aa19a433e830f061a053c9b982251c4a0afc03c84fd258d4dce33e8669061e2fdc96791bb02f205b47664b0f8a3a2c3a9b5c5e30ba209bc15d83aa9613178c2e8826f05760af43fd478b8aba157c3c54a9d8a3e249c5844a97952e147c54e4a97960a148c54b4a038bc217449b949278ac61584ab0478b9406166450441c58f161b243c5835925220d541ab95630a6e0d1457995690d961c342f685d90bc617442af923715ea249449489eb124e2bbc4918bdf189e0e2434291630c16071441388250fd61fcc3f0877b0ad24dac317863107aa105c4ca847d055a0acc137956b0b0616040f083e9054a10d406a8078aad7197434f82ed02763d1aab4c55d15d50bae163838705d5559e2e8866902fa1b92ab1d09b0e211e2e84d878aaab715742af929780e201bc2dd478b95ea0c5c579955b2ac655943c5860b0aba556cab18af315d617bc2cb85e10bc6174434292970f5e4e2c2b481c307aa09b41c0952d104e1f84317847d08ce113c54952978bc619f42e88669104a409c1c083b1252e09b41388bb7249605e418755658abe2bba3c5c7110f162bd23c4c34f0f1244a23c5c60b17ea157c2ae86c71802165c2f185d10bde18c440388050f5e3d9438c9565086216ec114826d070254b4329858108221e2aab2c5970c1617bc31888050e32201c3d78bf50d8e30045ff841b0f17050429b855d0b2e458c27c87d50f160d3c109938b15d5558e2af855d2ab62bcc2f085d11f8a10c4213842d21361c442338a9315ea2bbc5598481187e0fcc2908c49159e149456d5561a4323eb2aafc1a3162955760d18b1298a319c43348c50aab7) (ReplayFast.packedGroup 6 0x32460d825d167927de149912a92a325445fd89a7819e032c1d88bbf167a25be0be8c1a92a30d1433e866904ae096493a8c1b167a0c3c1d980cd177e30dc0a5894f8aaa3ee2456c22d0c9616ea446c3b717f51e968268c348f17083418c81e68ec31e947c545a38186033c5aa43618bc61744775409d986606340c78b4a800702740018a348693157c2b1821f0401078e0a98fb8834f2c745db400380060ab484d8361070215740f189eb15ea069c57541e3872a0d820d3c34714ed000e04e894f00062d1c4b783a8800728245f285d9129e0d842f085d1000629ec1c689fd0a3e47d44fb4003915a0d844a78a0917ca02740f18c07034e000c1a489a6834f165c0f186710cd22ea4934400383c61e2c7e8809d180e165c338855d0cd2168c0018bf504361b3c9af8bcd17f6106491b89510c561c3c89981a71625168e2cb81e30ce219a4367935f02f6165c2ae8dd5237e2ed45d88bbf12a210640e687610eb61f5c39182b30b451e2e04e85d90bc6157c3c58a0b0e1e27f45f38b2280070edc067821903c6000c6288c0b08323f44446878b0ed13f460f1809d0cfa19a4603831098a319c42cb866917534d7c36740038ce2165c0f186690d9e4d7c0f18c0b083205fc0ba8b37175201f495f845700061cc2619cb8903262d3a603c5e30bb2157c5f3cf0d1fbd2f961b0909b14120e545064a0992de28225ccc0390ac6158404480f300592d1e2ec85e30546223c6194b238bc617447e8826e94f71c3c91b4a09868e078c04e89a7875230224a7c94f12df0e3c1b0494f915a02741b081e3074e30241a3839512dd223e2af8563044608021b0c3611832078c603888f134e253c80f9064929f02740f1894f180e223c4459064929f19f4603855f0cd2253a4d3c09d0751223e025804d17c90d860f1855d06c2269c00d805f206a223c0888b72934f0d8484d89a712c628341c1906514f5269e1c48b4692f72e345d1857f173121a633e95270cd2554a1b0c09d0abe19a40f1867d061a3c3445685d90bc615741b08063009221a4152909b05763f1462843618cfa22b42f1836106fa548445683612136078c33e95270cd246ec7bd809d0abe0c34786830f115a178c2e889a7013e3b341388293219e30245f3831917290d8604e855f0cd2078c33e830d1e1a0c3ca9385d90bc617440798f7b011228244bd83610dca0ea415589a692f7078c33e95270cd20c3c0798f7b013a157c1868f0d12f52c7691f8bb29413078c33e95270cd20c3c0798f7b013a157c1868f0d070a25ee044809d0bb2178c98a897b12b30ea4155494f861a0c3c78690cf17c922b604e855f0ac609dc10288ad074e2f9c0f29231129e30641c2909b1645253e2af8563013a09dc10288ad074e2f9c0f281e318120d1c504894f07322c8a4a7c55f013a158c13b8205115a0e9c5f3855d03ca2c749ba9230915b19f4774855f0ac6027413b8205129e09dc04e855f115a07944ac931486ff178c33e83ad06fd2f965c9831917c948c653081e512f53f5e35086170f092dee03a807706bd2c7e5bd8b8492a72f045d9857f17911f962ae85e10ac2421c1f241e38fca078a4a7c3ad17cd1f962f0855d0ac249241f28429210d078e3f281e305fe48aa0f1d2310aba078c4a9870b0e1e2c7c4a78b12928b106420f8c3883c7078c04e895b17962514463857f2ac9256e2af85631e952516918870f12b6013c7eb8944a477157c2b08402928b3f9c49389451eda258a7ebc5e10ba2157c2b082a908cd312e2018c34918f30d42b38bd68fcb231c92d88c724621c2c3f285e30ba2312c327826c989717842e891b902e6119c602cfad1fcd2f7e1af822b04d9231e918870b03c619f433488c706262f7a5a3c88b070a2d1a5efc55d15ea2bac4f583892506306a463d231013a17842e8855f1e1a231c3278259057611ac5778a35132a2a4c0f28fd717dd231e91885e30e1600ec3f28f9315ea24a499a47e58e1e48c20f1c6cb24620d142ae895b0e1e078c1c08aeb15ca2bd43f2902683c7231c0f1806b00c6256c36492431845231e91886c900de08ac6028bdf18460ed45e488c71e1d2f7e3649231189e30f42f185d10456089c13786c917be05fc5c24bdf8d9208845f9804504563014103806f082e00d4315809d0abe04ec62587690e1e033c7878bc883c71b2461e8c4f082e00d4918862b013a157c2b1820117e601144ad923b248e0e040f1835f2a9e0b8417f8b8517be04ec9328925017e01e20f1c045082e00d43648345013a15742af812d02a22f245758aef146a2bd462581e3284a29da923c55f013a158c10086c917e648ec2f185d118464074921caf520ca548291dc09d0bb2178c2af804929be22b24adc70b246122b6456895b03ca21a2918d09b0e2217842ae85d10ac224a44928af5124e2b6c2908a9301564f928dfd251179146e62f185d104e541962f1867d2ac53f5e5f484511665312e57781e514692a762ae855f086241924dec14725864bc204ed09b013920a659e8453186d027604e8af487830e0c53d41c587120e144de409d878200dc04e81c50bb2174454e882904ba194438780e112522b9481b849b1ed920a61e08037013a20a46118389070a0d545a3c5d90bc219f42e889bd111e4c5a584c5e30ba209b24d0cb391836114460f43c1838a02744d0929106aa0d142f185d104de)))) (q (q (q (ReplayFast.packedGroup 6 0x15e02b8bbf0d9a055408285e30ba20c3c0b882708e77015c3d346cd80ae05bc5df405780ae030c4a2405782aa302c09c80310abe158c1d983b7183630945fd825702ee1fe45ea8b3d17d20b9c0d880572a4907b62ae855f040e086c10b8c3d17f6193421885ba82ab1cec5fd81ed177e033c09b874d00621b2461e821902aa2e5c3c38fa30fa61b2c61c853b09f105560aa87410e8d07b639d8bfb0d9a07b40aa872f02de2cf4065809700f625169998b5a8e771b340aa87410e762cf401b808304b205dc5ea8c1b05d205bc5df8137021203a40758f7b00962e5a39dc9450e7607b40aa894f177e04dc673494f82a2253a4a2c1ed01ce1b340608ff516b51cee36682e124562f541748c1b0e7603243d3c171177d1cee0aa872f012e0014365873a8f4b0a4c835473b85c248ac5ea81ed153a30f410a874d1872251409d87288d9b05543978bad0d9a2cf43ac873b17f51d6606592768e771cec5df81ed02a22eb40aa87411f7215443d38c388e772eb43668b3d02aa1cbc93c46cd975a1b3439d474d808a282c4ad8be88d9b1b344b780ed02aa1d0408482e105d248ac5ea46cd82a207b4070803702aa1d6c09d812f18722e5c2178f211fb62fa411386cd17a91cee5df8bad07db453c3d241ed82aa1d6c01881ed17d2011413a83ed17f6082c3a68bbf026e1d6413b827d16b649ec4a8874d03da2fa41f68bfb0416011439d80311fd525461f68bfb03da2fa4018804502aa1d6c13a820b0e9a2efc09b875904fa2d6c13b90508eb330dc3ac873b0ed11e960c78b5a8ecb114c04d474d82aa1d6c0f68be904ea1d0439785e10ba21d3459e816f175a559c2338fad0f4e25447f3474d812a20a404d43ed82aa1d6c0f68be904ea1cbc3a68b5b07da2cf403d809687db1d345ad83ed02ee2eb40be818f177d0fb612c8bd503da2fa40aa875b07d91d360aa875b03da2fa413a874100921d945ea874d177e04dc3d2803701023dec074825d18360ba408447a583da2fa40aa875b04ea1d943a68bbf0e5e2cf441490e08ecb01240aa872f007648ac12c82e1167a339c93b812f175a4a4c5cb474d82aa1d6c0f68be917aa1b341f68b3d02aa1d6c0f68be904ea1cbc0b88bad10524b4a366c17d07db4a0460d4275986e034c06680d117f62cf45df817d04b2306c9408bd482ab05540f6c95b065230920aac15503da2cf2006d1970afe00341fb41ed806e2fa40f68b97025e0fb4018804504ea1c8c082867b0cfa30945898bfb019e03145df8b5b009202040b7926a84eb157c2b0840b04ea1b3461e8413189509d620586710cfa19dc2af86690eca30e20aacbe903da2e5c09783ed008a00c4338867d0cee157c334874d04ea01d40aa815118722efc06487230ecb104492687a48e9b02fc391873b01b603945e6473b968e30da13acbe903da2e5c09783ed008a00c413a8bfb164630ea13ac1ed172e2c4c61241ed83da1cec0a38c25134e09d45fd8765137a2cf43a68b5b052602dc0108122937b09d45fd822b028e07b4082867d04b2097478b474d8e7630944d3827517f626f4205814703da2fa40228031018204a427e8c3902761d324dec765045626f23b2c55f0ac201c406c80e701be2d6c61b8b3d22a611cc6254275828e07b45f48045006217642f1855f0ac20ab41058765054a048c0108ba904ea01c406b80db08062efc61b8c35026e494a13ac14703da178c2ec82ad0eca0a9413a8122975302fc05c47658eca02fc06580c5167a44ac5ad476597d200c43648c3d0f0e1d9453d49a7828e07b45f48045006209dc4d38bfb041609f45ad8123004202dc05f80d701b62efc61b81370e462d1e20d92670d9a30e24d3c277184a07b4a23822b17d200c438286c9134e1b2c1608c3d187202fc09d8a7a8eb318b43ac49fd8aaa06b23b2c13b0d9630e23a6c3ed0e4507b60f6832b18491386270840887db083c3ac41ed862e2fa402287650e9a00c4338867d0cee157c3348b97068604bc075811b097e2c4c5fd820b18762ea45918071017e27f4826872316b630d413e83ed03d92c8e5a38b23179b2d6c0c88bbe975304bc075811b097e19c433e86770abe19a403a8155209a30e46f28c3493fb19c433e86770abe19a403880bf01b641344fe8722968f2c8c5df818d1fea2eb2591c1ad0a8e152c61c8c370836531a589cb1316b62c761498ede962706445df8c3b02a2038c96a4a7b808a083c3914a0b808a010c5f4832f172d1d663648c3c869f0d3c50583450ce219a43ac86ce94170d1433886691413054c367434f81c60d3c13b822d0c960b021a7c34f025a04f40a08bbf18721d662a98fb8869f1d641a78a09041a01145058259167a00bc39187150e5e1cac0f38007012d282e0228bd524d206c482f434f869e0c5c18c90cf172d28262ae855f081622b42058c3d24ce2514073864f22b527f661b840f18690d3e1a2830f069e0c645cb8b7917aa0b9c09c9261008a1d6493289a78aba157c2058787115a30f23c3c40b128a104c26bc4d718690c3e33e866904ae0c3c93a434f96f204e41068bd503620b9c0f3872b0f0e0d3a4a8c55318711d66106895117aa06c44d38bfb13fa1d645df872b0f16079c5cb8347141203c407c8b79175a4ab43a2875d2251282618b831921562e5a3acc9fd177e1d644a88bd5036244a48d382e316f205ec60d49fd8766) (ReplayFast.packedGroup 6 0x29142798b890a9648a439f4a458002157c5e28b631802152c19786cd245244dc22b8a94948300041ea87cd8bc2174423744f38a6e032c06085a300a201540008555169e2ed45e0832f0d9a0f0c261895307ee1ec43e684f29417151c0b080cd00020f542f085d108d62e6c61f8c470986000439fc4571509151e2af8561081105865958547167e05845a285a3165e02fc2a58b41018e2c9c7fa873f16592826076896f884649320b0c547167e157c2b084090a8e2cfc59585a3165e00041ea86710bc219f42e886690e7e2cb40b8846f0dca3f9c0b0816521ad1cfe05f819316762c9c4a88b410176034c1498b348a8f1cfc00083c31656168c5978051168a25bc5938a091682034c59a86cd1666290450585370a8e2d0c22784c30f5529065948b2b0cfa19a40a8830f166e5584598831105ce49ba505c5a30fea2cba504c5a3165e1cfc02880551412112c5958b2901d646640004a0996562ca407592111686130c27a496f968a168c59780bf018e03145a08b350a9606b419786710cd20544504473f9656168c597873f09862d145a185470b462cbc0a587f5817e06b239fc00107861cfc5a08b450b462cbc0a58051017e000498c902116851cfe2d18b2f017e052c9708b448b471cfc06485a301862c9c9318b3b05263f2239fc0d10fea168c39f80bf13ee30aa3fac5630b46030c2af896f0fea1fe45ac47f5818625bc4a88b5d0002168c1978b6704b22d442b3805500a62d4c2bf859f0fea1d6c99b49bd809a0d247e69560934f1a74165938c92df02047d785a292a3157c2b082a88f4b0a4c05b432f88620cba2d1c5a3229e1e924a7cb5d248a2d924a2cc110766307a456d25904b24012446cc4f042a2f72414c4eb0a591fee97787228fcb1e1c13f924e8f4f15742af8b150b75071e02581c68f4b033c0648b348f0f011c0228bea8eb31c4c581474d827a304a3a5cc1d0766303239fc0d125151a4e2ae855f115919363d28bba89c3032c76e44d78612492a000c00120261f9400044958ce219a43674405825e53ca1f6c14503590cbe2ae855f0c9a3f1213fc32f12b509d631585ba83db1bec29841558be61a147c64099989211cc621407d809603e439d4001800205542a28c3a800300040aa85491875000661c8275177e055429b800116f2157c2b08c370aae106c068807d175a046c0b98b5b167a20a497487370f6a125423981ed186a13845cb407d84ea2efc1f6815504ea2efc61b80d11872106c09f853700022de459e882900fa02640f68731172e1f4496384bf09ed09d60aa854d187505560008b7902aa03c40a1827f04ea113401c892708091136338867b0096013c275427584fe30ec26a8155972e09d40008b790bc219ec0b685190bc217443348154880b00e42e88f7b0222280c3498fe6869f44fc576427f80022de49638b9704fe3eb40b6827484ff00045bc85e10ba219a413f8bbf02ab05e40bd815484ff00045bc92c703da2e5a13ac1ed177d05562378154842f012486a42138c9e460a0f6c00116f206340c88bad02362d6a0e3c0f11ef505563728fe6823701245cc40ed8abe1584a9940578e5e49da000c00102aa302c082821704262fec1878bd48003015c61b8155181604e40008b9701d6046c59e81c702121d14076875d01a609d45fd8be92ac20d220e3c15518160b9c1728bd504c6306a08dc001172e03ac0218057186e05546058139020a00c459285d90aba174406680ed02120b8417382e517aa0c3c7a0924b17f62fa48a68c3d24ce194484d83190c5a3b745208769148a113413f82791f0d03b60758043186e055460581390062157c2b0873f0e8a1d2c7d1840b24ce103c61a8405097e046c18b8319111e2fa2000c057186e05546058139006207b426b8745069e00045ad80410e461d6c0768bd505ce042400481c68e77158c2b080372a5103b602b8c37069e00c40f68155181604e40008b5b00821c8c39784d70e8a012c2b1856100761cec170810901d203b40168bad01062cf441492e88e770554082830f17f601046058139006215747a0924b17d2490461e400180ae30dc1a784d70e8a07b40258155181604e4018855d0e762fec0008bd500764a4c5d680ed02120b841728f412496306c5f48c3d04c629ec59e872f0eb1000626b874500ae30dc1a781ed02aa302c09c803105ce042400080091fa91cee0258155181604e4082830f17aa0b9c9568109175a03a49498067265e555c091434f82aa302c05f80d3018e03340688bfb16b62cf45df834f01022fa414780b689af015c61b875d09ae034c063827517f62d6c5f486cd843e0a3c3fd44d780ae30dc0f68155181604e401886710cd23e8c0238c3509ae109421386ce89af00c402b8c3703da055460581391f46011c91d8c3483db102c20d840f09ae30e202bc155020a19f4334955d02aa302c3668bbf111a015c5d680ed02aa302c09c81ed02121d143ae8105061e2f542af8563184a1fe48948be88d9b055460580e50d9a0d3c5f483492ac205144fe46cd80ae2eb40768155181604e40f681090e8a1ccc5fd86cd0eb22cf2366cbfb02aa302c0be83b1183507b602b8bad02aa302c0f68139020a00c42ae855f0ac6158417382e517aa306c18781df2496098c5fd8077187a2cf406592770e6245ac625405782aa041433e86690d9a015c188873b2511)) (q (ReplayFast.packedGroup 6 0x15441c288ae93ef00ec01e85fd006e0e549f493ef28e126f611a95389097004c88b86e90c32212a44cced121dd1f0e1c793e88aa300e401d93e906160ab41a28a76880b1a741c291da8723183431840138722154448f8405200e21dc3438013201a24642a1c60d0bde42043714405a00e21dc1c08387260e22ca1cbc04308090e461c8803b007a1f0c4854391913226f41c8839711650e461c8901b123e21dc1c49026872f004c01b803b0472403448c860d0bda452448f85430c0e0e5c1c0826f10ee0ab495749bd903e3b4400988990d3a1ba4009861911c925460219038929f15647f048f9831e343a3d9c1931afd1d466eb82e91bed15e66dc91151ae9019e20c91908027249400988ff0e0e1c0c482851f123d004e381891f0e0a246403380650e0e24140d181ad002600ec01e87511d822264091916510ee1a3c8f788f909661ecc84586c72566233c2bc848d1216377471585671c351d46032801700d61d4429486fb08022394255903091bb068c81848c787423b6a3fac68b21391f0e34690a68f671abc89e43918722150a3a8c065002202e2326c68d0c9913be20184ee8e7f1adc34782cd2819193630193e08aa30e6c2a1c2390c0e40721a7c04d0092179c2ee82aa86934ba423987c281ab0d3c63a80d5008a36348c386090bfa180c2a88db30c9a108c2a18daf06922372326c0d50c0617f4304804119aa461ca6c8da90c9a36bc06d84a68c9b461c0228d8d01aa17f430185511b6618241a78c750692114446e45518446109c2c485ba869f010466a834f24f5150e21184211b5e11446d4434f80823354022834f1b1913ce21094d881ab010466a80451b1a03541a7c2991b4903560208cd5069e035406c806f008a363427981fd238a06ec13744f3808233541a780d71afe03646c880451b1a369419483b71b2d0d3e0208cd5008a36348c38ba1069e13ca1a4c3490c5a3642279c0b7004a008c045808d0b16509c201434f808233540228d8d17422e7c14e80b8851f0a3c16043498c5601146c6804119aa069e147821f2a5d05867a690e303f9014675584731d4d00262d180010cf619f42ae8669001201445c4817902de05f45b481031726085c5a580c502c22e3c5d1825917163c443fa416180a2031c0628b9b065e2e3a028c0090b4602fc028817902c2069c5e180c7169e27dc5dd41a78b460024028817902c205cc5d2809d0aba096400083d502f20cbc8df867d02e6178c0bf837d1772174433486e50abe1b3410b895112a6043453089ff070e2c6a0b0c00900a2168c0bc817f176a03140698b4f1786085c4a8810d0bc6174413686710cfa15742af925b1e82492c19f81a712a628ba028c0090b4601440b7817702c22ed4062914f169d05862d18bb916d6002400083d50cfa1574334825909e62ec41898543169d014600485a30cf619f408182170e7e19ec33e810302c2002401b8051017e1784334817d2ace14641a480c7018a1ecc2a8842f0c9a096419789bd1e2200041ea855f069e3f9c2258a031ef6013c58f804f000203ac8cc8879183a0ba45eb464d83262e9a1a4c67b0bc214640009567042e01445a480eb069209645aa92730aa23f9c2259199129d0d2610b817d16ae00dc33e85630ac219a478888c682c3002401b867b0cfa158c2b0866902c20964279864d02061d440be8f1106922d245ab88c796a20ba443c809f00590d2633e800902c213cc326875102fa19a42ae82591e22000406387b3065e0d246278b8117ba30843fac56724e11ece0c98bae869300242ae8259000225bc076832f06922db492b92ed17090d2600083d50aba0d246228c1d17ae231c938434981d60d223a8c5a30e7f02745d2464d8aba096400083d50cd2168c33e816f02ee2dac5d88b4f17720c4c2a1c2e9018e278c5e1832f237d13ce00485a3017e19ec33e8217020605bc32641618b4605845da8bc516d6034c0758bc312a22f041a4c4c30691058600485e10cf619f40b795670a32040c10b816109e62d8c261854289e712fc06380c517fe300407684c317f9058602a84f30a86031c0628bff12de05822a1cb5516ba282493944f38cf6015433883e909d605840628b4901d60d245b14217806e158c2b082168693015427a416198022dc4075929f159a147c561400982c2032c2a187f512de03b40048bfd171e3004261800107aa17842e8846f0e7d00263fa854312de03b427981610182168c05f800107aa15742af832f1416002418b83491e1e2e245a78bc51792254c5e084c317762bf4149925120d6095c92d81808013282c27981610182168c05f80090d9a3c3c5a7400994161fd4197854312de03b427985a300a2015402980bf000229047878bc51766254c5e083c309860fdc3a887b300124aa2520ca0b09e6168c05f8f0f1711282e3fa832f0a8612524b7c6710cf625bc27547f589e6058406580c1019a168c05f867d0cd22f0c5cd8b6117fe1b345f78f0f1822558418c81ad02962dfc187831117b60b9c4d545438a86058406685a31786054c27987f48a8702fc279917d0a85151e00083d50ace2f2c91783191715150e21784f302c2032c2d180bf176a193c25544f382c2168c27985470aa2150c5e34547819a168c2a98bc289e7058406685a30ce219ec27984eb09d225442a68bc289e7058406580c10b4600042a38a0b1482) (ReplayFast.packedGroup 6 0xd48374847809a49b238dc69d0e35205e1e592dc8ffb1c6477182c7235e17041b2471d874618a487145ff8d364d2207ec343067603f49cc447f82ce205a22ac68b1ee10fde481851f12410f8634586e483df24a41f081ef11a10f86850886683df241c47386190bfe1b4c027804d003e0124031844b08fe10dc1f0871d207a348c68e8cfb16be345c3dd87bf0a6611541e1840d0ffa20d425f81b321a243bc7c583f7232607ba38ec47f00961c7443081a31af51c7623f85230c3206447c88835106e1efc38e91c70a8213c42618921009e012c84e88fb107b199433584ea8bff241c43385ff107a148c443483d9106241c2ff8867111621e4423853d1122017c02e85331079211e483805f00ba229c2998847035a38a2453c5ff10ce220c4458879112312cc4688ef3112205641c38ee091233bcc0b388b49117241c29185fe9107220c225801f27c5221e85088ca9107219c85088d090ef11040b3930c8bff21dc2ff892090ef4d1c433801f00c61c442fc857310ee00ea41ec1ad107921de1ef826328a921c635484ea890710dc24180af08f121b685088d690cf14c442ec85d120d218e6d584731b5d218602f805d0359211e024804b108d217602f805d035a239c024804b107a211e29e8d23032236ba41ec04f009220367148cef08e6388a123c5391c5105a6008824702d10a2e1458ede8ff703e49e643118d1e0c423f8c0d71e1d138e0a3929d0e9e048c09484e323451f0e7db880c8f0b00447a28f9a898b1864258843b098a14e423a4721a08e02ec05c84ab094a022c311931a8da30044968464d805e1fea2c0c02f019a1c922a8c227060647f48c644df882a00d4068813d0e4511de1e192c886d300bc060871486271aac36742d38b021fc423a427b867243a419e42798d7a1b143af4213885e084a0dbc4370c1e11d2035c68f05a60c4a034c48d0902294a032c26b04e206dc0ef403d8022127c843403b8bf216c45de4039867a1fe419f40378022012c7fb4017804a110ca5e923908dd004e2e785df04e50046436801300ca01a41608011072a4fa2008c785002200dc0088017119221b446d8013108e17bc41e9163104e1f84a30848711aa1c1c2a8403791be005e009806500d221b416080370076182496c826e802b541c8b1401191ca004c436801110c21204307878510c617dc21b806500d6112c2538551107a005401d806904f2005c13d88270f7e1f8423a862f07d2165c1b4946503fe21742bf8e32802f20f401c803b007a38ec6af82e71cfa1b242a88013007a20f401d8e3b0072357c1738e7d00021b6c00a801700d201ac756847728ca4fd420081fd064a1b1426f44778026005400b803d00d201ac0ff840310ba392c2bf8ea484f717dc34386e308ae09ea1b4c013007600f42cb856706d109e6009886d00222184240806500d6112c2538037007a3aac22b8cba80230044436878512ba17dc41e90f1117a0194009886d00d20b043e1401180ca01ac436844b094e004400980b70076120413c8477016633d223bc86d08ee004c032803900d20b041578d5288ef20f4436801300ca01a4173847705820abc72b447788ee21b43c2801300ca01a416082af0c9a252c36485671cd511de436801300ca00f403482c1055e399213cc4810be20194035886d0896129c41e8039007600f4368868704f21b8c13d84571c760ba46af427b807200dc01d8c6705d2323213cc4810be2187421b806500d621b422584a70aa2004400980b7107a00540348827103e1efc3f086330c5e165c13d847716be0fa4390946504f207fc67d427b890217c40098039002a00ec034827b04fa1c845f68c2916fa2f640fe832905ce303a2a8c55110da2584009883d00ca01a416085510026219c3c2896322c6207c78092b10f86231241ec86d1106004c41e82af00ca01a416085511116004405b887710e202cc37d8d0090ef004c41e801100ca02dc4368883055e01a41608cfd016621c2436c5510e0a2492425c23520111e16009806500d20e6c9f4870b058101460288d188aa3004c03280690f0a0b044258551123d2166163914a8f0b21b42a8870b27d217f4156901d0c96193c3c2823d11811e1638588590c3615440098039002a00ec0348877110e401c18581fd114e0d14812869d0f0a255243bc859046a186c2a882c707064ac48a587930d2e1a643b98f5312a921b642c861b0aa20e041cd886d046a1e5c4539007110e4c44404486d8aa2400242cc01310b221842a8870b10c52166009806500d218ac160855110c6212e1cd93e88aa3212c80d855090a320c4a7d45518aa22144418871922c621da428d4fb0aa1212e42888b30aa217bc421c3851379154648c8039007621b4347900f10da00f485485fd109617dc00988af0aa2210c45d861b0d0a47dc34e90071121154642585f7072a00f48548013203a1544118953910b122be1c288b290db212c2fb8851115e54442fe88cf0702407411e838910d9233e4578851109617dc3718899103d22be343887690a3004c428484b915e2464467803d109617cc2b9890a909721dc01b803b0d0e23fc42588310e321b8c1c093ef204523fe00986990e1e2144482891121e2147c2af861f11664e0c47f48d98c3e550a457c013007600f448c85fd231627dc42388d90d0a17cc4ff8381071640a445749ff9df2))) (q (q (ReplayFast.packedGroup 6 0x312609b8c489313091482782a492fb18ac4be8989130533762078eb68843013c210807899b31b6c09286f52345318e0268c629917010466844619916032c2304c79818a032c62944619bbe3604645821108c20e5a5f6c07b17d9319e0c88db298c72cd401681b51e2931460c88d369897064463a4c49827604bc6be4c43826204fc69a4c3f832234c261ec1911b4d167620c8396839b16740e64c3b8762381a093c0f9024d30e66a583971b0130de3018c358d1a3bda619c62b0e2130a60bc8270984b19e43378433084e1392610c6db0bb6174c36c871118371b1c3284c0f8ba217842354c0d866e048a605ce011be60ec47054c079dd20ea2600c20f043637825ffcdeb041a380a26fc04118e2367c6d38da100f6086c95b872f09bd2ff60a48b7897f71acc2754bf59ad236e40c88cd88af315e40c7818d199d1e2622887b3031a3352228cdbd0f6633ba005cc7b18c631ac63f8c79025e0c6410682e70f1100167f88005001611425f6d111012d2fae1e98b3497d3201ca7447d982ba1f6478090b51da9269e5048f728f6305744d346d182a2039436842f98d1e0be23d4d0cb1f1d003639587b100190fd620683c308e64ae41fa87a90e6d2f9e8d191f289eb130c07584f497cb054c2824089a216090c1d18629011117fe16383830d0e17fa427c383109d252e32c862d12951ece0c787b297b3335c6db81911acd2f5e1568390933b008c4ce4bd5837a0802539ce1b08ae3212295c52b1d3928de34e86990d3628da06cc0d900f1293e5278c6701a2318a527c0cd01923512526c6e70a6240ca524c04b009a0ce24cec02105bd26264ce8481131101a60348a4f14e501a60348a4d090e292218ec69d06392f366fc8ddb05ce350a5e5c02900560b7a5e4cd6d032233722b3ce971d46159c71c45f5887217d25dfc60508a92ee634383872a252ed61738d5a976345d48874baf858e0e0c1b24bad888a2df25d1d30f26c92046036835e8dab0b1436a84b1023220443c0910097430b341aa831085d33a4c6b182e91c79290e3138243073a07ec8858089a742022415549a580ea42ca491c6e91dca443a48ec23b2611245e1e583e281ef146407b8110921303ac94247ab8a7604fc3d547fd9da61f9a3ccc3870ff9114695b84510f3122c602681b516911f2e2ae868d0d011e8e3018bbc8eaf0b341864697829e4b5a262c65b0f963edc1f984c48cb720dc377883729f6147c32d8619155d196e32d870b106e22c232dc909122e1c2c41b8f8b0f46269453086ed0dde1f9c32d86970b8a290c983910b073a0b541c08159034614241dd87df068a1d5c8d948b19f221bbc3f388b0922f20dc3ca90f2921320dc87748f79f222aba330c66106cd22c6a6090171449225e32b952c90eb0874a0e484f877a3ff44044717808a1c5c47f41dd8716448c11e82cf218e180c0ee93dc8bf317e42d8865090771b54892481b81ce487c1ee84aa8b071aec5d342f1923a206c17885828cbb177484345838e1e245a178c90f0bde182c2908033006220ec343838922c62e844138825103e24243f987e10ef63b4434682f105de2e8c8a2834505861974458889710ea165c9db8583109e07841ce914290eb0c4c27d870711ee3de4491483b90ea0e5443a88cd10762eb41c28b37174224225d6c83b119a21d45b488b091fb53ac2ab48e3844e0d7a40dc91d175a23f44878baf11622ec47c588311dc61c6440d815923be3e2c41887fd174221d447b890911c64fdc4a54bb18e0e248a5d7c83b16b52eb61c0838511fa20ec59588b0923b1c3448e4ba986aa51624a5c94b10312e9e79d93ac974b1aa4a054ba3806600c41c394ac974317cc8138ff9006600d4342856e838f4a04174875d0e8a2412008c011038d2e7e00892929737004498a4b99802241925cbc0111c49249e0088926971f0044aa64b8b80223e0a5bfc0112a6d2df6008943e96f300447b34b7180223bd25b6c0112a612dae008941696d30044a854b678022501a5b1c011270d2d86008949e96b70044a104b59802251aa5aac01128252d4e00893aa96a30044776449f8022127a5a5c011277d2d260089388968f00449bf4b4380224dea59fc0111fb52cf6008921a966f004490441f9802207e259ac011263d2cb60088fc0965700448514b2980224862593c0111d912c9600891e49647004486c4b1f802244c258dc01120952c4e008904895fb004475f4a9d80223b3254ac0111efd29de0089036948b00447f947f780221fda520c0111f7928be0088ece941700447d24a0980223e024ffc0111ef52076008881c93ef004478d402d802200b203cc01100f1258e0b6870502e243fc1d6816f26a12586310944892bb024422449558db652124a5cf7d20a5249633d86730cf219aca5841ff8c5218940ff4869872a21a245dc0332a4905a62f688ba811f023c0b441b7890206da3d3c4310f4d247e2f9914885d71a1c17549198bba4db2488c563275d242e3478f12920b04bc8cf47a581b21e9247fc20925c9239616c944c86a71a3c1a948df8d1e42c246dc68f2129235634791ba919f1a3c8e5430d8d1e0c3206ac04301a9232e294953e91931a3c9e048c58c02524a460c38d28fd22f61ca937c9177182c7d448b38d1e3c42457c2c729b5229e2ea9486912317e49a1488b872a4f62443c395240d220e2f0931290cf) (ReplayFast.packedGroup 6 0x18ac1ca8afd108e151417c445d96523f9a17cc9270a5909a60218af883ff3b04916412788564eca085d14f0925002e383810b02ee002a068c42b07964b9a005c10b0d861aec134812721be002c033c6290db61824a399468801709a435d812702163c0c7fa81710c56554462986290e021b0c36d875f1d823d5486f823902ea05648bf87030d961b1c1c08d4b186e07fc06882ad04be0a342f494690ea214441ca868118a20b0c00581cd00ce2fb20e6caa10c5601a43948a8106ce1a2478090770f3650ac695400b94fe387c714859d0016114c76e40d18d8e3c0c7fa862b2aa205c436580d0824f049c3158f0304d2042c36186bb2aa245e4781870106e218acaa890a11106421a093cf030c564acc8bf82c104d21b6c085817502e21b0c35d86cb0d8e049c37c837112a641ac6a58c3703fe034606881cc84cb4e1464641ff84ca094417c851128d1049e781862b256645fc16082690db6042c0b886c30d761b2c36394f9230a173c2ef826f08ba30dc17c867f03fe450c0938ff50995049e0a48126899718ac1608395071e132c17384df0dea18b469144cb999638a222ec75f0856518c2829089219a07547c481490d020ce41b992c084d3042c37d86f704d21b6c11c8f031fea438c12f85e90a1e14b2134c6fb0d861aec085917f0d961b1c781862b05821174304917f1e061b6caa884cb186e09a423544cb8c124aec36d875f099641e4340946506e633d41ca92c10aee11b222ec10b02ea3c0c7fa8f03021605c436592bb0db61b1c37b8d4b0d761b0c8bf862b058230dc134825125661bec0e68bf509be0edc68142698ebe143c2bb93a305f1042e3618d4f021618a437c8d4524f605f4249410b8d8635146a782550db609a42f48d670df6453c781817d0d8e0974315845d021611426b3cd4f04aa1b6c13485e902fa09746b39481054d117622e92b29acf49ec24941ff836a07fa6afce191db931ce6398c7d0c5a35666c8818d1b85355e781917c9aa75544234424d84be09326a8c0b90925353e78186c30db60e542c1917d030515e683a857885f30be463b4d4b8856518c1ef87a3079209426a2c1491a8930ee2e785df0bb20be4137436d86da19f42ec944506e253e21b6c6db0d020db41b993a929f10d061a08c3a97ab087c5ea4ab999a634aa54cc24f04c217a2540ca8115722a042408a989a9317442f182709a8b1b6c09290b70d62468a6a0c337040134fe2ea90bc997b173ca524a7f997a29fa66cc425080d094612890ac92a7052466c43f58002254c5a78bc317820fd45974d3d8c1211b269dc08d017934de73183b71c2934be6979464860b4b0c182816a9a6b18a415249cd939a270c28f89c4866751941998d2f89a24612695ca3f090e2892665cccb29f245e46954267890e123450a425384ce094a2bbc5d50aed34ae315872900d225f4692c2af109d2ed63948069176a25f2633cc671c21345e15783831cb5319e6338e749a0f384473083b71ce90b960c78dce85c70b9469d8d3f05c63502682c18304ba0612660ccc11aa133e62f791eb19a525165b98729128a2f0a669c6872a592ed61578bb49917011c022804119f12ed68e68383176a38da642c0231a0931960188035005e319263bd2db0e6a31da068d3d1076e1bd2065c0d10195319e1d98e86987306446874af9808e322a53fca7f1a5a04cc69f47298c5627e42438af888c30edc73d42e798ce34aa068c0cf01a1032e06880d3019632120e6cc3905ce18b40e68dfc80cf019c39442e79bbe380c6fa8d4b05ce1182646c02527bd0cce9fa8f19037a0ccc16f4c7d9ba206346d9410b8f12042c669862d18e530e66f68c391be2323463e4d05804e05aa67dc5d72a3d33d6358827a99bf040c4ff4cd78ac24042669cc6719bd31ce6e7818d1b5d1d763ae8c388ea3010c3a84341868239c41da8e568ebb387c6f6875d18e530ee6f88c3b1bf931b60218c6c999746143148ec120b930e661c8d44999306346e54cc1876e355a65ec13719811bd66828d9086db1b6c37a836d0d0132c6052807899374c840164c8d88fa03346974c778ac61a0261ccd3d0c5a352a3aec47d187218b4697434187660edc72e41cd9be237b46bd8d451c563774173932d0e8a0acc3ae81cd06811ca609e8d871a9e323471d8e3f008603ac064841904361ca239cc1630059019e173806686d30da439c915298e7387c1cb8d7a98db011c0228d8a8ea301140208cc885cb1d4417282e71bb131569ea8d0687db035c1f64c0198aa31b40c98c7697ff49dc04b807b19ad2fd69e38ccb1a0a1bec67e4bd98a7e39b253fc139026e04bc6b944df8322137c6c9459d98022ffa085ccf50df62f62033c13d02161d14399859d012e01ec6928d1719a6086c033459d997a32c42ce8c7281b3012406c459d843616722bccf2928c9124e2bc8bf4891f124c247848914fd034667d80c901a2326a67dcc7d019a37c262eccfb19c6030463e4c5398ba34d406680c718a534d664280c119d5317606480d101863172006c413001934be6f88df51ae210741cb4d0583223402628cd4918a23312660c13d026234ba5ecc78917b130fe61f8cc099f703240618c5499eb15e45ec4965835206ac03c463790ca22ac97989648c6b18dc2de86348ba7174c2f2846c9943409c342913a97db35646508d0517da3652673c6272809)) (q (ReplayFast.packedGroup 6 0x80c10248e5843e29fa3c4c1590f111e162f98ca08e8b17bca744477881a11da3a1c385271d1cce09b8c428db310fca4e464d89f62e92109c54f042518560a28fb88c0b232c5c541db8b6a076a277c049173d134e524878488b317c422c4491872a2d0a1ccc60316590b4e30a82d286e703243264349819a0d2217cc68f16a909863048b58820f179c59e40678d96019c0ba862b04c21c4408384b30a521452083c62b00ce09840838c2102fe03442348fe684c3019c0838c210d52098438181751f5a19ec2af856109fa0e641bb853109dd041e31584a300ce05fc033862b0d861b6468b87110db60e542c1406780ce05dc0838f3d07360be47f3433384c6070217cc06702fa15e2083c06702fa041c0bb862b0e2207368a784d50df6124a083c6c32139019e31580670fea041c048c4b30d524e14992851316fa145404885e10dba13f436386c30e221d7c66f8b71066653b479941078fea019c31585290e21019e033839b1fcd019e03381070c125152083c39b0d8613fc3638373035a02fc02e806f02e24b3c0ce806708d2463c2e984fd037a07342258381072a34f4304826f087e4a9469981d5141203a447284d3020e39a46008d55077a39645ff879d02721cc438c874302120d1c55c4107820e2784515916515c5041e158810709222fd41cb8bfc820f0be45f68139020e1d14399809b1975134e0e685d309fa06f469e843f1a6618ac38886c70d52134437d8ccb18fa33f21b9c0670ba613f40de9179039a18ac302818302d71aa436187110ebe05ac1b8837309a653e2302c0670d521a2c302846d0726220c0c1406789fa18ac8c080669a6713fc69940678c56019c9af8d378f9a128a033c62b09460e3c27f91bd0c561aa41cd871128ea1b0c31587110306019c30486db28d21bdc37c8c7d1cc534ce02594f7099e2dc263ec2af05f7263c4c9851f1319034621592490d8e1b0c2c1830905f631f406889548db31b6435482611a2f4d7c3e64cfd9b1e37040c98cfc87ef0fdc4834cf581ca12aa66fc6df21b5336664081cb1db9332e150907f20ba3d347a4851b00564b9a649c27d1925330e0558fe698fb0e643884c799a6e39e262ecf6f1eea0e4262cce9d2876398a61dcc3b1966113c65d4c3b88a6115c7554af99c6237cc3168e2894e72be45394c1985720adc03c4bfd9b2236bc3168db297eb35546b2862d1ac5271e06180c918b108168e2820505a20c321bac37507511e8e4e385991391076e0ed87a297d746b4319457b83aa15ea173c2e71c612f9663e8e30976b17bc7bb952c8deb1bd46f940cf819e3172172c2e51a452d366ac8df295fb10bc2344af988a6113c6414999966a3c524c1c5230a3a266a4a9c99f133214844c149458a1a3ffa423c5df0b9e09bc61d92c08ebb4e0425e471780de0d7a1e5c3cb097916be9638492813b02745a640cf819e31e22c5c60904e115e605581828a37173ca6844df83621c5a247cdc71a1e064c6d0430b99e236fc0c98d8085f3330c69981931a7109968a7818284c31a2c1cc8ba6849f16bc03c41cda6be049a0dec469004a110c852414fa086146a093c5d10bc2119a005c14f0156002a085c67d0cf6337a078cb351e59020e07894ba80d30e144db400b829e002c365806902e605e4041914f258e2be2041c14f00d205cc37d8179258e042a034c14f0e0e3c0c0de815900161b2c35d87030c564acc04186c70d8601a436d86f9024e30dc6ab954722fe453c26f82f9055a096412782611ebe29fc1858f991d8225141329469165207340e042f98682123c62a875c837b002c0a787070d961c0c3158f032566020c36180691aae45fc8a781bd1ebe3b0485b8af8837b2fdc4a98af880d3551c8bf862b29f217743148f5f1aae319c7f3897d037a059c5a180691a2e1ca20dec62b223e146c034867f1a2e3cb439440838c561c1c78192b322fe1b0c35d86cb0d8e053c00586db0df61bdc041855f20ea51949fa857904a62f945fe82f9037a319c8a7872921c60b8c4be82af17e906f612782610b15020e36d8127186e211c0b780830db6049caa3917f0c56336429681670a1e143449382f918ee0f4c3408b29047606f49d08bb518cd211e6ab818489bf05240928953004e235496d8944824f518c093915c85f33cb4185867d04a5053e383800b0db61aec36182f9029e1a5c2828063085e137c304846b0bc24fbc221843f0b063cec0e9802c89bf18ac00584df1e0645fc42394f905f2053c28280630e062bf453f8beb01e604447858b491fcd2fae17c814f1e06137c315917f15fa0b040d68ec1216e002c42394f924ba1b2c57c4afd8016137c17c814f0a0a018c38186c30d961b6c6a48d3f0b062d0c7f341cd858607347498e29076639fa0e6c62b00d21ca41c181cc95f331542284a7f851a0b02423c629058232f226fc00b0a8a1bec78186cb09be19f49448f2d029e06b4379cc19252a2eea26fc5451e0618ac26f86971aa6151426f814f0a0a018c8bf8f0316f21b0c36d85830de63cec34b87030d96002c0d68fe716aa061c0b2850d17d61a0226fc54505f33c0c005917d0315002e383800b09be0be484d85e10cf602ac2898fe689bf002c17c8545213602ac0bb8c0485f31c1c00582f921364d7c2f0867b0ba218ac78185132aa211ac7f344cb924e3f9a17cc54522fe1bec00585d90bc6) (q (ReplayFast.packedGroup 6 0x206c2514c438d821ae434049198d4e2462619c6ab04f50ce60fd833897ff2ffc29c853b1c2130862098eb098371a3c8e44c1585ae0cfa601cf6d15e9300651b86ec93c71a1434389e297ff3a6c29e8e1297fb07dc15241f1848207c25f6c5d705491b964658fe6814f029c46580a70cd217443728fe7124e029a5e4c60d09521422053ceef014d2cf60d18e0488c74b1c8d840a78e22029c59584628077075401d4b058482543a231c463014e14cc5a48e8b04760eac1d4862305762f249a8446388c651ec0538533160a17f45a4802305a2074c785908d061a0aec7d78f2316792f268a7939e86db0d741b64ba786ba0d6c57b4ba5a85a0c3257bc4a1093601e24e2c9c50a7614f47484463814e2cac2314a41847600b2231c53308c51d660c88da28e9f1d3c18946479caa0ec46f7433da85a0cf2231c0a714822d243ac8af71692009c2888ba50bba08ec9c285fd0dba091c327826d116234fc324864f229e0294252846300ee15cc15283ab18f21b1435e8c76848f191c1238e2c974b0be435e8bac95ef061c0c2914f258e11423acc23b0dba4dc442b83ab0eb1290622085fd0dba2d24055823b128d191e29d853d1d7115468869060814f1c447f380a70dbe3e5411e946f01561fa40c592c70c8e041c52081d5036a43ec2a886ab067d191e32390868fb710ec3ed94968fbb1f7428449c59c1214e4703465b9c1614ec74a40a7938a2b6405389c515ea2b3432d87dd09623f9c0558187156205649e549c5814e147c52d851f15b60e145d340a7938a2e9457b80a714e92bde5728ba515ed2e9e77081591986061a57bcac51f4220c438c90270e224cec56e49c5974a29745718af70a422b947708159158a17fca3b89c495ef2bdc4f74ba5974a2c1453a4ba5870a2b8a582c38514b92bde57b85ff16091d663ac8e1490af18ec42b4b8f95e2148c5474b7d9e8252dc7864b2d8d66482a57ec2190422082c71a49839926316a4c0c023282a02da4a3c46d0c7617a249fc00108ae113c5a048cb80020f5405587cc8e43036c39048578c8617a23f1cc85191a03e464d47619306260428f8984886710cc21786508eb314f474e41f183e20a92206c42b15f90af60008419081a311206cc7990f3a3bea053c75916310246053909b0121029e06c84fd0122029c38292491f5a249c0bb805d03de1f3425240a7871e036427e84ff0e0a029c0f182bd057e0e5412e830525862df2331c0490139029e048800301b20e04053454198060edc60a40d98122178406c84fd26022cb40f7892681b3019c3318ae081230e6c2a08705071e13f427f809101b215041c082bb04ae286c42b803b128622d44a3902d127d15062a080d9871e0364382839b01b21b6c04884ff09fa198c259852911963d3ca4d85dd088a30648f887e30749198e033825e8527298c4c88ae726ea28c206cc2930e160a4c04882ad09fe13f41c0866303c60af415d82bf143603645bc83ab009622d446c87611dc20564249476192ae068c3b046638526024427f84fd0cc6078c15e82bb057e286c06c83ab060a012c2494a1b857a0afc03c429381220ab4033838115e6298c0d1951b1f2d02461498705012215060338ae081230e6c149806701221c1412fc25f15e1024614985290e0a024226ac3a323610a4e149870b071e13545728a5d15c62aa47c88a1b106113561498b8f0cc612cc36e81a30a8213541d483ab0c464dc411c8447088a41043f1c6c316e1135627f8293171e1f8c36e86a909fa072c6f78e150d861b1c36584d51bda35d41ca8ba71a860e5c05f80d3094a341a3f1d1bd02e22e949864541834612cc1c085fb2a9615042688ed12a362364aa446639566068c57a8a670702148c54991a902b23c2433189948a83110427887e30a8211f4a3c8ef2974b17542ee8c1a973f28a456a8a4313192e3e1c7829307022e3c38580a7814e2974526c71315a1029e27f84fd09e2293452d89030346546c3f185411fce11f40538aa6949b1c4c28f8a64814f17ec05394bd0ca2187c31193bd075602f47a18a4c971f2b9456d851f07362bd25c5c68713c12da6369869920da3e2a50dc3950f322782053c5fb0b622e3c25080a7037925568bc865086db0d6c03c4297868e1ff2149c39b0e21097e28f8ad680cf019c84d806716d217842e8800107aa119c61993011fcd073618c8a1a80cf0e6c03341bd971611b20b5d4cd1b95034614b8ede80cf019c31580d109661b0c38889550d5e14a4465836d09fa13fca4d8f4f0bba1114a7c8b6718320e92068cfe716d2428403381e316d218ac12f87110db618a4068816b037a07340c141bd84be18ac388862902d61b6c27f86c300ce078c76094f929ee0a4c228416b8c5613f438886db16d205dc0de816a81a305fc068846884bf2da4033862b221a3ee412f908704ba0e541c786a90bca177421f846927721a34a348ba71a09288e3058a22971710fca014b7da75a060a144c289052a17a25b4c62b00ce10bc90e4b61998e09f46b74b5996b233a46bc81931b752d665ac8cdb032235aa5acc18f031a3342228c789179211425aac3951e812d0ea4d8b60967b2aec86e899e90970abc4254b2d80020f548c08d3695f3385c61e8c6095732d9c19e40a198e62be200bc0a1002d03f633f80fc8693103c1a44a7f872a2da23b2d3d31c15081606687648407) (ReplayFast.packedGroup 6 0x240e3822718ee4a4412c82e11e9622b409e87230e820294195804f1fea1cec5cc94c501d20ebc0848b76838f11dc03e86c90e0e000c47f800107aa001420a85370ac62c2406f8725038e078402686cd1e7e1cec074872d12b629dc2c283e908691cb65dd80090002157c61f8ff112262234a7841c780fa002420a8001006a22b409e805b0f8e1cb45ee8b81173a071c5f8472d9fda0002195c009082a0caa392c00918462dd45e88b93042a0e5a2d1c67d17324c1c02f8f1688ef00140c2413f8bb2178c2af8563252209647a5872c800b00140ba800508ee1c1c33e813f072a3ba41bb84d7aac20ea45dd8bab031a2e5209fc00508ee125426b85d1027e178c1374477827e0014387814d060205d41bb82090456418411686cd013908b6338867d0686497c04e4209a4b644b209fc17f0009011e09f874d1789001638380030e1e105429b800107aa17842f185d108ce23fc0028495244611dc2d1888f008e24fc1378693084e08247e19099172a30b45bb8c2717a61d22104c4952ab608b41608277127e19f41888597082a157c2b18317251a08240208b332a6a0cac3fc89c906963022023c47703050106023804116b90826392820d04122f3a447c395249511de3878005092a48ccaad87070a6e09740bb8477111e0e3c4df44158002105420b8c46937f17642f1872d9fbe26fa23bc4950aba157c2b1838f08ee088c5aa8b971a822fe223bc5d90bc619f48a183ab054a020405c432b800200d43918fa30e5a1f4c7f68c4708ee3102002c8ff00020f543838003070214dc2af8563068a1b24933832b0306168c59d8f4b000a09dc5c482ad04ae293c7e787e6971317642f19099054500160008d3300092dbe1c68b9b00c2017c1af4b3b80020f54933893f02b217842e884670702178c2b1831725220dfc1378b6f1e7e00166168b771856001459d4b6f949e3bf4525437f8ce219f45cd8371205d0cae38385370bb2178c33e855f0ac609740bb832b1e960dfc60382a286ff05dc1bf89bf874e26fa1bfc17706fd0cae131825d0656013413f8b968657098c12e85d90bc62dbc82082a306562e5a5b7c53702ee0e3c3838b31875626fa527c00107aa499c8028725166523fe93f92868b4700042d18a4f178a2f0c0028b2e8e4b011400080350e461c94397876303ce23fc0038bdb256e2cc2599c00116662fc45f7800516dd2d9620a8004937f00046168b7724aa2eaa09fc141027e2eda0e6cbd3137d026604c8b64827b01140218b8c826717442f0800107aa119c2ae8bb7171246fc53981cd176504c60988bb702662e22098c131027a2e4226ec6b71836137479a4749a6c21d248c44ded8a6246a42994d3f997a09ac69f8f6903bd34ee69d85e89bd71b7c11e86450bd1379631e824c9bc3345461e8e169bbf19b490983069bb738146cc818d1b8934b66cc81931b89337620e841b19b9019e033800a99e31adc19f4c499cde366418c8e42981f485c62446b38376515a273ce431cb609f4684440389ce13a435984028e671ccc6074b1f89ce013c58f4c49847233c41374c0f9892303c09a8d2c8833377c6ed8ebb08323aa26efc41b1bbd33c68718f490541338e671862d19e1377e20a841d1d5d377612793b49bb7105c20f8eac91cb096447281c09bb30864a214dd789fe13f403c4dd587b611c2666c043008233326e8c69d1fc63c12127c5ad049d370684d8dc09b9308847a649f984762c4a4e5c9cb13f1370611e8607197a34fc2f44dbf9d2a130c6ce49cb8a6e1ca44e5481180de2042032c60900c9369e7718bae97d33d942df8be892ef29846d389769b7b4c44a7143dd8d1a16cc1ee4bc989622f226ddcf7520a536e61f987bf0fe611eca538f609b6f189ca184db3819a4ec26d3d155141d2da62ad8b689b2f53d4a304d9591ca08b49fa4bfd84822ff26c7c2cd062136360a391a49ad3169c6b4908488bf0ab422f4d878d0a297a6bfc3cd12b9212e4258ade9af700ec2b983db00590d3e2238445069e00b26bcc98f1512540c5544d73883e3f4a6b8c319099135b62e5894a85a70fcc1694d6b83c202b41504d69a0f230da6b3c6a70d1a474a409c6a30596204a6b2d2350ddd35667728f309a670dc41d34c0b9a66302a6a3cf5b068e45ca1b4c04106d133266648e149a6734cc73983b71cbd2ae66ac84a29493292455c4c0f8e6631246a34057805e015c39149a580020f546074945934a46f2080c10112891c5e5bd89a50e2e12b26acd47322d1355603a806d0955354e525852314c9330e6618e1281e3237c64680f09a9f37246d181931a21352e2ea85dd0ca135260728f0e9a8b344c6e581931b4934c6698892092ab17ec4aa4d398d56306a698c52311a104ee09a813b1a6134de14483aa9a670ed41d98e589a17397c685827d1c89345e327910c99a30f84388489b9136046447d4cc999a233246b64d05997a0f5a67ec5d70bbe194219ac0fb066a04aa323c6471c0933a635e86c5028e4b2a66fd41101ea480a66dc64f0e2133460c68da49997073c0e04cc3a1863722625cc891896317a65dcd131b4a064470a4ca183b248322bdc6030af5326e1f383e500ee4a8a649d2fb032931f667280c118fd31e6258843b23f114ee736853b1be519be7178e208ccf199c33786ce98e703aca784c61986e077a62dc42908dd311622084a29037)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc26f40038d3e1312000c0050002154c0044001800200144308001089a013c02580050a9a000a004c00110c20012001d22911f50006001800517c20002001c005000203940018009092a45b43d34009800600146a48000800700042aa80048003000400485d107c2249c08e4001800a154c0048005007e1254020869300ea3ee401f84950012010434984270c960014156800107aa049c2e883e10b2e19f42ae855f0e0e1534aaa8003008e4a2479692c72ac228dc49f8a8f15423172023c25902f221a48a78b7301322742020c5d1092a00142f1867d00823cb4925826c8083178c2e88c28807f002400281511732249c01f8fb900122e64493803f0d920014383854d00824a24a1a8108808308ac002867d04b205e40b7809f1166042c18a8c2e807f00041ea81270ba20f847f385d10bc614dc38382710ba200142f1817902de04fc136400980120244002801182a6154c78181ac8013001433886690012004436781510aaa46f2008c0050012039421886d1162a15542554009800a426c00083d5024e0e040be89271fce00041ea81270aba157c3868707000624fc5458a8d02aa2a42002c0050082027402e80090c9e153caa840098082011c33e801102660c3412c80050d8e027402680ed009e0af40008035007e012c00481310e461cbc02489a507ea04f449f90e111ae14f45a0413d8a8a3152099c0110082011c00286c7013a0134076804f057a000401a803f0096002409887230e8252cc947804f009a012c33e855d0abe0c3c1888b7310d621fc440854712f6305c61189091709047600083d5024e3f9a076c0ed0436083c5f140ed982e08345f9409d802202742e883e1124e1b9204ec005008e010400885030a021c1c5cc8c1907561bca020c00500221b2c5fb401180020f5408e8217023a004484d81c68023157c2b080050122541436380ed04261b2c08e817f04ae15140ba893f00221b3480292c7026255840998041027a2c745d540118bc2178c049801101390476076800107aa047412e87cc823b0014048811d2a8e426c265411d81da001410986cb0122095c383854504ba060c49f88d10cfa0c442af85612a0a2e6c95a8ffb2ac202641d481cc81db0014048811d01da10bc8d5800501da10bc08e80912a8e14140a482230e1608242654223800a024408e80ed085e14140a495471e060824959421782fe1f32104c00107aa1f340bb8a030215071e0ba8c0481db03b400285d10bb2194400083d5024e0474048909b0e22002c5c78ae0827b00041ea926706e62d1208ec0050a8a2f1c00286cb0a8a1502048c4fb0121046e327921c8207068c57040ed8d8e0012023c6cb000b00041ea85d10ac6158400280ed092a040c023811b023a1e9c1f08127247a241c22e411d8cfa01cc114830d27e5046e02381750205010602086cd0f0d03b6023925b020605d407640478206001408d818b0ba20014081811b07c2232c08e80468237426c0bb800107aa17842e8846f0236047669884ca8237241c2654103a1363eb400286e481d3018c02e84a480fb1c142514047920e249c2e8817707c23f9a002c0e9092a00143d38229065e011c2f185d1020601f41374103808e03a424a80050f4e018438385491736088c8a6810881d3011c074817524b603b60b991b881d3011c00285d90bc61c3c07480e704560b0407693d704fe13bc15540ed8a6e23fc364870f000a03a4023870d0a9208ac07382c11196040c0c58257001225bc07687e5057a48a408d8395094e2dec1948c2e8237000401a90050e463d1c3ad8bdd17e24cdc62741038456000401a855f0ac601f40bb8259001225bc2d180ed0fca0af4914872514d230bc3fc88ad1e8e44da074c0050a921c1c0238103031603a408d83550211046e2f185d1245609ba081c6c9000a152447f80470a6e000401a83d50ce219ec33b855d0abe158c334807d001225bc07687e5057a48a4081822718ee4a441708f4b115a1c8c7a38741170224145ce4103808e05dc58440e986fe2dba023c0050bc6174402380e9092a1e9c1978229170e2c22074c047029a03a40c3830102220ddc01081031f5e0272081c047041203a6387804724b605fc1b080110cc604f408689fe808f14dc00280470a921254197811d0002313492a8b82808f060c8a7867b0cfa1c3c0c28047020609fc12e85d90bc60a940c287070a6e0e3c5984047800a00041ea85630ac2085c0238a03005a012c04e404781c2129c031809f13fd001629b867d0ac6158400280e9092a011c38787072446556c91981c7045a046c91293f3061a4b1459485570a6a12fc19583c300020f545e18b2f14e62f041a48b4e878700043a583b30786304c98c8c10865700041ea89a1183e2ce45ab8349183908b60e380e90e0e1c3c24a80050cfa3cb492591b9092a19f4796924b246601f45cc8b092ac20ea437941c781d212543879233000a178c33e85d1038e0c34114886904e2235454e925f0de5071e07484770bc6001433e837d0e0e0ddc26b8bf681d30014074925b2372001407481730e1e04f41aa810d042e433c04e413da4b605342f185d106ee2f7c2f185d106ae04f404e86cd04d904f62f185d1045a09b2074c00501d2062a084c3a9185d03a647f8005082a14dc000803507aa19c42ec867b0cee15742af85630cd21b24383847700fa) (ReplayFast.packedGroup 6 0xfae1f58ae305c2263c30d86e7000229743758ed902ce1bbc41a88311fce1fac38c845515ba077422fc9e11716458222ac00114ba08f41c787e9038602ac37589070d0a409c2b7838907aa278428d826087d7181c000845514b90e4e23c87bf2a2d0b861708ae30e160b8457186070002297419c839319a10b8619c8ae505c2000452e86eb17160fac515930714860e047c68ade87d70ce457282e1022e278219cc7d9000229741f5816706722b421f5c001118e297219cc2e113c20e245c5833914560d1c0008a5d0dd6148454486e310561c7c86083b88673000452e83a121f90b860008a5d120e508c56882e1151214849a642e1859e0e2c84b946d052a0982000c00114560ce4572869d05960fac57082e113c24d9441a87e108be263c8a5838515c64ff46bc445f8c0a117c5714605800228ac19c8ae507d62b849b28239106a1f8430682e113c21bac48f872515b9117e1708e0f13c10ce60008a2b08be2b1408c86a310d20b2c1f58ae10dd61c0c5718aa90c1e0ce43c987910f2a20b442587e10f061f243aa882b0b2e0c7ca96862f283219541db911c86732aa419c815d15a20004515845f158a046443483eb15c20b844f09019131e11941ca8a8909461d2c2408d9a86731c0c571800114560fac57088690db60b2c375836720ee1a1419c445f90d2000451586db05960fac570860506ce20b4415870315c60bb419ccadd067218a455483eb15c220b441582ed15ba1e4c3f082e113c21bac425859708be5062434c3850fb1181617089e102b205743028ad090970b844f0882d1056409c8668adc80030b844f0800107d6383c388400185c227841cc884b0db60d5437d86f723620004963852d21fe2e84285825090971f64760898f07d62b84157861105c227841cc82cd0dd60e1414286310b2e0d54a1a800b00ce133426790e719e21e3ea32887487d74d4c9a283850dd626f44c783eb14990b8637587f515c646bc40f878f15ca1c1437587f515c646bc40f90f1131e1e3c572884b1e0211945448baf0b962b84554848105c1212e568815d0dd60e0c389910f15ca20b441591af0fb31c0c57146e987464682170caa90c1e0e0c16382e10dd62e2c8b18bb5104e20ac15682af0f7e1c7c4c7907708f202b40c7871d1df628aa330cded2401195e35484de87d71b743c78803103e0fac41688390dd10fae1c286eb0dc62e2c32b902715ba0d9411c83eb0b8e19823c7ced10dd33e445544661872a43d457044279e02057433087d88673263c51592e310950bb6342952c845f17c49fd41fb8c4e07ec2c7933f067208bc21387f702a227dc06b82a084230d5400041c9858e0e0c30683471eb62e8c6e8879b2811045e34e8687058a0e241a388690f1e409c37185bd0dd237444198839022e1dec3c1871f228a0bb4aa08efb042206c40e4915f26c521a61a383890d0e4abc1dc85bd23ce1e723a5c12b01f61d2a430c3872a361e6440f88311dcd215e7718719112e538a358d0910d61211e0e986e48e830b443a047f98c7a0c423f2c2c70d0e0e1c88992f68efb1a1c1c392f7058e1df23f1cc9f192e0edc64047cd943617f411e838f26f209c41148cb08f8f08fc52047a7999241cc0994787a0d61d923b0c395295d1d7e2fb85f3153d1d6e3428ae6867719b419d474f8d561a3c2b091b08e9b42243e54069871201a23a5d0cf23da3cb23a4c5fd065d00fe2ac8689007d1d1e22690471f951d060e9830c8e7f5464561473b8d1a169c301907c8e5b0e3446f4725872a43d2390c15f0e711bce40f8ed11f222a9a372c6a9162610ba36acdbf1d1d011e0238cbc8da3266c1578b0c8d9b2b04157898a89bb1a7c169400180021372358c0011a751a4e0008de48d0300046f5467d8002363233dc0011a6d19de0008ab88ce300046744669800234e2331c001160917a6000950e8bc7000462145e180022a622edc00110ad17660008c1a8ba3000490145a38002337a2c1c0010fc50a2600082888ac700044a3456180024b2a126c0010499094e000825284a30004128455f8002269a2aec0011311153e0008be68a8f00042c144e38002138a13cc00104f10a2e000828a89a70004269424b8002092a2a0c0010e411406000873e89eb000476344ef80022dc226fc0012819135e00094f6899700047ce44c5800252a224ac001264111de0008f1e88cb0004a39445d80023c72226c00126e10a76000829c885f000446d40858002021220ac0010ebd0bd600082f4865b000419640878002021a1fac00123450f8600084648787000480143998002233a1bfc00121ed0dce000912086d7000479d436180023d12197c0011e490cae0008f26862300042f4430f80021a0215ecf8b157d0a960568478853f106c27c8fef0e8d09fe0958129004201b405c422d8c465372115c0250056111440e422388a204cca6283370751085e01887688427340c67b8319199d08260008a250e7e276a0ffc2cd067d07e66318f0a839b02e422841c79b6238b20bfc5dd088e07e42c740a188a2497c050416b80021d3a09fc337298a0eaa09ec001059e480c46f413382d63852098c29f0755049e0378d94823b186c6de410b8cfe2d0a084c6dd073103f6165836a81db0e14770409d8ce603f204cc62717f9011e2ed884680831ac40ff403f8d461b52019c76112a5002620884f4800b)) (q (ReplayFast.packedGroup 6 0x250c20786fb08fe15f602f805d0092012c0d6819688ff121c479440f80a61c421f8c0530e0a07ba029c05108fe16542a685450e1a1c3c48d805312410ed60c282630305014e2f78f8b10621c6441a87e10fe61fac309857d003e012403080630d5a20043e094d30c62103c15683b510324fec23983f100a6503c30383e70b76346c67187ab1a51014e1569163009a0124029886f0cba53121dad163076a21cc156801f0c0f503c9f143b58566458c2be804f009a012c03080630b76181c813938b076a22ec6c081350cdd1ab62cc85971f1620c438c9163121a433443c4607a2c621cc86688ea8b2b1c1c494447f8e1e11fc383870d11ea23b4027804d0ece1a9c2c9859711e223cc42691d11eea53ea23fc91500a21514356804f009a1c3438787670d4e16542c985cf0bbe17742cb85a70d9224a402e806105821e243c987951082216c48f8845210e0e3c23f86068f2b3e4441a88310fd61f8438c91d11146252448f938b204e22fc0e1838126ed1e4e4af894d115621942f6869d055e31723c4c04f009a012c19f867f059a0b547c884eb106a20c43f08ee30e321e244618865256222223c4c053125a22fc2ff888480a747448b1883e80a30144383885c80a31fd402880530a0e0fda029c04f0096014c99888fa80a70144473804f0092012c02989290876013c024804b20a612c44188f850a121e240c985531a3d1e461f9895680a30144992890280a3239c027801f0092012c0318929120623ec029889b21420f7c4688051086e113c32c8393122a3b14429478b809e012c998476b82b2059c07688b48ecf1a9c67346058c0a399a0ffc35503fd1ce6027804d0c3e4cfa39ac04f0092012c5ac47218c1e535a32ac4b30dba1aa43e546059a0211cc73445af840631222ced3ed215116468878966824f049c16045638d1e2cd418744d98c1208ec188423f8c120c4411f89f882d340ac3d6816888e312346cb92b0850b0a14a3044278e6a178a210c06908420e0c4f4442180d2299220bc0b32a061f0c206c60f086e120423c43938c3202cc1c943c187561b7422086090cf651b20e2c1c507810fae0e28a0c87b716bc0c24349a19e0622195d0a10b0e10a40559171243a231403242258f2620d489c420d88760e140ae8427103e43e4a9687950caa1f720f5c441287a422a0d7ce1d1a3206446d441979c2230e46d040a3888600843e380a30ac5046e37d8e1081f306140c480e381ba06b2064d0ab22361abc1fa40c387d6136485b40af8a52002a04dc439179101ee07c90aa80b3104494f4055829a238a029c86319a900d61c780e3047a1fa40ea86091f2a002401a80550156014a02acf9501560e3c0c5864f1f7d014e0c581bd00ea3ee201ac38f1f2a08f43f481d50156041c08892a700ea046c234400981c6008c11e838f2336041c30483db06563e547d787e9036a07540d7802b044a02ac225853700124f3c1bb8111029a4a9c9d68075025a11a424e80af0b7624642be84bf006a014c2a48c5480a7014c6fd8ce518fa37fc7f6807b22a21f3a029c05300aa33b46be8de925d20c6410687670e61015627b805900aa105c04d8de71aee1cc418c876680a71f543e787630e5e026c974805319c207ac6634035825a14dc8868277006a320c6358c8718f631fc7f6876b0f1500d63a880c30766271c6528ca7192200d420b820d220d030e62b819118dd02be03a80af080243249ae40af825a1d441c78549015e030c62a859d1abd030e06480c119dd02be62f8c891966325465b80c30e72219a004c38f047a1fa407183db05b6466c0118f951f5e05640da802b044a02ac0d581a902da259424f846908b610842c8800907421c2416040098e1e06ac0d4838f047a1fa47ca8225015611a4210840d08160ab42258107058209dc9838b7b0246322c0ce853705e215349988605069204bc2388721015e002472640af832e1ce476e80af019a348a39cc20d041e3a020cbcab3180220dc41c87550e3e065c1df820d06d11c866458e531d7a3ae475a820f1b6511c665f8009196d0f6e1c780e31f2a0b6c11e87e903aa089405583db08e24a9414a863d05810f6e7ca8295071e08f43f4822501ce18fc16040e381c6041e16e815f1dd1038e055838f047a451c0838f690fd23e5411286090dbe0f6c76d8ee905120b544b080e287b702ac1c7823d228e1c840838f690fd23e5411286090dbe058c39c802d28de0a241ed905b08d619b440d4721871e041c7b4823d0fd23e5411280ab007a06a428d818707b61c8239cc15f02c6038c016863f1ba9038e083910d05820444071920503020f6c39c472593be045c51446eb954a2a8c54189850d324c12303c86510aa1484424434999aa31d46d583491b5d18166b08c691ac60d2466245758122540222fcf0d036a3d34a1844558852161c25143eb87ea3d521cfc36b231a15d20b5d42d02d6419a170c3f5025500061f58ae50e060b844c7800114ba2b8c1cf908f13c21154570935521fa28aa22ac3eb26a50e7e1f58ae505c2263c1cf82af08bd0e7e1f58ae508aa209c1cf845f8e0a2b821cfc7e10fe61dcc1f58ae5000229741cf8a2b15c60b844c7935523a227842cb81dd15ba40ac56f93f503c20a040598aa888ab2b8c1f58ae505c2000452e890708aa0e2c5958fe701563e5413091790c4245a222ac6eb08bd) (ReplayFast.packedGroup 6 0x2b642fb8ad30be61a149b4419583461f9c14b88370ffa277c3aa8345059e418c46f830d02b2058c0b692fd032a2b0c18c86e5036a378a175c38f260e28a41d0946713be0d1c73788110e0e3c3c59e800082d31eac52d413995ae2a9c30781a30db605a429b86e10c5208e44808fe70a4602ac1e1843f088615f4a968bb5104a0ab415882b30ef63e4c7ca8577072a296c0e189df0efa4514175813914520d1435283a30e3a29241f68cd88afb1a143438ad30616277a0b4c487154d0076514857d006a423c0ee801d07422b4c56b898d02d22b5431282608afb002456d8bbf0f8600d2004c57d00111bce37087ab14b61bcc3e189de8de71b841c487ac8adf1b842b789df0d0e0e243d6870f0a862b5a2b7c6ab0dc21a3c166835517522b4c34285f30de60e041c290e721da296c0e181d3021a1f0ca3e837f224615f44c68163150e01e4016873f258e0f3c41a833f0fd61f8443a856f11b2113ca308ad68de72b4c37990268bef1c943e38a5b070a17da3e3c1dd0e4917de1ca90cd21520c2c9f1859707b22a1c2fb89bd131a4704a578ad7055a18dc62e83530d3a28a23e1cad903ba2b4c2f98685047a1eb41c087c3106a1fac7f380ab04c21fa482a851a8f5b1eb440f8ed10f871eac87787e714b63e2c5cf47ad95b23f9c8138ad30616277c01a868719a6296ca898ad7058e28a408e898d289644fca5c8b688f572b6443089df0f5a1eac569830b1fcd1eb61c28ad88f57546ca9147958836107c7594793858e0e0c08e4791809e0f0a2b1c36b28a5006600c8562847f006411f432b80320caa051c0190145002600c800883f700640fd4035803200d23c5c0190f8d1b9600c86e48f1300643e6476b8032211a115c01904551d9e00c8ddc849f006412747398032375a39ac0191af503c600c80f08d5b0064797466f80322e9a1b6c01906d9029e00c80a68cbb006457b45838032160a31fc019143518de00c8c1882170064085462180324e7230dc0191331181e00c89648abf00642af408f8032023a01ec019007916ee00c8b7e8b5700645d641d78032075a277c01909dd169600c8b6c8b2b00645b5457d803229fa24fc01916cd127600c88a6892300645b1447f80322d6a130c01904c10be600c82f888bb00645a8440f8032127a1fbc01916950fc600c8886876300645a4439380322d1a18ec01909210c2e00c8b3682130064084430580322caa141c019165109f600c8b2683ff006459241ef80323e9a076c019164503a600c8b1a80f30064589406380322a52030c01914ed017e00c8a4480bb00643fb4053803228ba028c0191415013e00c8a08809b006440e402d803200b2025c01900f101265ec8e68803f3a8429f8e9c803b00643108260803718345f54019803600642a4801d0092012c207845080371fd400c801f0036250c00c805f12ae46f4026401b809e006c0f7805110fa045c44f405180be00648de8051009e07bc3738019022e013438881ff1141014602f8019237a006c0f786e7009a1c440ff8880809f07bc00c801f009e014400e86e700be46f402688b922163b62026c1ef003a1b9c00c804d0092012c39a81a30e221924185857f1ade33840c98db480a300749ac8a60809f006c0f7886110f1007e02e804f00c60fc200dc01b00a6007c00c80e9072a3e4c02e80630c7e12aa00fc053003e07bc373804d00922564029801f03de22d4030869d0596214c11a914b070a0142030c8ab113e210428f8843113a17bc2fb88a308ba2252029c01f03de1b9c00c804d009208c42ef839504720e9c0288053112621041c28e431a12336c13e8e5a80a707bc34e801f0462177c11c80512a8a22d41c282cb0f2e452c309885e80a3013c02688c310ca22ac165869d1f1e452c41a88330ee61e0c02990d300a1014e30d828307620c7200fc01d071a07bc37382cf0036424a00ec7f500c200740b383f6803b22d4030815903de006402e8063003e1fd4076910f105a20e47c5830509561b9c027801d07261ce40298637165a1d0c2ff892a81db05640f780ed11110e4e11c82bb0c464102182c1ef12ae2184440401f803e07bc0ac80ec803f01847078943072a07bc3738019003e018c69883f70c12161c1f190cd0c923342030c70d08fe01843c588fa80c301840b3815903de0c1447381ef20a620d441887e10e320e4c0f78619003211f42df843b086e234c24e893722c65184319887b10aa0ab41c682431f250e4e0f7905310623e1400c847d23fe19641c989350ece2152182c93d18f223ca030c1ef0d3611fc0ac80190092012c0308595118623cca4b88311dc6443c44483950afa32ec5f083048afb07bc34d88f3292e20d43df86190dce006423e804f07560ea41e08ec511c215f48f045958ed607ba182c04f00963a646d284c31d41018602f805d00c2018c182457d8f2223ca23fc5490031103e00c805f00ba27f20f7c1ef12510fc646c84aa83ff013c02686490b5507be383870500ba006403184aa80371aac00d4053809e01342d285aa80a321944ab81e51155006e026804b03fd006602981ef00a6014437d83f10a521c1400c800b003623a42be848110d9006e02f805d035a2ffa00cc05f00ba06b4027801b0032007400f80491282237447743f187e2014c37083f6842702cc10943f187e21c0c02981ee87e30fc4029805112be))) (q (q (ReplayFast.packedGroup 6 0x1f222fc6190d2908fe33c823e843b087422f41fb8d6a07ea064c6db01911b9636f8dc0882310443ca41f3847607ca370c5ef0ebd0986130803481bf037c47246958c2625da2a3c6c30a8d1a2e0b1802c88cf17ec233466595762c0c7838a748c3718240278c5b210d0cee332833a89ef1f4427b461180ba05bc13545f38aaa33d22efc5371fa504de00e852115d9020604087a4818303040178137265629ea2eccc3f1a8502a631b82390c12162c13680a903b2012a264c4c915d5167621785d90751160625991e909c613aa169c59905a515f635495588adf02cc157860f090e1c84401876d0f723d6486243eb857608e4a5141c5838a0faa264c5610992299c4f583870be60b1c344815d20ed132601a84c8801f003c93e45618fea2bd2284c1e70ec61602264c0b50fea148457a44c7871e4de2124c24902c60dea19cc3390e06299219cc7070a460ce221ec4b3293600620f9c1f319950fde6ac90ee8793199497c438984764f6a1b9c48714290d46194875685cb0b947144331a7ce061a18cc36b082a0602175c53118150a5e166868f258e15841988f2c85030d440ec875684fb1adc2ec424386d60442119c5df0df23ce20eec9dd1ada279209cc7130039049e353873a816b07741868089152618342f78139149602d44e0916307121a1c413881f0fc23b447828a17024e25fc121839d1f663e345464127861a02d44e09163103e3b4404490ef152503b627d8556816b022454981391496508c1868089152604e452580b5142e0e34983897f055e17bc30688cd003a1bbc41a883310721dcc3df87e10f921c7ca3091d101da2a1434d84b1024e29f40cdd0c50d2a02cc244823325560a02093c19f098e0efa076c089152604e452580b5142e0e34186860d003a1bbc4188f85059e1a3c35b837301da12bc0ac827c816b0224549813914960c340938297150a046413b9365106e1d5441987c90d3a0c5c30689d928a2056400e930b0a3e2f240cd84b10ffe067c0d0843b087a02d4264873d08221f4427c429781122a4c09c8a4b061a4d944188f85062e23044ec801d02b21aa421784af04fb0bac284412781122a4c18b8139285e292a044c0890e062a42044c39b0d4a0224525830d052e25fc11c8629070a068c18c8a85024e27048b18799058e0364413881f0f3a285c78083bd07460d9415685c70b961ba453e8db91519049e347830d0d4a0224525829712fe18a41c281a30632002c36d812715160bb4413882b0fc21c7c1dd83450d9e165c3a28a7c81130f24044838928462702044c3c903460c342f78089138210bc13e897f0f42121c53e427da1be0e8413e4089861a0c645429163104e209441587f30f061c7c88494fd142e25fc5218089151a07847b08a7c879314dc3708fe686330c641cdc70700010c66381853715223f9c18c897f0c52068c35791f1096614a4a4583a1142e292c06c89c10b563d3a18cc319016629f218cc30d055e09dc0d18a7d0a6e18ac24384a3063237c488c8cfe863344347dc8edf19d50c36547870515260c3418c870f151d0c66548813914960e3c0ca430d8e162a3a175c43b14f907763fa8a90832b0c147f341698e1e000209cc13910623e2c54681dd151e05a40ca8a8a83bb214409cc3851dc61c643cc90f9204e27040ac8a8b0b3a4f8c85483c90a3204e20cac91f0be6210c50b901712fd05a60b488311f162a34353868d112105a69a38a910f324cec4e04139aa1a00760ca81dd02722b6c00e8168827b068c1dd87990f3904e609c870515ad04e60ca8139003a07740008ad90702296c3158297027907760ee870715b507760ca8ad902720e0400e8a5b05d6207c7ad81dc85d7065456c870f15ae04e400e8a5b25ee0e544ef4195873604e609c8eef15b104e6175801d14b60654514813915b6247c5dc8ad32676277a0cac19502730bac384813885d70bac56d81dd15ae17bc00e8a5b070a0bac56d89bd131a08e4306891f17723d6c56989df100643d2175c707027304e456b86f3063104e600e8a5b00020a5c4c6862b070a1b8409c87ab15b50a5e2f78385055e09cc3ce8805077a14f4a304273870a215a0eec56f145104f609c898c824f08e41fb401d803a1c2c00e81270e062b6a093c13d131a2b5c1578611003a0e3c386868b000252ac54394d51132200a00ec38f15b2007414b8a28803b0c5c00e8a8705d60b3c09e90fb2246058c0ee908f020e08f41c786a5085e3fa42be875d27021dac30d830d1216222c0b982730bfa049c0738a730e0e17de0d180008afb0bac167813d062e43ec352842f020e0e3c84788c92246058c4c68ad50406079478586e5005a2b0c1e781191b160fcc55342eb93be0bac5148ad9027a26349aa872515ae0c663828ada85d72b641c78297a69606562b78ada827b0e3c777838f027a2b5c56c85ef260e065400e8a870712277ca338adb03ba2b4c514869d1ede20d43df87e1052e173c5538481036e4feca7383e90b2e50c456a4297871e4c1c514819515b20e244ef946715b61a7409e8ad71ede20d43f081dd15a6007454382cf224617bc36f82970bba2a1c5538d7f12ba12041e894e721d62b5214bc32f0c4e2a9c56a859927f504f60ca838f0dbe188c3858ad90712277c89185fd0e920aec9a8908d00c605cc09e419585d62b6c1c793071452090c0ca80010e1a) (ReplayFast.packedGroup 6 0x1c143628657037e129407a808522ae0cbc16f83a91a1203fc07d8d2c894b15cc25240f59a92204407a84a48ae71fd4259909f084103d60df84b3213e0b7c07a80ff03010956026864f0dba1af436286cb0d920d5c03080e104aa195c2c084b3064a40947a1857318ee09aa12ac04d00c2039438787050d96029a085c04d0e1e1c1436286cb0882111422384a501ca204424f80778f56029a026c6c50d7a1c3c38286cb0846160429987f50e22126c21485730846236403b863b0c9e18ac364804d060e3d04630948d04761084a4a948924f600041868e8f1a16148ca77404d8c86193c35a84290846193c35e86c502161b742bb94a3009a1c32085c07500ee0d7c038817d04aa05dc1d8810b1302070419481328d6b09b411d83b088671ad416690ed258e4ffc79a43d1a26a4b1c876403986aa00e41ca90ec86130f4425d874c80730d54371830906a6074c0ec85fd059a1d0c781850516f2236496386ab23f60cfc01c8875053610ca3a1c3550dc60c2446a83530e0a1aac2fe82cd0d1e1b3c05385b70c961e248f9817923f643941d546e386aa0e543ab44e185ae507a0f9c2d703e5072e6f7844b0396138464046e18fda414466441018a920ec2079c1870316040407944958c7a191424a44e983ea3052272c3a907564dbca0a81f5067e1b2403081d50e4109a60e9890a81331bd40678099081209a427281f5067e1b2417382191ae513961d48c0e8923124430c84fb0a4a3cf40ac83b1004e01ec3e8938509663d7435b84e509d2044c08f86e10ffa4d72370c557033a324c37744918e1e1fd436e84b300f647743a9941b0a4a3cf424884211eba05643e886830ff20ec401393850d6e1f2ca1b86e1023e1b8c7c6881f1e021ffc82b874313a91ffe53087fd8d8205fa3fcc7f515611fde76b86ce8fd3058c774477d8d3a4402323c6471caa1df41db8e5a84e31fe413847e788ae02d23eec447088a13ba3d0c5e70bba111c2229499093e0d3c25d830e8d7f19d435f8f2c8c2f14a43d041e58596079430b8f628fb3148c186455b8ab6184c41d47678ece37e23eac38302ba2ec21a6c19f069a0eea3e8d1df0a4a12443d547cf87021c4a3e6d4c323b207dc5a9404d804e008420a804c89a72d3482886f4877f075448e866d232909161df836109a6091401647c79eae3eec8ff47538a0201ea248c67f05ae03fc248473b859612c40ae8ecb0ea63bc21a4c73b069101eea1b870f00f5053e06b9303029d01ee29291dd23be01ec94d88fd1f851f0e691853f1a4d1eb63838af28f571adc26f47a59ce61bec7374339867225e23d0c6af270a10f2140c39505021e569f886090156103c1c4862087b74fac1ed420d841a00723bec34507020ecc323476d8c523daa3b3cd030322364a2c9c41b26710a3e3538592843f087c14744cf899e09f23b1c00d0e2916b6315916685e71a3c179830e87f716b403a80710c4e36dc3b383fb03ee00b23afc175014d1d763649430809301246f940f381e6021a14bc501052d1d6641a8f6e8e9b111c01646b18c721904188437d8dbe09f4167837d1e720d440e0816300f1162e1ae810f11bd157635881328aa70ec40118241293207d42ee8f5d013a144a279ccaf0c5a32a2264c62b1aa90f4e37d930d03d90a9e29c8000853b09142ae829d054d0efe16b94a085d318240de41ef8e9a0f9a09bc5cf17d904be16d8d3e822308f42c5837d0222448c33a817905ba0b5433f93c3233613cc06e819d21561fd47ca809f005a07bc9bb84c71e564c9c3018759068a05445bd8f0f259a489c2c7855309d20f9c2aa870707a610641d683e9298a02b42648137180220dc41c87550e3e06641df812f14620464565412f97ea18b4159812f05d238f445d8e508eb307bc9bb86031e56131c2c5919b047a0df416e8111013e00b47ca87f505aa42ac33691230cea19fc9e180dd033a1d2427486cf0b2e47541e983e90eb206a4383824f026f1324600912f106220e438c871f026e28c45028efb164104de5769163084e04dc4e144c989922b6a3acd3c31fcd1d262a9917c884f148405a41ef8b163e543fa93c303de06a47f341ef847a162c1be82d522461b94088866d0cea19fc06e81ad0aa61b3c213822903de1b5a372c15111c5162e0b7811089e704440b7911e822304440ca823d292a1b9436587110aa6302a088c1110dbe478c1358307047a13cc2e8858b0e8b3fa4375cc3b0169044611e949509e604442ab81950e890446088912302da237a088c23d23c6162c3a484f3032a1b9423f81070352044465e826b1e8206ac0d48767193606740ac9303298a1cf461d86ea8e7b1cf405a4749832a08f4a4a87458dca1c42279c23d0b165254279855512891cfe3538f0c89e713cc605473d8a420072279c23d23c609ac36f830706fa09e48c6818a884f08a436f842f084d104620c84f308211cee03d90cf0315065611e86e50b161c1c0ca411182220622392c7591c2505360a693f28a13273c54b8b0f1549007e00f8e148363083c0d885088e431024a4842bd8e4220d47c582bd16011c863f987c115d91c3634a878a8e1710d430342bda0a60af2384c50d0506426416b830e8e07367c68681911c191bcea728da28daf076c61b85b30c0d1a5625c83d28c3702ac30d45818dba160209ec383027919e636b8812887b1b7421e407d8a92)) (q (ReplayFast.packedGroup 6 0x95c13181830a22094437c83ab026211340e38c510e2200c429b8098808f1b1435e86dd0ac60154023867f09761e2c04480770095022636286bd00aa011c36e84b30ce22dec40886cb02a2024c14185110a1a02247fa8cba81130ea437c87070e0a1364044409382a204b403986dd008e12cc33886c50d7a01545bd86cb0ac61b2404783a9074a1c1c38286fb04ee119438b845117ca422420c80a10532497c2008c6d169a08648a78c6501961da2047c2650925011e01b88110d961b1435e86dd0d9217444ce804702a2051c0478d5107521bec0e6408f828e05445bd80930b0e377c4ce805510221b742b1841502ee48543c5808f07d602dc1d487070df602260448000816f02e4a7581970e06113c05a408f82ee051c0a88d4d10220e9405b808f0aee143c68b81c70aae0a9c0cb408f828e1d440a8812d0b0e1b74047855129d64f240678419032e2bf439380f4808f00dc36486c50d7a2dec36586dd0ba2024c2c385631bbe353402a881109ae4b341af9061040e038428c841502ee0a0c0b8878b008e1ccca518ff5094e1d4406781f108320e9439393c9032e03d63988777040a260c57c862d056903862ee8577208653140be8177074a124a06ec6dd04720d3c12682a281a70b5c1d8409380aa1b7497383df25821054779408f8d26528a044c537095a091a03bc8e3259a070202ec5dd2989013625c86dd0e12142c1e9854d0305012e25c84bb0f160a0c18483b1005a027c0c180930a9a1fc201dc2190416392201bc04b009a1c1c01b81511f72038c13540378fea00dc0268707060a1084365865b000100de3fa86c5009a1b7427185290df61af42b1870700960c1421080370d961b2407a850d0ba201740a8816f26063ee47878fbf00e2204418b832527ea101c2738ccd1d0e337401d405d8316453ca9540558dba12e466b404d8fea1b1435e86dd0ac600dc388804b060a1b2c02691df0312061406e854d02a215542a7822b0a2a145c90083b10cfe17542f381c109ca09b411092cd0f423d7a026c7f5006e1c44025830508421b74362804d00e22dec3e8867100aa01742868ff5065a54aa02ec071076250543c340558a9a0ec4a0a83ab1d1501360258611029a062c3fa80370e220c1421086dd0d9601342e8850d0aae038403083a91d1501363fa86cb060a108436e867f0d8a1b2435e841502d6453c0b2804d093e0dd4a95404d97960294030404b8fea0c1401b86dd0d7a1b14364822700aa1054026871102ca01740dc83071bbe4b0424f83b10c060d641ec854d073e517c025405d8fea015402686bd0dba1b1418284210d961b242e884df0972143433888b100ee20bc1d5915508121fd43658037044e013438880550dba174428686bd0d8a10548c686c9060a108426f84b90ce222c403b8359011220bc141805d0aaa10d448e83c1193501763fa86cb006e089c026871100aa1b742e8850d0d7a1b1420a918d0d920c1421084df097219c4458807706b2022441783ab22aa155c2148c3700b902260258607263a155a03bcb7b0752100403b404d8d7a1b743628055082a46343fa8707060a108401b86cb01121bec195807d009a0002044c7f50d8a1b2c02a8707060a108436e86bd270a0ec40dc85d109be1444338808f1a92054478780e31a7a01c420086d5011200042918acc811f062c0528ff50ec9015601b86bd0d8a0154069808f0a4e03d60c2815101f1034e36e836b2319023e3fa87110a9a061202ac6bd0d923cf428a85170cfe0c242ee81b50b1e3b0c02a81d500bb1fd4113830508421b7435e86cb00ba19c403bc7f50daa0d0c5678acd13ba29645dc8a2680bb1fd418a86d5159e2b345638155159101563fa85171e7a1b2435e85dd0a2a0c240da858f1d86089c18284210d960d143838fb1062a1b5456689dd000204f452c4051a7861bec88f403b9d0e3a347448ca31c6e390c09d81b0806f1fd401d80370e1e1c1436e86c50d96450402a805d0842014436286cb0e0a1c3c31e864500aa450436e849500ee0c9c24f808f088a13d2047d1412a5502161fc858080ef1b14365807680bb0b541bf91d706f212e40474055a2820c8c03b40519bb6138c745404d9d0e14e4744403b8fea1c3c01b804d0d9233f49b3842106b200ec0718d0480771c3c36589c5000100de026870f0e0a1b2c36480370076059c67e837b12c20f5a021c41d083e308201dcb7b20c218f4340805d028e0144222850f0a22100c0534037809a1c1436e86bd0d8a1b2401b841507ea1fd42108b7b00760174a708dda807712ec6a58518806f0134364822d0fea02142108b7b009a1c1436e86bd0d8a1b2c36483a71d0e3a34744841b0076396c0698219006e0b7c2e884df0cfa3664021813507ae18ac30f8dc91f8e390c742857f121e168201bc0231d1a396c10c8e8701a63a2420d8b7b102218ac2fe83d704da073c30f80b70dca01547868037199a1ccc6ad84e7042d00ee3fa8705074e10843658e89009a3a1c0428b7b10221b74830863d0c8a1ab402e81470622356c7028d99093a03ac29f803b23863fc4741408581ea08ec04240f58fea01343648cfd20c2051c5bd805d08421c1436e86bd0d8a105407a83a71bb503d62f385d70512376a042c6dd05be174425c878a809b1c3c365804d0e0a3524053404d84aa204432186dd0c76042c188804d0e1e) (q (ReplayFast.packedGroup 6 0x39e36e84e2810f1b74180836b010e12cc053404385fe52fa00cc043000e0d6c1ae80e7070200642a48101876246740e98f2b1e2a222c28b401981ce001c36490cd00861b2c36286bd00760d5436e87530cfa1c3c383835b0aae075c847804b229e027c00c802b01e7058415081971bc24f24316829300b50066383855703ae0e043a986dd003214341ed40e7800e010c36586c50d7a00ec1aa86dd0ea619f438380e70aae075c025914f018d039e2a480e706020c0c4458f2b0a2d039e2a4938507620e54068c023004e07e2063c49302ee54aa025c6dd289e03cc18082f30a1a060a021c6cb0d7a001c01d83550ea61c3c383835b0dba010c1608f5f01ce155c0eb908f072a03ca021c0070b2a012c003835d0c6e102c36490cd0d961b1435e803b06aa1b743a9867d0a6e04040688dc9052a189c3a8908f05e20ec41ca80f30a92096439084b90b461ccc0cb8de10bb2010c06387251fa60a7c10a8d848203012c00386cb0d7a00ec3a9870703fe04042ab41ff86aa075c84786dd072a03cc1c985e083af1b741d4859d071607fa025c00705721b1435e83550dba1d4c33e803b0e1e00ac0118f0b0032087c14682910096178412681870a1a32ea025c50b0a22114201dc2690d7a001c02585ab0882075c9dd85110a1612ec25984470dba0d741aa86c509ae09ac7e38ec307f6508c1d2803a84d715541ad86cb0d921c2a134c6bd000e012c2d583090a16111c58b85dd0bce17541ae83550d92038c7dc8d492846352c12394f9074a1acc69a404b800e012c134835d01c63ee41ad919d03a6242c195817b04d50cae1ca818885eb11a422e891684d3001c025835d06b646742a682690a2d012e003835d0d7a012c2a683b080971b740718fb9072a09ac181804b05e90ca628585aa857b1fd415e43278fea15f2192c7f50cc907163fa81c486471fd421043158fea1b42188c7f50d9908263fa8208860f1fd46a9425f8fea097a17dc7f518050b9e3fa8a9a85bf1fd417d40338fea00ca16cc7f50a110b5e3fa8d2a856b1fd44e642998fea5322144c7f529dd09be3fa882284cb1fd455042638fea3f9a12ac7f5207509463fa8fe4848f1fd4388422d8fea2c42115c7f51275089e3fa893884431fd445442178fea2292107c7f51425082e3fa8a3c840b1fd451c41f58fea266a0f8c7f512d907ae3fa899683ab1fd449741cf8fea295a0e6c7f51569072e3fa89da838f1fd458141c18fea29aa0dfc7f5137506d63fa8a7083631fd458541918fea264a0b5c7f5147d05463fa89fa829b1fd458c413d8fea25ca09dc7f5144904c63fa8a46825b1fd453a410b8fea2bea07fc7f5157503ee3fa899e81eb1fd455f40e58fea262a070c7f5156d03763fa89b2819f1fd44f640cb8fea27d2060c7f5140d02fe3fa8a82816f1fd450e40998fea2c1a04bc7f51345024e3fa8abc811f1fd450040898fea2bfa03ec7f514f101de3fa8a3280c31fd4574405b8fea2bc202ac7f515d901363fa8acc808f1fd44f440378fea2992003c007071e00da003c0370dba1af4362804706b20d5c02680070762008c8ce85d109be19c404e81f5007605c48288cba807702f46a240078d8a1b74271804d0d7a00dc2b1800702fa05dc04740078d8a1b74271804d008e1af43658563000e0c942e8850d030615343f88d49091e0a9c6a740078d8a1b74271804d008e00dc35e834305ae0b6401d80dd0c52001a01dc6c50d7a1b7436580370ac6011c02684e3068619fc03081830a1e1ccc364805b00aa1bdc828824d04a21d442ec8de12792033c01d8afd0c5a065c03e844b039601dc3928191083e3b7463840779a22333c20f8c7280c31b740b8854d0a321f742d2405b8fea1b740c1850f00aa1c44315869320a200ee39985d91bc24f24067803b0de600c43a8841f0ed200041cb81a316c101560c187330a6e152482881970bb2378402180551c260a7c6ba4055883a06446388d8908a60302021cd11053e333a003c7f5008e013436286dd09c61af41a182d905ae19fc18b86cb006e158c3649155299e0d3c06e87110a32173ca1b81eb0a9a1524399800700c23fd49d3840b0ea2314c0cb82570086374c02a8c3d1a290156107821519e606446c140438fea1c4417885371f461c8c3e9872f040a13e465540078fea533c38882f10a92153429b823904ee01c405f82b9080e09bc183856500aa001c66e80431d3d015601d8e6100aa114c05a4055991e083c64e400798da1ccc02d87230e2a1f5c397872b00aa01dc2cf80891dba025c003845303ce3902044cc8f0afe326203bcc9d040a39aa02ac73318da1c8c397876900aa13cc1028e9e80ab31b4399862d1fa63a6a026c04706ae1b1435e86dd006e158c18a832d00aa029403b86fb009901de3fa804706520d5c01b83150d8a1af419184df0d921b7419684b90d96158c02a8071080231b405280bf09761e2c03b828302e214441df81c10e66245c12b825118ca1be41d58131089a071c17386f50e22107c10c85de80ef011c1ab8037062a1b1435e86dd065a158c02a807124024224052818301ca1baa02ac6c50dba0cb425c86bd0646137c19483590d961b24030805502e206b42aa804b0e0e153490083bf07564e443904055897212ec3c580550a1a012c199818280ab1fd43658733097212ec3c586c50d7a137c36e804b0382) (ReplayFast.packedGroup 6 0x440c08381230e0e45bc1c786a50dbe448c7748edb0df61144336808104860602038c019055e01c2074c6c3018501c613b870701d21bec13480e90df609dc0388b4d0dea0dc493d819480e3440c13b90cf00e249ec3fd838f030101c688180e90df21bec03887070d4a1b7c00c815f00ce0dc41b7816302fe0124000417fa19e05fc21183e1030505fe6aa8faa82c71c1c00c8129025601d40368029080212ac0b1415fa206433c0af818482c7012430289d301fe4d54510415fa20603a494d86fb0e0e14ec00040e9aa7a01c4383827080e31c1c352868f059e0e34a11823300e203a4296870080e3508c352842f0d1e440c38382770dbe1bec0bf84d71b22134c0bf81ad01c646f403880d71a02064c6e1816302be05b439686c905ea098a179c48708f10b5e00c89cb00c60d1c16b4111871e0442034c069006904be847812e85db0e0c6a342eb8e0e2baa012c6090049014e120805285a71c1c56742bf8e0e28d215ac70713d50a86383899485271c1c5594079871601e212fc3d10e9508ee2788410842b1c1c2b0415580c60552010c6b70041004e25a801282ff0e342c5413f80c60bb206cc4450d29031e36f86db07521b7429a8c30814704fc1d4405b9e6e05fa012c0250145014e01194988033014c57980190476016a029c0190a0e016c031871314c61484186825f0012000200cc0c7003a00640298acb00b60364000942313ce040e884877f050d036602d94230f5a045c4f340c794c6006418b80c70d4a007436e805300b62b2c03181190e0e040c06c89e70d1e0b841ca8214818f014c5658019062e0ea4123805302320a4c2768da50a9a15146d18d7500b636942a48da10f8a114c638914f00c6031a149c019062e0ea412382931b4a15342a285491aea124c6618da1229e1f142298c708527007436e805300320c5c02d8925025204aca5a8ef30a3201d401485e307be17545318af3186a1d6c2024053803a006402d831700f6000402983170525006602d8019003a28c428089e700c60a84579886114c613143468ae7204e207c76888f685431b9c02d87ad0002014ea3a87d880330074518801915e6440c579805b14c61eb4000810300a6264423287d880a7016c0318aaf0a463c2418681590882182490086f700a5006656586e7048e0064a47805b00c63e844188719204e2b9c53185ff28b2279a14dc35508650a5e1c19058852b044c0c984eb095e1f6a149c07b048d09a61c7826885231a6c102428d88261d8a13ed20f1ace3d0a068c48709ba2fa440c402b8056034210ec48d090e02fa101c06301e9074e0b6875e810b018ca96400f868e003c04241d18cd6144a073c68d020216c412340a5a78a0e843b693031fea20443234079847a1b7c13e837d03a601e2043c2b50a42148c4f74063843a0744031824680d30b3c847808721f5018e10180e700d202940348203059e08740e880e70dbe0e04146939713b2258c2fe844d05764234031428d80d2080c167821d21f5018e03185d105d509c601a826284d70afc7ec4269a2de044210ec21d0407080c034425984c202ac28d421d83a201a41c080e70466084e1308262840700d410141d183a201a2101c0e70e79074607381bd80121cf2073c06907020c12034c38501ce01a4035c21f14b901a610180e703a201a41c0835b06ba0d54387873d0616182405583f10f2a103c0de940f08d252f48c7810d00d6459c907842d043a4fe2101c06907022354073873d06161824055801707120cc42aa862082c30d4c3a740e781ce17f436e81d100d20e141c0933b02c2000418380ab28de42842c3801712f2126c3379323241e245c52888d90cd2080c50883af0692084a0b0d45b02c1094e36e8353052d039e0e880690d1e0e041298247000e039c46a82f9063a44141a9874a84a71b740e880690d1e0e04123800701ce235417c831d0a9a09641d583a9059a19a487386ab067e143414d8253030d0966034838523620964508811914b109666c983b31ae9074638281d1070a298a11fc4b7009e08fa10fc51f003907460e883850e0e00042438a5083a301a41c2821f016a0c2c6c38069070a087c05a83810c1202ac1c481d112f2119400e823b8a3e0e6a0e8c5ef28c2201c40187af0f72074400e90bb14a1074613b830b14be42842c385bb076251d483c83d50852245c00081d126b646dc2b78aac843f148c1cd42159b321bec6ce41ff8d3e0b4a0d2ce051a1254ac0c78fc31b89003e5d783bb046e069400741f98c4a1b249da41d78d8a138a0e8c501073214ca0b4c3a91c09058601b80b50a4605a2080c0070d9d03ce2da81d11779039e3e8807a814b17f416787e9020e08f4891838d0dbe1a3c87f837f21ce05cc3b593a304e1021e13082951f2902161629428809700e41234021805200840908a4880770bec000401387fe2fea003c6c50d7a001c009801900761b2c1ca80850df614a4025808702e60f6a043c01900261b2c36286bd000e00ec04287050a52012c05584a3229e1bdc37d839528460d5407386c9219a0d6c36e81850a1a143c2e885e105a203ca042c395014e021c32b818b030a0b440528283010a0db2009c03b000e0584382835b06ba508c1ca83b10202467411d81d31e163c54009818701be3ec2009c1731e46004ca7c4161803200ec00386bd0d960e549c2843d014d))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec02487ed0a9e40c43fc4049800e30ca020c6a50d1a060400581010b4e45ec96f81a30db6012406980070d4a1a3400581010b6616d42d386db03de15ec02040498fda0fd4092854f04e220341888048830314a40698654817f084c0a7807701ae09940d4948b030202fc104847101c906a696f87f9009a042424381a30322018405a83a3086e38440ff823900aa1ba430a81fa81af119406b8181832204260c0856e81af04240d180e51a4a072c1cc80d7102e161a084c10903da06a42b7819083db180434683dd0d4a1b6c31483a329161a440038407048a12e436c410988ca06a424381088353068c0728d250616072a084c4650b7e16f42e08181035211d408494750c4a0a220d4c7bb1dc62ebc18581f0830316fc2de85c1055e02cc862877505e5053e383821300ee00043fc81a30026053c0da826303023b0409a81f506aa0b342b785ed288202620c0c013036a068c0cb81810269065e29686db03da08420c0c6db0c520e8c029414f8346004c36d803704c6053c31483a300a63b020a7c2df1e0e1fe209ac31503ea213c06540d78a02002ca1a408d82465312045c08d2646022c18440cd87fa41fa028c0511a8901662918000805f06046648d4501ae1d241d380510a6e3a846d28e9d026a053c6648d4501ae1d247508da50302014429b83a71d3a065c2618e990836372c0d4802f019a114c96987310e6e164c3da8207092e27dc02c41979992351406b87491d42106c6d281351b964a846ae8179195a033422992d309ee1cc2028c051199106063838cc91a8a035c8be81ad03021c1c75082a71d39060603a87070db6150202ccea118b2369474e8dcb1d46069c09a841b1c8e01640a7ccad02f20a7c6ae4059805e033422992d30e5e29ea028c23300a2071c0c0819701ae30c405d829d162d014606b81ad029601d41198f0f074e1d246ae805901ae3c3c3a491b5029e199c131816320864ef4145805080b33a746d28ea106fa016474c43a781ae1d242aa90471e1e08cc0d28667056e02ea130c5551b5d06560ca8f9502ce0e9a0cac167032a09841d3c1d704c50d0e091835705820d0c7a0408d811a4c8a17cd043089200641e682f885b30c1416c43a193c654b21cfc16707550e6e2998cba84b70c8c3b240c38d1e133c061424ba29e05cc24940eb84b6092c37f867a80b303ac261853900b108fe19c897908ca02d2029c3c300a614b4221843f009e08fc24f85d100410e3668383ed0791058636e8501072a05821c5c281072a23521c2c1e104cd07de36f86a70d1e1054167830f0c4e36dc9da83cf03ee1a2a1bec3c7257a1fda1bdc3f31ae23d821bcc0cb068e082a00cd4cb0031004e315801286eb119c00c426b84d6006201cc0390031069e31581a686e31ac400c436f8c5617ca193c62b064d0d7e263801886b3528c00c435787d60062012c02500310d3e315845486931d1c00c43158c560c52188c62b0621028631580a0868717e400c40df8c56037a199c73500310cc63158676865f255400c432d8c563112195c66300310c762f48018861b19bc00c43098bb60062181c65d00310b9e31582e686034cec00c42ff8c7e006217ccb7d00310bd6315918085d318ac94b42e38c56488216ec58d00310b6e46c801885af4d4400c42c1a99e006215dc4cb00310ae694c8018856f113400c42ab8c5645a2138c62b221909a680b801884cf409400c42499f960062123c5b1003108ce3158246845b16a400c42138e0a00620ebc70f0031071e3258018834b192400c41978c8200620cac63d0031064e31d8018830318e400c417f8c4600620b7c5fd0031058e2fd801882bf16e400c41438b6e0062097c62b0581048e15d8018814b193c00c408189420062038c49b0031014632880188067018c37d87648027004c0b3838f00a1004e00980710e0e00cc040862904c100fe0e3816b021600fc0a840818e0e00d40558f950616459c8b482e880270e841c7870700e21a9400c82db223e08f4847934b212e0b74a9e81230e0202040198163025e14b439480a51ff60adc15c82ab04921ce45ea802d0f9a093c00986c9028a319a097c163003201c4383911f211e4d2ca9e86df0d4a048c04087010066057c0d1812f028620440eb8f0f014a3fec133819682871a9438090970cfe19b49a5908f047a0b6c383852d014a3fec15b82b905561ce45ea86cf1ace162412781df105205140a182e282c701c4383908f269654f40918081094504be0af81a30d4a01c488f908f269654f409180810e021c1c00c834722ca058c097821d023504be975816f025e45040f18e750a7239da0b1c9450e2e37e20afd34b2a7a1c1c00c815f038e28ec498893300c6334c1a387a5104a20ac8b286c90d961e0c38f819f03423a3474491091bb20ee20afc01900e21c1c847934b2a7a1a9409180810e0200cc84b82dd047a0b6c0af816b068e09249d0852d094602941738bd51cea2d4c3ae403f807e08b20afc70700c6334c290882b14321c7c1a383b9055a0292091c62902be048c0f8851f12d5057e314870701f6018c37b8e8a824718a400c81a3024625c48b281f4824718a428f819081030b6c84b82dd0abd01c6038827722ce1c1c0af908f006a460c881855101024cbc8868107024645bc1c78767032e0b5c0d2415f81021c1c0b386f9042502060388277221a) (ReplayFast.packedGroup 6 0x1ba05ec43b08ea1bc41f482948173010405bc6e7046502be0898119009a028e35484fb09d60fa40db87f881431a9c080409d82c611b2043c3710d9d021636d8629078501ee218827480df1b3c39f8ba480bf12e4016405d843a0b9a029d4ff00a5016e18b801480a7084c000848d01690126098820b040a026c05b40418a4a006201ec17f0246028c12440278032149c29280270067165c05a8ab30ac22b3c1178481086e13744028aef0e3204fc2d38aea804f165ca7d80b50be200642928027106a20c43f08719045e0e4415693b7027e458c4c38aab0ec22742013c0b5009a1fe46dd822e8047153400cc70700320ec40138023270a1b740198305007a42ac8f9825301a612cc8ee81d709de3cf432a868302b209942488a6713d641ec10a403d876200cc182803d0646001c3a0403d80660c141d88e8b07520eac355800709d100ce00c83b102e205f490085150a2e17542aa80070e8a06ac079860700be16cc8da4019803250dc00c807b023e0ec401380d3270a3d7425986dd01da178c326805b0551006638380330762008c00c80bd08a20e7c65d40338762008c00c8033017201bc06d855703ae1b1c01e80a1199100f600c83b10066008c05c80db0aae001c35d84e90d8e075c3838faf02ce00f40248646807b426462c403380320ec42288cbb02ce00cca0a80488067010400c83b1037222c42288167197600cc9c2832300921d940bb939303e6095c625805d007a0f943f381ae808300642288167197601041aa80498e0e0ea2020c01908a2059c65d83b10e0e0ea4a0a86ab09c100ce1d8802300da02e40198503000e055a019c45102ce05d4087825a803300cc383801908fe0eaa00cc3b10046009c092806d01724e9403a8557006604ac19b91350482505402082570032017428b404187620904013812b00660e749d292c70aae0cd489a825f03160c8c02080df0149010672f8e0b076e39ca00cd38502ee095c02e8019026e0744994846f08b60c4a019d2c70762009c092812b274a051c2ab8553004601b405c813300ea4e1468b8033013a422c1ef8e97016a191c0bb84570fc500ce0998821116206ec6c783231d1605dc1ac8f51265100561098013008201240c0804900661c1c0208063042617bc009808519a6209c41587730f7e1f8438f8053055e43c400a946129fa068c0cf8a53116e066c536405380261b6c0438979067218a41d18ec100a602d2043c08500c6334c40f8f01239e0072042c0130db602144b4862907463b040298086810b0abc0428273046a1dbc86289d0810b02bc4dc404980661c1c02082130026030c0248085137208fc057c1091369021607b80630bde0a144b483a308ca4b7c74380af100a1c6404280b50a462e2a057c46525be0e8c07b8ec1015e3a6c0038e750282053c360868d28020cec0688e9f04761e8c0d382ad04ba086c7cf8d0f06d232a20a7cec1015e08e41d186290d4a1b6c08087a10b2e093431786e90c16183c4eb40f788fa428439440498426010438380330186018c669882b0e3e01242fb83bc809301242cb8687002617bc157862d047e41ec0ac814f065a0d3c264917705ea03dc0c1414f80260abc11f85ef0d0e41ec0ac82ad00c6053c0bd800b015e12cc0b0417b8d4a040433586fb02c3056428a414fa9063a1c003800b1a0e0c4c8da817d0d1a0cec28c8b550aed03461d18ec108ca1c7400380af25be0e34189404980c6334c40f8f01104e1f8400985ef0d4a0054024823f175e171c317863108fa0ab4850897d07463b0438e800708c2385c05783ed0679012600a806319a6207c78088270fc217bc0248013047e2ebc11885c70c5e18c423e82ad21421ba44be4049802a018c669881f1e02209c3f08687002617bc35286db047e41ec5d781590462171c317863108fa0ab4850897d0c520e8c38e80070d820d84151914f00923d0454082e305d21e1412181ad179a1f8ca4586c7024a330c0d18b651981012600986db047e2ebc2e3862f08fa4284024897c8187084c01987070082018c35280c3001601640a78a2d0d1a04042cb85a7144603440b08cf881a326a44d789ad01a226c20a7c13f029e058623e90a106e628620a7c013103e3c040a788270fc217bc35294610c5e165c080823f0cd602d4779846502b216420a7c5c70c1e283c5d789a881871c1c02084b30a52422c06b40338082084c00986db0066002c06186cb0d8e053c30b8180829f02441cc82cd19e2439c26a84cd0f1d00ce3838001032e1a940d4867f0b564bfc0d18213032e0104383817b02c21a3c03186a50db60b840a7834f072a15040198e048353084c0cb80410e0e1a3c35286db061e12e40a792df069e0c2c1f18586832f084c020870702c2004c0c04161a86a165c0b085f7032d05860d486fb02c106a635281a9072a094a0d4c2cd06aa0cfc1ca88b121cd05ee34787070082084c35286db033a06a41aa82cd286a165c0cb85010a9e46c419f86fb1162363c0bd8350832f018c0cb8ec103da203c38f94fd05bd07b68e882de83531c1c10991770082004c0a78181943e0834508414fa142035e00080bf8a4602d2020c707029e084c0098041025a073c084823e80830004109814f00ee1a9436d80d7017e1a3402080498c520e8c3d08fdc80831a943468181001604042d3917b0b6a4b7c0d186db0082)) (q (ReplayFast.packedGroup 6 0xcc16686ab06aa0a6c81f833f03c20af402a85990b0a02241f9809280670b341ca868f2246508c083947d06fe1fa487f939500f205cc0b6825f0a6a0f2c0d78c4b04b21f9a00ac46321fd004e00a80330b32004c02a402f80820182009c00b0dce019c02480530752018401980150b2e53ec41a87bf072a1a3c3538013064e0d6c01780430aaa181c2a68c59019a16b2021c187030a433c125402f86b602d48668c85191a41a41f2802f008647640fe828e8087136c051402f86b613ec3539331163e159c1fe809f0c0e010a009c0330bda002c30685590da653ec41a8049016a03442e686e700a60ea4030805b072a1a3c063874b0a6a3a2c6d2802f06c6323420a84bd0025019e00a85970d1e018400c85450141018605b800a80a7005401985990b2e014a02dc015006616642cb803700a7015400586e7211e0eb40fb91228093002c3738069006e01dc024815d002a00cc2cc8597001653ec4188ee3072a1a3c37387b101fa4bcc02682310322015435483271f2603341ae863680930074018c00b0dce0e5430480ab071200c2019c0150b2e43340304031a1420ec42a48232802b002ca7d88350fc20e5400a82ad055e00c4019830b295e02d411780e480670e5404b946d016a08bc0494031801653ec41a87e1002a01dc15782ad10623b8c1ca86e70bda534c23e8031016a42840348f9328da08c44bc81f502ba03f2018c00b29f620d43f08029845e1fe200ac00b0c1a1b9c1c886350b8217c42f6847d016a0c2c850806900fa28b404c815d1dfd004e30686e70dde20d43df844b015e0122005c0330e0e00cc00a8317002600c400583950052016c029823f000e09dc3a088d5074a02a496f8e8680b700cc005801300d6002c0198013006d00a600580330026018c01b400b8066005418b80130062002c1c080630052016c46a87410c1202ac185804f010a02a4064846b241e4d6c03382df076608d4192810901261dc410140c9806200cc00988d50e82005418b804f010a0e948bb82ab0c8d02a600a83170026013c04283a52142186c198836f0c8d016e018835b068a00cc009800b00c600a41c086a5002a0c5c30480ab0712016c0fe81f9000e019e16f82af1fae015202dc6db0c52019ca36400b8066002c003805a80cf450406f405b868a005402d815d0039016e85c8f010f364054000400b80620e54018868f0066005418b80130016032486793cf00cd002e018868f00661a9400586cf00622354019801500261b6c3a0805b0c521e44033c0b500b200a202dc31720e20e94624400b806200cc00a831700261b6c00580670d8e03a427e84ff00b600a40228317074a34bc2d7405b806200cc000851f0c2e0072019c23301ee00c402d8a67006616541068ab2806700c407b839500b602d4290801d0dba010400c8023000e2acc2a285490e821204019839318ce0d040758ba480b7508c0de4045872a02a2018c0ff002a0414165805b0bde018c076868722c643c43cc834722ca41ec7da88250f021e743f2819f0342063411885c7046e1dec1dc80310636440445782ad0562011435081c30b3607a47a88cf90e5602d4245871481db1c1c06b80630bde00540768053050a11944b440ed80c617bc16580ed20ee057410f89ee81db087c5c5405b81fe0414076805b0e0e011c00a834707064d5c08d80fb034640543ea81350f3e51d43c1810a823700541a386290002068c3ea84770039042e1a39357221207aa082c0ff01da00dc00a8105016a26dc031868722c64d541a38825105625e43bd871f047250e2082c01506724d543838523137103fe0768a6704660ad407b85ef01da0714343916321e20b1c3cc9077103e1e043f7815902ba3c0400e8baf0b8e03b40e2823301ee03fc0208023020a042c169910900820a8414982d3057e0bac9c8951515dd042e119868d004e4652082d163104a1dec34381c305de04141da40ff8032458c412877b0d0e42842c38ef308fa12642a5866b19f2245c2bc8597020a51748ca40f7842a08ca076c0ed006a03ce23f873c81db004c2b040df81561824347839507120c643c840db8b8a172c16383832679034e1f483f31d8a0152061c6750cfe16ac28c4075a35214040ac83231dc101767748159095247fa02dc02900b614dc119405b805208540a6402980b61c1c06d812d02d6017408580d300a6046496f80ed00521bec061402982d6042c08c92df01da002c06f80b52236046c0958029025201d4200827f09da05ac085811901fe03b407986fb1b8d03ce36d88f9031e1bf42068b5f1a3a0b843de84c10d0619e2076cdaf09da446c13f82e481bf4b7c6d684ed223609fc6e68e27031e348206dc70725be1c1c069805300ba036c03b81a31c22446c061804c81b71c1c069805300ba002c00a86fb009a04646d784ed223609fc06d40d381a6007206dcdcf1c52063c3e140d380ba034c38380b50a3a042a069c015016a034c19c82cb0d4612c405a8439023205743bc873b1d961f7c3c0953a81a702d438380d308721474096815d0f8d034e28e816a80bb1c1c02e40d1886e10e4070405d80ba14a4131405d80ba034496f8e7f000e098a068c015068e1abc131852909663d3c2d5804680df0e5403740c382323682037c23902de048c13681d9211a09ac39c806f04020ea4160406f8d1e0b74133822d06da) (ReplayFast.packedGroup 6 0xe200cccbb256a04ca00ac00d0751004e8bf8505060610ac1ba400d8012084a005c00903ae002410980090a620654006800b059e002433a866d00d208f41c7826b02de1b7c76c812305760b5c1af81112086027c22882f905c1002e004800a801b002416a800b832a3ba2004c00b001a004c3738233001203ca009c015003200c400a8019214211f4009800d00c617bc005860d0dde150c41a88310ca61a1c3f08719003651841d089b7135627444b486910f1a01d40ee4019816a003402c800b0c1a1bbc41a87e1001a018c01185430d0e1a0c05a80150032009c35589d1045e165c2a28100804f002c30686ef106a1f843df87b7001a018c2a186870d0a1a0c01180b500261b9c1d489a9145a10dc20b802912cd008e00a8013001a018c00586e7046600642a28543004e1a1486694351459005600680630016008c00a85428047002c00680630a86002c00680630d0e008a009c00d00c6002c08b90830026005401140298c0612047cf840d08b20ab40568095181d008e00e8713136d005600e84270e260c2c6c34013801a002c37383170752018c00983950466001c24880230e960f6c323952b02ca3eba009c00b001a4d9441a87e10f7e018c37383170752045c2f7860d002602ac850847d13a226dca3086330f2e25a415685cb054a303a009c00d00164d94418871900c602d429188350fc2420c08b831707422e2c4e88127092210dc7cf89e512962772006c00b001a1b9c00980b5214208cc2a480188027004c0148323002a002c37383a929f620e438f88311dc620cc3c188350fc21efc2f8802f0066037410b8221040a04ec107834d1f3e06dc32f905705620fbc11b815b016100ce01980cf039606fc20b8f9f081a0c840f882ad1ad500ce88481c9038100be017800c805311fc006c00b002a53ec4198783106a1f843df80130c1a1b9c00684bf0052082c065822b044e038434e95412202072408a81b500d202d420b84831f3e08bc0db82b1051900a6006800b0dce0054a7d88330f0620d43df860d006601a401486a9016a147403b80010ff20a6434e910109f602f2019c00b29f620c47718032801b002c00a94fb10623b8c419878300260104006803f008603743d881be808744248e7820e807f033c8e781c0801b002c373853500260054a7d88330f06010441a87e10f7e18340838069025602d406a803f019e08140ea81cd2a820d1c162869d082e120c7cf822f036e0c7c1588413001a045438a403f8a3a10e4a7d88330f921e0c41a87f30f7e1834369869b0962026c02e82c3007e35a403b910914aa072c1bd80c0807f1e0c01f8043129e072c06e8481081a046413087b2808728b4884808e8083082c137877d019500a60098046802b00a40228049036a004c065838300160054a7d88390e3e20d43df88311dc6415c5d785cb01c2018402083bd05660eec1a5834509f614dc0ad82370b820d34113822b106e1d543f084bf062e183402780b50156010ca6984751bb2104c02b90af1971013e27d85370d6e12fc18b8481045e06dc2cb8dd907d24aac8da90af1d3613ac7278121023e3032020c18f0082103405a4049801602e400a40458016183437788311dc600a4019c0130065010e05a847d0912121423489511dba3d1c13e819908e632d2020c4fb02b202ac30486b7001618340ce818f030611e423d837708fa0fa484385d3297a20f421f824306d600b424f856300e601b440584e9025e1aca019c037239e011a014c013071e4c1c01a80b50322105c3fc40158026002c00a838f05aa4c1ca4680351dd202d40ac8029082e038404d804c805307ac04d81f4802b002c37382330016004c0148041008a0ac415982ad0086165c30686ef10721c7c41a87e10f7e20c4355804929a611f401990a1016a08bc00a81cc80671f842cb94d308fa08e413b8ee30fe61fac18b804f016a122c029834d00b600cc34882f100aa5424a9a87150e56079c0d982c90ab60d940da405b8fc2534c3f58689089e15a2029c1bf0e26032a027c59701563d440e1846907aa15c42b680328093002c0098045055a08e42f585f10bda02d47a8804f006601242b886d6809f08a485094330b0e15c403d40498016004c02282ad04723d4405586e7006614d4346857108d211bc28d90471106088a022c5970c1a1bbc41c871f10623b8c41a87e10dce0e4431a83bd0b8217c423e819d034602d485080450a6a1b1c2ab404582a22ebc0964043808200a4355800b03220abca7d8f7500161b9c1d58597072218d42f585f10bda11f405a90a100c200cc843868d0b66076c2f285dd110614d4303855c8053004c19180288083004c19140298026002c023802929f620c47718809006d00a6005804104aa00a43ac4041a2aa0642014c0550322013401b800b0026011c014813880670264389807c805300a4850847d006e036c32c87f880531efc05a80158ff2034c0db4013872a004c014801500520e540098353059a1a3c005860d0dce1bbc41a87e106aa40fc19385970066093c11981ab0716191c1328bd6806700a4009800b0dce45640f0868f06aa0c9c2cb953500a900a600983950d1e002c30686e700660eac02086ef106a1f841aa88d5064e165c02180290169010e280939b04720e541a9860905023e4c022804f0a62309433d404180161b9c1ca825f0026))) (q (q (ReplayFast.packedGroup 5 0x3e004809d08d210fc96e40058012075c0008005043e0122002c00d0012165c123822d000a075c000851f00aa00240eb8001045a165c12386b9000a002c28f86c902be3e2c41a88370fe61d543e081e1001e015c00482c1004602b40d180150332044c27481df229e0d5a02bc0011f1620dc3aa800b0a3e25e43d4820f00a2068c13d8113033202cc0e7400f80123e2c41a86990c26091c0af81c7001e0a5c0f8808f0bea02d405587cf00c9003e004859703ae00047c588350fe61f040f088370eaa008c05681a32a39001600481d70016000402b8227045602640d880cb036a184c34c95351f1644bc3448383058e216449185c30b9220c441c9341078a03bc3d7877b1dc61c7c2b5836500fe003c002405780b6015c7c581550b8220c44f88da714dd016e4f9886114c1015e34c861300c647dc0aa9126805b483c48b88708057015c84540179976160c09940118d3a0a42006c00d072a00240b78011016a02ac1858389002e00ac087810d0c36188417f8ca1060500ae0b7839501560e240c4802b061a03c2015c6210ba609e446a4011802200342258262801b0034008c00903ad0036004800d0002508c347801b0022195c35484b3002a030c16882f705fa16ac0b688bd00b602945ff401182de0434a11839500560044033817907120b5c24e91190a324bd402f4011821a043c1ca80110d2e14143658187084a1d0404f80d9005900ae041816d00d600547818028801b0e5401583b10012015c037839500560ec487f94230d1e195c354800d0586030c080832902b2018405581a5013901860008061060e1f641fb819080df0e5401583b10d7e0ca4004805b86020ec402d8057050613fc26884fd01b20bfc1f3920d015602740ec830280bb14dc027805d0a723a82006c00d00dd00f6006803c8077003401d4075801a21da039c00d01cd012e006804a80db00340b4406b801a074a034c00d0cc1019e00680a680c3003417d405d801a14aa02dc00d2619015e006853280a7003451a4051801a0eaa027c00d0a5d01260068560808b00344f54043801a2aca020c00d159d00fe00689948067002411c80328073002411c800101ae00ce18e821e806311fc005402f806200cc01c802f000100e600080bf001a2acc00683af016600d42988d1320a202ec88c806d0f4d00d600680010cc2056453380b30c3a1e6487883871e121eec2df853d08f100ce0068031000225d401989790f321e741434033801a00d41c782d88063218408b80010a4602d401a8a10805f00d405f4029801a14cc1cd8ff500a1009e00683a90dba00240bf806f069209248a78342804705fc046401b8a02) (ReplayFast.packedGroup 4 0x72005c013003500160048013009e002c0b1800500a230c4751801903260294045808100e2398c00b8d13035a1d2410c92eb167e03140a58ea11b4a357420f83968033002c0288013009e0004011801f0dc20062011c013001601440008d5700b9002e0058013804602d403a8009004602d4015802d0882004c0a481531e0612e4034828300520cac028402d8012110400386dd0cd619cc25c91b500e6021c0d292dd19f5008e02c804d0046508c011804b001e1a6c0039519106a20cc3b9878300121b7401b807705960e5446a8741093a0adc0c8811d03ca1c6c1c280548047003ca8c88330f06008c023910900ed008e004800f08fe546441a87bf000200dc0238793032209a402a88150ff1005635d86c3061d003e0078045002a012400dc21f0001003e004800f0092000400d821e802b002423f804900021f64019803f006a010a007c0490002003c0298041002a040c02240158002012410f800f0082014c08c804900c6508c00a83950e963662007c0490002087c0188049001e1a3c013802f0089003e00480010346001c0248063001e54042ba84ff060a01b45f081e301c60cbc3ec400f801212cc36e86c7048e008c26b81450012069400089c500763bcc0bb800e804700240a1822d048e1b1c0d284b310e200b482283750075)) (q (ReplayFast.packedGroup 3 0x4400a8001001e000c0d18012802b094408e802703e1004e17680270279004600083792029002e002801d000612cc0078037001600440ac91a90ff2002405a8001001e08943df80030c3242fc81e91c7015a0fa40c8803d10e100460088f9110623b8c82b80468023002477e81cb01ca0b1c1348d650c2603d2005c009000612cc36e800f0d86024427f80150a8e244416183b101f213440ac82db06ce20b441c8f911f1603d2002c0010a3e003c01b87130706011a001c01304c60024007800b000a000c133826903c2004437688330f0601dc80582b9008d000e0058055001e00040058017009a000c3fc40178026) (q (ReplayFast.packedGroup 2 0x18c00480050016000400181a50a46428405a40038016001400889b7001e045c5088009001e045c003800300021b7401c845f00a21bbc01088310e32409c3ec8a5f004a0cca002c005003900460058001001e000c0318ee102b2148c05a91a9043d002e191800b001e00dc00283232a361e6c0018251023a) (ReplayFast.packedGroup 0 0x12075c018800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29515 : (runProg 6 (evenMask 217) (s29515,get4 s29515 0) p29515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h96 h103 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29515 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z967,Z5406,Z967,Z967⟩,⟨(R Z1813 u103 103),Z6474,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2785 117),(R Z7441 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4296,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1150 u31 31),(R Z5657 u103 103),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2033,(R Z6784 u31 31),Z2033,Z2033⟩,⟨(R u121 Z2945 121),(R Z7730 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4559 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,Z5809,Z1326,Z1326⟩,⟨(R u124 Z2285 124),(R Z6979 u47 47),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3263⟩,⟨⟨(R u78 Z699 78),Z5250,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1500,Z6150,Z1500,Z1500⟩,⟨Z2634,Z7200,Z2634,Z2634⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5457 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z6550,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2834 117),Z7469,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4352,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1176,Z5696,Z1176,Z1176⟩,⟨Z2072,Z6833,Z2072,Z2072⟩,⟨(R u57 Z3014 57),(R (R Z7788 u31 31) u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z535,(R (R Z4584 u42 42) u106 106),Z535,Z535⟩,⟨(R Z1367 u31 31),Z5864,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u46 Z2356 46),Z7022,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3341⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5297,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1594,(R Z6224 u47 47),Z1594,Z1594⟩,⟨(R Z2691 u60 60),(R Z7259 u31 31),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4196,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z5495,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),Z6634,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 Z2896 128),Z7572,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4414,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1233 u96 96),(R Z5748 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2191,(R Z6892 u31 31),Z2191,Z2191⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u4 Z566 4),Z4660,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1392,Z6006,Z1392,Z1392⟩,⟨(R (R Z2479 u47 47) u64 64),Z7072,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3413⟩,⟨⟨Z859,(R (R Z5353 u42 42) u106 106),Z859,Z859⟩,⟨(R (R u32 Z1632 32) u64 64),Z6322,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2725 53),(R Z7334 u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4238,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1118 86),(R (R Z5546 u42 42) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1962,Z6729,Z1962,Z1962⟩,⟨(R u57 Z2928 57),(R Z7654 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4508,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R (R Z5770 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2233,Z6933,Z2233,Z2233⟩,Z3158⟩,⟨⟨(R u78 Z632 78),Z4718,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,Z6078,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7155 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3496⟩,⟨⟨Z917,(R (R Z5375 u42 42) u106 106),Z917,Z917⟩,⟨Z1761,Z6402,Z1761,Z1761⟩,⟨(R u117 Z2747 117),Z7412,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5411,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1817 u103 103),(R Z6498 u31 31),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7448,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4308,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,(R (R Z5665 u42 42) u106 106),Z1157,Z1157⟩,⟨Z2040,(R Z6790 u47 47),Z2040,Z2040⟩,⟨(R u57 Z2955 57),(R Z7736 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4565 u42 42) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1331,Z5827,Z1331,Z1331⟩,⟨(R Z2321 u47 47),(R Z6992 u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u128 Z3298 128)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5261 u103 103),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1513 32),Z6174,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2649,(R Z7218 u31 31),Z2649,Z2649⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R Z5465 u42 42) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1857 68),(R Z6577 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2847 117),(R Z7476 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4363,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1180,(R (R (R Z5710 u42 42) u103 103) u106 106),Z1180,Z1180⟩,⟨(R Z2080 u103 103),(R Z6850 u31 31),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7803,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4588 u42 42) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1372,Z5958,Z1372,Z1372⟩,⟨Z2439,Z7029,Z2439,Z2439⟩,Z3355⟩,⟨⟨(R u78 Z797 78),(R Z5316 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6250,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u124 Z2697 124),(R Z7269 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4208,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5521 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u103 103),(R Z6662 u47 47),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u128 Z2902 128),(R Z7603 u31 31),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4470 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1244 57),(R (R Z5756 u42 42) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2215 u47 47),Z6904,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u68 Z581 68),Z4680,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1400 32),Z6030,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u128 Z2488 128),(R Z7079 u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3420⟩,⟨⟨(R Z887 u22 22),Z5358,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u65 Z1692 65),Z6342,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2732 53),(R Z7365 u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4252,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1122 86),Z5554,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1972 u110 110),(R Z6745 u47 47),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2932 121),(R Z7675 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R Z4528 u103 103),Z387,Z387⟩,⟨Z1305,(R (R Z5777 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2238,Z6939,Z2238,Z2238⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z644,(R (R Z5198 u42 42) u106 106),Z644,Z644⟩,⟨(R Z1471 u31 31),Z6102,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2581,(R Z7179 u31 31),Z2581,Z2581⟩,Z3505⟩,⟨⟨Z940,(R (R Z5380 u42 42) u106 106),Z940,Z940⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨(R u117 Z2752 117),Z7418,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z982 4),(R (R Z5421 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),Z6510,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2810 53),(R Z7455 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4314,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1162,(R (R Z5670 u42 42) u106 106),Z1162,Z1162⟩,⟨Z2047,Z6808,Z2047,Z2047⟩,⟨(R u121 Z2977 121),Z7754,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4570 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5841,Z1338,Z1338⟩,⟨Z2339,(R Z7004 u31 31),Z2339,Z2339⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u15 Z710 15),(R (R Z5273 u42 42) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u86 Z1535 86),Z6190,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2662,(R Z7235 u47 47),Z2662,Z2662⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z5469 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R (R Z6592 u31 31) u47 47),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R Z7486 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z296 15),(R (R Z4381 u42 42) u106 106),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1200 32),(R (R (R Z5715 u42 42) u103 103) u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2095 57),Z6857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3038 121),Z7818,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4621,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1377,Z5974,Z1377,Z1377⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7044 u31 31),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3375⟩,⟨⟨(R u1 Z814 1),Z5322,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1617 32),Z6294,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2703 124),(R Z7284 u47 47),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4214 u42 42) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1107 86),(R (R (R Z5532 u42 42) u103 103) u106 106),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1937,(R Z6702 u47 47),Z1937,Z1937⟩,⟨Z2908,(R Z7620 u47 47),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4476 u42 42) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R (R Z5761 u42 42) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6910,Z2220,Z2220⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z589 68),Z4691,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1422,Z6046,Z1422,Z1422⟩,⟨Z2498,(R Z7109 u31 31),Z2498,Z2498⟩,Z3430⟩,⟨⟨Z894,(R (R (R Z5363 u42 42) u103 103) u106 106),Z894,Z894⟩,⟨(R u65 Z1703 65),Z6362,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2738 117),(R Z7395 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4270 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1126 86),Z5564,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z1976 u110 110),(R Z6755 u31 31),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2936 121),Z7691,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4540 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1314,(R (R Z5784 u42 42) u106 106),Z1314,Z1314⟩,⟨Z2242,Z6944,Z2242,Z2242⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u78 Z681 78),Z5214,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1476,Z6122,Z1476,Z1476⟩,⟨Z2602,Z7190,Z2602,Z2602⟩,Z3539⟩,⟨⟨Z944,Z5391,Z944,Z944⟩,⟨Z1777,Z6430,Z1777,Z1777⟩,⟨(R u53 Z2756 53),Z7428,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z5447,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z6534 u31 31),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),Z7461,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4330 u42 42) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1172,Z5687,Z1172,Z1172⟩,⟨Z2067,Z6822,Z2067,Z2067⟩,⟨(R u57 Z3010 57),(R (R Z7779 u31 31) u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4574 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1349,Z5852,Z1349,Z1349⟩,⟨(R Z2346 u110 110),(R Z7013 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3331⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z5285,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u78 Z1545 78),Z6206,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2667,(R Z7248 u31 31),Z2667,Z2667⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5479,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1879 53),Z6610,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u128 Z2890 128),(R (R Z7536 u31 31) u47 47),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4396,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u86 Z1211 86),(R Z5732 u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7834 u47 47),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4641,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1388,Z5990,Z1388,Z1388⟩,⟨(R u46 Z2465 46),Z7062,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3382⟩,⟨⟨(R u65 Z845 65),Z5333,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6310,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u124 Z2710 124),(R Z7298 u31 31),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4230,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1114 86),(R (R Z5542 u42 42) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1947,Z6721,Z1947,Z1947⟩,⟨(R u57 Z2920 57),(R Z7640 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4490,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),(R (R Z5766 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,(R Z6923 u31 31),Z2225,Z2225⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z599,Z4706,Z599,Z599⟩,⟨(R u124 Z1430 124),(R Z6066 u31 31),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7122,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩,⟨⟨(R u86 Z901 86),(R Z5369 u103 103),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1741,Z6377,Z1741,Z1741⟩,⟨(R u117 Z2742 117),Z7401,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4276 u42 42) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1130,Z5575,Z1130,Z1130⟩,⟨(R Z2001 u47 47),Z6779,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2940 121),(R (R Z7702 u31 31) u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4554 u42 42) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1319,Z5794,Z1319,Z1319⟩,⟨(R (R Z2268 u42 42) u60 60),Z6964,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u78 Z689 78),(R (R Z5225 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1496,Z6138,Z1496,Z1496⟩,⟨Z2610,Z7195,Z2610,Z2610⟩,Z3550⟩,⟨⟨Z958,Z5399,Z958,Z958⟩,⟨Z1793,(R Z6458 u31 31),Z1793,Z1793⟩,⟨(R u117 Z2780 117),(R Z7435 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z968,Z5407,Z968,Z968⟩,⟨(R Z1814 u103 103),(R Z6482 u47 47),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7442,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4298,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1151 u31 31),(R Z5661 u103 103),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2034,Z6785,Z2034,Z2034⟩,⟨Z2946,(R Z7733 u31 31),Z2946,Z2946⟩⟩,⟨⟨Z436,(R (R Z4560 u42 42) u106 106),Z436,Z436⟩,⟨Z1328,Z5821,Z1328,Z1328⟩,⟨(R u124 Z2287 124),(R Z6983 u31 31),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5251,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1501 32),(R Z6158 u47 47),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2635,Z7202,Z2635,Z2635⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z5459 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1851 68),Z6562,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2836 117),(R Z7471 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4356,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1177,Z5700,Z1177,Z1177⟩,⟨(R Z2077 u103 103),(R Z6839 u31 31),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u57 Z3015 57),(R (R Z7794 u31 31) u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4585 u42 42) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1368,Z5868,Z1368,Z1368⟩,⟨(R u46 Z2362 46),(R Z7024 u47 47),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3351⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5301,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1597,Z6226,Z1597,Z1597⟩,⟨(R Z2692 u60 60),(R Z7260 u31 31),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4198,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z5501,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z6642 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u128 Z2899 128),(R Z7588 u31 31),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4416,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,(R (R Z5753 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2198,Z6895,Z2198,Z2198⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u68 Z574 68),Z4668,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1393,Z6010,Z1393,Z1393⟩,⟨Z2485,(R Z7073 u31 31),Z2485,Z2485⟩,Z3415⟩,⟨⟨Z864,Z5355,Z864,Z864⟩,⟨(R u1 Z1663 1),Z6326,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),(R Z7340 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4246,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1119 86),(R (R Z5547 u42 42) u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1963,Z6733,Z1963,Z1963⟩,⟨(R u57 Z2929 57),(R (R Z7657 u31 31) u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4513 u42 42) u103 103) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1299,(R (R Z5772 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2234,Z6934,Z2234,Z2234⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z633 78),Z4730,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1455,Z6082,Z1455,Z1455⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7160 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3498⟩,⟨⟨Z926,(R (R Z5376 u42 42) u106 106),Z926,Z926⟩,⟨(R Z1762 u106 106),Z6406,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2748 117),Z7413,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z5414,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,⟨(R u53 Z2807 53),(R Z7450 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4310,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5666 u42 42) u106 106),Z1158,Z1158⟩,⟨Z2042,Z6791,Z2042,Z2042⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7738 u31 31) u47 47),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4566 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1335,Z5830,Z1335,Z1335⟩,⟨Z2332,(R Z6998 u47 47),Z2332,Z2332⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5266 u103 103),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u86 Z1531 86),Z6178,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2658,Z7220,Z2658,Z2658⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z5466 u42 42) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),(R Z6578 u31 31),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,Z7477,Z2859,Z2859⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4364,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1181,(R (R (R Z5711 u42 42) u103 103) u106 106),Z1181,Z1181⟩,⟨(R Z2081 u103 103),(R Z6851 u31 31),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7805 u47 47),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z545 u79 79),Z4600,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1373,Z5962,Z1373,Z1373⟩,⟨(R Z2448 u103 103),(R Z7034 u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3357⟩,⟨⟨(R u78 Z799 78),(R (R Z5317 u42 42) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6258 u31 31),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2698,(R Z7275 u47 47),Z2698,Z2698⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4210 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1103 86),(R (R Z5522 u42 42) u106 106),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1924,Z6666,Z1924,Z1924⟩,⟨(R u128 Z2903 128),Z7606,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4472 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R Z5757 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6905,Z2216,Z2216⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u68 Z583 68),Z4686,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1405 32),Z6034,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2489,Z7080,Z2489,Z2489⟩,Z3422⟩,⟨⟨Z888,Z5359,Z888,Z888⟩,⟨(R u65 Z1694 65),Z6350,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),(R (R Z7367 u31 31) u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4256,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1123 86),Z5557,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1973,Z6749,Z1973,Z1973⟩,⟨(R u121 Z2933 121),Z7676,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4532 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,(R (R Z5778 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2239,Z6940,Z2239,Z2239⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R Z651 u79 79),Z5200,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1473 u31 31),Z6110,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2582,Z7181,Z2582,Z2582⟩,Z3506⟩,⟨⟨Z941,(R (R Z5381 u42 42) u106 106),Z941,Z941⟩,⟨Z1770,Z6422,Z1770,Z1770⟩,⟨Z2753,Z7421,Z2753,Z2753⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z5429,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1828 4),Z6514,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),(R Z7456 u31 31),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4316,Z225,Z225⟩,⟨Z1163,(R (R Z5671 u42 42) u106 106),Z1163,Z1163⟩,⟨Z2050,(R Z6809 u31 31),Z2050,Z2050⟩,⟨(R u121 Z2979 121),(R Z7756 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z493,(R (R Z4571 u42 42) u106 106),Z493,Z493⟩,⟨Z1339,Z5842,Z1339,Z1339⟩,⟨(R Z2342 u110 110),(R (R Z7006 u31 31) u47 47),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3317⟩,⟨⟨(R u15 Z716 15),(R (R Z5275 u42 42) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u78 Z1536 78),Z6194,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2663,(R Z7239 u31 31),Z2663,Z2663⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R (R Z5471 u42 42) u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),(R Z6594 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),Z7495,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4382 u42 42) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1202 32),(R (R (R Z5716 u42 42) u103 103) u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),(R Z6860 u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3039 121),Z7821,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4623,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1378,Z5978,Z1378,Z1378⟩,⟨(R (R Z2452 u79 79) u103 103),Z7047,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3376⟩,⟨⟨(R u1 Z823 1),Z5325,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1618 32),Z6298,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u124 Z2706 124),(R Z7290 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4216 u42 42) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1108 86),(R Z5535 u103 103),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u46 Z1939 46),Z6716,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2914 57),(R Z7624 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4484,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),(R (R Z5762 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,Z6911,Z2221,Z2221⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z590 68),Z4692,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1423,Z6050,Z1423,Z1423⟩,⟨(R u128 Z2499 128),Z7112,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3462⟩,⟨⟨(R u86 Z895 86),(R Z5366 u103 103),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1706,(R Z6366 u31 31),Z1706,Z1706⟩,⟨(R u117 Z2739 117),Z7398,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4272 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1127 86),Z5568,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1984,Z6758,Z1984,Z1984⟩,⟨(R u121 Z2937 121),(R Z7694 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4548 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1315,(R (R Z5785 u42 42) u106 106),Z1315,Z1315⟩,⟨(R Z2264 u42 42),Z6946,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u78 Z683 78),Z5220,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1479,Z6126,Z1479,Z1479⟩,⟨Z2607,Z7191,Z2607,Z2607⟩,Z3540⟩,⟨⟨Z945,Z5392,Z945,Z945⟩,⟨Z1782,Z6442,Z1782,Z1782⟩,⟨(R u53 Z2758 53),(R Z7431 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z5448,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1836 4),Z6538,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),Z7462,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4332 u42 42) u106 106),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1173,Z5691,Z1173,Z1173⟩,⟨Z2068,Z6823,Z2068,Z2068⟩,⟨(R u57 Z3011 57),(R Z7782 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z517,(R (R Z4576 u42 42) u106 106),Z517,Z517⟩,⟨(R Z1362 u31 31),Z5855,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2347,Z7014,Z2347,Z2347⟩,Z3333⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z5290,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6210,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2672,Z7251,Z2672,Z2672⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3934 u42 42) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5481,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1885 53),(R Z6618 u47 47),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u128 Z2893 128),Z7540,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4398,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u86 Z1212 86),(R Z5736 u103 103),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u121 Z2128 121),(R Z6871 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7835,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4643,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1389,(R Z5994 u31 31),Z1389,Z1389⟩,⟨(R u46 Z2467 46),Z7068,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3384⟩,⟨⟨(R u65 Z849 65),Z5338,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z6314 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2715,Z7300,Z2715,Z2715⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4232,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1115 86),(R (R Z5543 u42 42) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z1951,(R Z6722 u31 31),Z1951,Z1951⟩,⟨(R u57 Z2921 57),(R Z7643 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4498,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),(R (R Z5767 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6925,Z2226,Z2226⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z611 15),Z4708,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u124 Z1435 124),Z6070,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7128 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨(R u86 Z903 86),(R Z5371 u103 103),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1744,Z6378,Z1744,Z1744⟩,⟨(R u117 Z2743 117),(R Z7402 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4284,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,Z5586,Z1132,Z1132⟩,⟨(R Z2003 u47 47),Z6780,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2942 121),(R Z7703 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4556 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,Z5800,Z1320,Z1320⟩,⟨(R u124 Z2274 124),Z6965,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u128 Z3247 128)⟩,⟨⟨(R u78 Z690 78),Z5234,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1497,Z6142,Z1497,Z1497⟩,⟨Z2611,Z7196,Z2611,Z2611⟩,Z3566⟩,⟨⟨Z961,Z5401,Z961,Z961⟩,⟨Z1794,Z6462,Z1794,Z1794⟩,⟨(R u117 Z2782 117),Z7436,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,Z5408,Z969,Z969⟩,⟨Z1815,Z6486,Z1815,Z1815⟩,⟨(R u117 Z2787 117),(R Z7444 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4300,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1153 u31 31),(R (R Z5663 u42 42) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2036,Z6787,Z2036,Z2036⟩,⟨(R u57 Z2951 57),(R Z7734 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,(R (R Z4562 u42 42) u106 106),Z440,Z440⟩,⟨Z1329,Z5822,Z1329,Z1329⟩,⟨(R Z2290 u106 106),Z6986,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5256,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1504 32),Z6162,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2639,(R Z7206 u31 31),Z2639,Z2639⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5462 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),(R Z6570 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2843 117),Z7472,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4361,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1178,Z5707,Z1178,Z1178⟩,⟨(R Z2078 u103 103),Z6840,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7797,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4586 u42 42) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1369,Z5923,Z1369,Z1369⟩,⟨Z2428,Z7025,Z2428,Z2428⟩,Z3352⟩,⟨⟨(R u32 Z777 32),Z5305,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6234,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2693,(R (R Z7262 u31 31) u47 47),Z2693,Z2693⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4200,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z5504,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),Z6646,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2900 128),(R Z7594 u47 47),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),(R (R Z5754 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u47 47),(R Z6898 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u68 Z577 68),Z4670,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R Z6018 u47 47),Z1394,Z1394⟩,⟨(R u128 Z2486 128),Z7076,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3417⟩,⟨⟨Z879,Z5356,Z879,Z879⟩,⟨(R u1 Z1674 1),Z6330,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u53 Z2728 53),(R Z7353 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4248,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1120 86),(R (R Z5549 u42 42) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1966,Z6740,Z1966,Z1966⟩,⟨(R u121 Z2930 121),Z7661,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4514 u42 42) u103 103) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1300,(R (R Z5773 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2236,Z6935,Z2236,Z2236⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z634 78),Z4732,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1469 u31 31),(R Z6090 u47 47),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2560,(R Z7170 u47 47),Z2560,Z2560⟩,Z3500⟩,⟨⟨Z935,(R (R Z5377 u42 42) u106 106),Z935,Z935⟩,⟨(R Z1763 u106 106),Z6410,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2749 117),(R Z7414 u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z5417,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z6506,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),(R Z7453 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4311,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R Z5667 u42 42) u106 106),Z1160,Z1160⟩,⟨Z2044,Z6800,Z2044,Z2044⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7739 u31 31),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4568 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1336,Z5833,Z1336,Z1336⟩,⟨Z2334,(R Z7001 u31 31),Z2334,Z2334⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u15 Z706 15),(R (R Z5269 u42 42) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1532 78),Z6182,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2660,(R Z7224 u47 47),Z2660,Z2660⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R Z5467 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1860 68),(R Z6582 u31 31),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,(R Z7480 u47 47),Z2878,Z2878⟩⟩,⟨⟨Z281,Z4368,Z281,Z281⟩,⟨Z1182,(R (R (R Z5712 u42 42) u103 103) u106 106),Z1182,Z1182⟩,⟨Z2082,(R (R Z6853 u31 31) u47 47),Z2082,Z2082⟩,⟨(R u121 Z3036 121),Z7806,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,Z4608,Z546,Z546⟩,⟨Z1374,Z5966,Z1374,Z1374⟩,⟨(R (R Z2449 u79 79) u103 103),Z7038,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3359⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5318,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6262,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u124 Z2700 124),Z7278,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4212 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1104 86),Z5525,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1928,(R Z6678 u47 47),Z1928,Z1928⟩,⟨Z2904,(R Z7615 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4473 u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),(R (R Z5759 u42 42) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z6907,Z2217,Z2217⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z586 68),Z4688,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1406 32),Z6038,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u128 Z2490 128),Z7087,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3424⟩,⟨⟨(R Z890 u22 22),Z5361,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),Z7383,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4258,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1124 86),Z5559,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z1974 u110 110),Z6752,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2934 121),(R Z7679 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4536 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1311,(R (R Z5781 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2240,Z6941,Z2240,Z2240⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u78 Z679 78),Z5206,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1474,Z6114,Z1474,Z1474⟩,⟨Z2583,(R Z7185 u47 47),Z2583,Z2583⟩,Z3536⟩,⟨⟨Z942,Z5388,Z942,Z942⟩,⟨Z1773,Z6425,Z1773,Z1773⟩,⟨(R u53 Z2754 53),Z7423,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),(R Z5443 u103 103),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1831 4),(R Z6522 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),(R (R Z7458 u31 31) u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z228,Z4324,Z228,Z228⟩,⟨Z1164,Z5675,Z1164,Z1164⟩,⟨Z2052,(R Z6815 u47 47),Z2052,Z2052⟩,⟨(R u121 Z2981 121),(R Z7760 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4572 u42 42) u106 106),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1340,Z5846,Z1340,Z1340⟩,⟨(R Z2344 u110 110),(R Z7007 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3323⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R (R Z5276 u42 42) u106 106),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6198 u31 31),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2665,Z7242,Z2665,Z2665⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5472 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1865,Z6602,Z1865,Z1865⟩,⟨(R Z2884 u64 64),Z7499,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z304,(R (R Z4384 u42 42) u106 106),Z304,Z304⟩,⟨(R Z1205 u22 22),(R Z5723 u103 103),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2123 121),Z6864,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3040 121),(R Z7824 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4632,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1379,Z5982,Z1379,Z1379⟩,⟨(R (R Z2453 u79 79) u103 103),Z7048,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3378⟩,⟨⟨(R u65 Z840 65),(R Z5329 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1620 32),Z6302,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u124 Z2707 124),Z7294,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4224,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1110 86),(R Z5538 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u46 Z1941 46),Z6719,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u57 Z2917 57),(R Z7634 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4486,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),(R (R Z5763 u42 42) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2222,(R Z6914 u47 47),Z2222,Z2222⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4702,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1424 124),Z6054,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u128 Z2500 128),(R Z7115 u47 47),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3465⟩,⟨⟨(R u86 Z897 86),(R Z5367 u103 103),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1712,Z6370,Z1712,Z1712⟩,⟨(R u117 Z2740 117),Z7399,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4273 u42 42) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1128 86),Z5570,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1998 u47 47),(R Z6761 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2938 121),(R Z7699 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4552 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1316,(R (R Z5788 u42 42) u106 106),Z1316,Z1316⟩,⟨(R (R Z2266 u42 42) u60 60),Z6953,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u78 Z684 78),Z5221,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1485,Z6130,Z1485,Z1485⟩,⟨Z2608,(R Z7193 u31 31),Z2608,Z2608⟩,Z3542⟩,⟨⟨Z954,Z5395,Z954,Z954⟩,⟨Z1788,Z6450,Z1788,Z1788⟩,⟨(R u53 Z2759 53),Z7432,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z5452,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1837 4),Z6542,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R Z7465 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4340,(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1174,Z5692,Z1174,Z1174⟩,⟨Z2070,Z6827,Z2070,Z2070⟩,⟨(R u57 Z3012 57),(R (R Z7784 u31 31) u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z522,(R (R Z4581 u42 42) u106 106),Z522,Z522⟩,⟨(R Z1363 u31 31),Z5856,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u46 Z2350 46),Z7016,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3337⟩,⟨⟨Z758,Z5294,Z758,Z758⟩,⟨Z1590,Z6214,Z1590,Z1590⟩,⟨Z2678,(R Z7254 u47 47),Z2678,Z2678⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4190,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5486,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u53 Z1891 53),Z6622,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u128 Z2894 128),(R Z7554 u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4406,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u86 Z1221 86),(R Z5741 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2131 u106 106),Z6872,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7846 u47 47),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4644,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1390,Z5998,Z1390,Z1390⟩,⟨(R u46 Z2469 46),Z7070,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3385⟩,⟨⟨(R u65 Z851 65),Z5339,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z6316 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z7304 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4234,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1116 86),(R (R Z5544 u42 42) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1954,Z6725,Z1954,Z1954⟩,⟨(R u57 Z2922 57),Z7646,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4499,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R (R Z5768 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,(R Z6929 u47 47),Z2228,Z2228⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u15 Z615 15),Z4714,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u124 Z1436 124),Z6074,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7142 u31 31) u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3493⟩,⟨⟨(R u86 Z908 86),(R (R Z5373 u42 42) u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1750,Z6382,Z1750,Z1750⟩,⟨(R u117 Z2744 117),Z7405,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4288,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R (R Z5653 u42 42) u103 103) u106 106),Z1135,Z1135⟩,⟨Z2030,Z6781,Z2030,Z2030⟩,⟨(R u121 Z2943 121),Z7706,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4557 u42 42) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z5802,Z1322,Z1322⟩,⟨(R u124 Z2276 124),(R Z6973 u31 31),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3256⟩,⟨⟨(R u78 Z692 78),(R Z5247 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1498,Z6145,Z1498,Z1498⟩,⟨Z2613,Z7197,Z2613,Z2613⟩,Z3570⟩,⟨⟨Z964,Z5402,Z964,Z964⟩,⟨Z1799,Z6466,Z1799,Z1799⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7438,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3828,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,Z5410,Z970,Z970⟩,⟨(R Z1816 u103 103),Z6494,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7447,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4306,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1154 u31 31),(R (R Z5664 u42 42) u106 106),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2038,Z6788,Z2038,Z2038⟩,⟨(R u57 Z2953 57),(R Z7735 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4564 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1330,Z5826,Z1330,Z1330⟩,⟨Z2295,(R Z6989 u47 47),Z2295,Z2295⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5258 u42 42) u103 103) u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1507,Z6170,Z1507,Z1507⟩,⟨Z2645,Z7209,Z2645,Z2645⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z5464 u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1854 68),(R Z6574 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2845 117),Z7474,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4362,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1179,(R (R (R Z5709 u42 42) u103 103) u106 106),Z1179,Z1179⟩,⟨(R Z2079 u103 103),Z6843,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7800 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z543,(R (R Z4587 u42 42) u106 106),Z543,Z543⟩,⟨Z1370,Z5954,Z1370,Z1370⟩,⟨Z2430,(R Z7028 u47 47),Z2430,Z2430⟩,Z3353⟩,⟨⟨(R u32 Z778 32),Z5312,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1601 u96 96),Z6246,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u124 Z2694 124),(R Z7263 u31 31),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4206,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z5508,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z6654,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2901,(R (R Z7602 u31 31) u47 47),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),(R (R Z5755 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u47 47),Z6902,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u68 Z580 68),Z4672,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1395 32),Z6022,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2487,Z7077,Z2487,Z2487⟩,Z3418⟩,⟨⟨(R Z885 u22 22),Z5357,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u65 Z1689 65),(R Z6338 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z7364 u31 31),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4250,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1121 86),(R (R Z5550 u42 42) u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z1971 u110 110),Z6742,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2931 121),(R Z7670 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4516 u42 42) u103 103) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1302,(R (R Z5775 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2237,(R Z6937 u31 31),Z2237,Z2237⟩,Z3211⟩,⟨⟨(R u78 Z635 78),Z5193,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1470 u31 31),Z6094,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2576,Z7176,Z2576,Z2576⟩,Z3501⟩,⟨⟨Z938,(R (R Z5378 u42 42) u106 106),Z938,Z938⟩,⟨(R Z1764 u106 106),(R Z6414 u31 31),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),Z7415,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3832,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5420 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1825 4),Z6509,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2809 53),(R Z7454 u31 31),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4312,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R (R Z5668 u42 42) u106 106),Z1161,Z1161⟩,⟨Z2046,Z6806,Z2046,Z2046⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7751 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4569 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1337,Z5837,Z1337,Z1337⟩,⟨Z2336,(R Z7003 u31 31),Z2336,Z2336⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u15 Z707 15),(R (R Z5270 u42 42) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6186,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2661,(R Z7229 u31 31),Z2661,Z2661⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5468 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1862 68),(R (R Z6590 u31 31) u47 47),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),Z7481,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z290 15),Z4374,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1191 32),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2083,(R Z6854 u31 31),Z2083,Z2083⟩,⟨(R u121 Z3037 121),Z7810,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4613,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1375,Z5970,Z1375,Z1375⟩,⟨(R Z2450 u79 79),Z7042,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3373⟩,⟨⟨Z811,Z5320,Z811,Z811⟩,⟨(R Z1605 u79 79),Z6270,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u124 Z2701 124),(R Z7280 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4213 u42 42) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),Z5528,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u46 Z1935 46),Z6682,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u128 Z2905 128),Z7618,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4474 u42 42) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),(R (R Z5760 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,(R Z6908 u31 31),Z2219,Z2219⟩,(R u124 Z3102 124)⟩,⟨⟨(R u68 Z587 68),Z4690,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u60 60),Z6042,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u128 Z2497 128),Z7089,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3428⟩,⟨⟨(R u86 Z891 86),Z5362,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),(R Z7385 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4268,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1125 86),Z5560,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z1975 u110 110),Z6753,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2935 121),(R Z7688 u31 31),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4538 u103 103),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1313,(R (R Z5782 u42 42) u106 106),Z1313,Z1313⟩,⟨Z2241,(R Z6943 u47 47),Z2241,Z2241⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u78 Z680 78),Z5207,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1475,Z6118,Z1475,Z1475⟩,⟨Z2585,Z7189,Z2585,Z2585⟩,Z3538⟩,⟨⟨Z943,Z5390,Z943,Z943⟩,⟨Z1776,Z6426,Z1776,Z1776⟩,⟨(R u53 Z2755 53),(R Z7425 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),(R (R Z5444 u42 42) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),Z6526,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),(R Z7459 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4329 u42 42) u106 106),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨Z1165,Z5686,Z1165,Z1165⟩,⟨Z2056,(R Z6820 u31 31),Z2056,Z2056⟩,⟨Z2999,(R (R Z7773 u31 31) u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4573 u42 42) u106 106),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1341,Z5848,Z1341,Z1341⟩,⟨(R Z2345 u110 110),Z7010,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3325⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z5283,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u86 Z1544 86),Z6202,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2666,(R Z7245 u47 47),Z2666,Z2666⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3885,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),Z5476,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z6606,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2885 u64 64),(R Z7522 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z328 u79 79),Z4393,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u86 Z1209 86),(R Z5730 u103 103),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R u121 Z2125 121),(R Z6866 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3041 121),Z7825,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4636,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1384,Z5986,Z1384,Z1384⟩,⟨Z2454,(R Z7050 u47 47),Z2454,Z2454⟩,Z3380⟩,⟨⟨(R u65 Z843 65),(R (R Z5330 u42 42) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1623 32),Z6306,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2709 124),Z7295,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4228,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1113 86),(R Z5540 u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u46 Z1942 46),Z6720,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2918 57),Z7637,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4488,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1276 121),(R (R Z5764 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6920,Z2224,Z2224⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z595,Z4704,Z595,Z595⟩,⟨(R u124 Z1429 124),Z6062,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2502 u110 110),(R Z7119 u31 31),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3467⟩,⟨⟨Z899,(R Z5368 u103 103),Z899,Z899⟩,⟨(R Z1734 u42 42),Z6374,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2741 117),Z7400,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4274 u42 42) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1129,Z5571,Z1129,Z1129⟩,⟨Z2000,Z6767,Z2000,Z2000⟩,⟨(R u121 Z2939 121),(R Z7700 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4553 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1317,Z5789,Z1317,Z1317⟩,⟨(R Z2267 u60 60),(R Z6962 u31 31),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u128 Z3245 128)⟩,⟨⟨(R u78 Z686 78),(R Z5224 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1495,(R Z6134 u31 31),Z1495,Z1495⟩,⟨Z2609,Z7194,Z2609,Z2609⟩,Z3547⟩,⟨⟨Z956,Z5396,Z956,Z956⟩,⟨Z1789,Z6454,Z1789,Z1789⟩,⟨(R u53 Z2761 53),Z7434,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R (R (R Z5454 u42 42) u103 103) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),Z6546,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2833 117),Z7466,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4344,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1175,Z5694,Z1175,Z1175⟩,⟨Z2071,(R Z6830 u31 31),Z2071,Z2071⟩,⟨(R u57 Z3013 57),(R Z7785 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z529,(R (R Z4582 u42 42) u106 106),Z529,Z529⟩,⟨(R Z1364 u31 31),Z5862,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u46 Z2351 46),(R Z7019 u47 47),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3339⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5296,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1592,(R Z6222 u47 47),Z1592,Z1592⟩,⟨(R Z2690 u60 60),(R Z7257 u31 31),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3616⟩⟩,⟨⟨⟨Z88,Z4192,Z88,Z88⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5492,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1903 117),Z6630,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2895,Z7555,Z2895,Z2895⟩⟩,⟨⟨Z334,Z4408,Z334,Z334⟩,⟨(R u86 Z1224 86),(R Z5745 u103 103),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,(R Z6875 u47 47),Z2189,Z2189⟩,(R u124 Z3088 124)⟩,⟨⟨(R u4 Z564 4),Z4652,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1391,Z6002,Z1391,Z1391⟩,⟨Z2472,Z7071,Z2472,Z2472⟩,Z3412⟩,⟨⟨(R u65 Z854 65),(R Z5352 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6318,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u53 Z2724 53),Z7305,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4236,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1117 86),(R (R Z5545 u42 42) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1957,(R Z6728 u47 47),Z1957,Z1957⟩,⟨(R u57 Z2927 57),(R Z7649 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4506,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1282,(R (R Z5769 u42 42) u106 106),Z1282,Z1282⟩,⟨Z2232,Z6930,Z2232,Z2232⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z631 78),Z4716,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1441 u96 96),Z6077,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨Z914,(R (R Z5374 u42 42) u106 106),Z914,Z914⟩,⟨(R Z1760 u106 106),Z6394,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),Z7409,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4292,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1136,(R Z5656 u103 103),Z1136,Z1136⟩,⟨Z2032,Z6782,Z2032,Z2032⟩,⟨(R u121 Z2944 121),(R Z7720 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4558 u42 42) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,Z5805,Z1325,Z1325⟩,⟨(R u124 Z2278 124),Z6976,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3257⟩,⟨⟨(R u78 Z695 78),(R (R Z5248 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1499,Z6146,Z1499,Z1499⟩,⟨Z2623,(R Z7199 u47 47),Z2623,Z2623⟩,Z3572⟩,⟨⟨Z966,Z5403,Z966,Z966⟩,⟨Z1805,Z6470,Z1805,Z1805⟩,⟨(R u117 Z2784 117),Z7439,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29515 ok29515)
