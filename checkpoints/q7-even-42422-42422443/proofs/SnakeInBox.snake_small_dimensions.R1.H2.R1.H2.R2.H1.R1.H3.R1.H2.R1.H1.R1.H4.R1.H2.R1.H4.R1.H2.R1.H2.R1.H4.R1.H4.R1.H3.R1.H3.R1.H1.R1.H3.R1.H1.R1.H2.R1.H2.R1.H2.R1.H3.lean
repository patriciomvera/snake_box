import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s33588 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375405) (lf 155653) (lf 155653)) (node (lf 10773132748219717271556) (lf 1117010364392734806) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 140200551866527) (lf 8043708259921224646714) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906414757) (lf 7674728318260832927758) (lf 15906414757) (lf 15906414757))) (node (node (lf 1646745) (lf 3391835) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1135020364117164060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302214723) (lf 1080977167783460942) (lf 5302214723) (lf 5302214723)) (node (lf 7584211047) (lf 990879889018322966) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 117653515763719) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914660876304) (lf 963857188521689118) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434573) (lf 1130522264732368932) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566549) (lf 990895283120865316) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550660243) (lf 13690830853) (lf 12550660243) (lf 12550660243)) (node (lf 855785096216887446) (lf 9298086850338686091310) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106603545) (lf 7674692288364302270476) (lf 48934106603545) (lf 48934106603545)) (node (lf 14093884496544365527102) (lf 990906280384790596) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597575) (lf 3326265) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 1144050653720461432) (lf 11745419427) (lf 11745419427)) (node (lf 46734412161093) (lf 117661435084876) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 990874391325884436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3359083) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 1144034160575987740) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 1080981565829988436) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788145326) (lf 990896381692985366) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1466515) (lf 963857190602063902) (lf 1466515) (lf 1466515)) (node (lf 3557187619) (lf 7896017206044386557996) (lf 3557187619) (lf 3557187619)) (node (lf 14027432081) (lf 1044938474623098940) (lf 14027432081) (lf 14027432081)) (node (lf 16712130775) (lf 990895283926171696) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279055281669775380) (lf 14630838362) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 12765696389844703002698) (lf 5534689832924518449166) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227907) (lf 8560262142076933308496) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 1116988373152940060) (lf 15637749927) (lf 15637749927)) (node (lf 113812943986883) (lf 14630469716) (lf 113812943986883) (lf 113812943986883)) (node (lf 811083) (lf 792714904586289172) (lf 811083) (lf 811083))) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637770743823) (lf 98966650126366) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793800333) (lf 1135024762163871830) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177937) (lf 6936768493214165762080) (lf 16175177937) (lf 16175177937))) (node (node (lf 10256777027746147745798) (lf 11543085061) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 8043744281021662281772) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569875) (lf 6493920523659648335884) (lf 14698569875) (lf 14698569875)) (node (lf 16712114361) (lf 990906279579484216) (lf 16712114361) (lf 16712114361))) (node (node (lf 10551960982613777367054) (lf 17046683655) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064504365) (lf 7896134304032744914996) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 6125039686479826386958) (lf 52232909938719) (lf 52232909938719)) (lf 3211535))) (node (node (node (lf 335897) (lf 3293521) (lf 335897) (lf 335897)) (node (lf 11611234467) (lf 16643981340) (lf 11611234467) (lf 11611234467)) (node (lf 5973352521) (lf 139652607492186) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 7674737328758622568468) (lf 8389533805) (lf 8389533805))) (node (node (lf 7600842271574514024582) (lf 3359103) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 918821191039942686) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 846754801915494414) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 990896382364074016) (lf 679987) (lf 679987))) (node (node (lf 3825410069) (lf 837768495663366196) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 113261375242286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 7010483400919983849484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 936852082894962748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1297054836638023696) (lf 1135020364721520718) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1135011022429913260) (lf 113262180548666) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810593) (lf 990883187016384526) (lf 1810593) (lf 1810593)) (lf 3522845)))) (node (node (node (node (lf 286727) (lf 3408175) (lf 286727) (lf 286727)) (node (lf 12148056227) (lf 1144031962157006934) (lf 12148056227) (lf 12148056227)) (node (lf 140200551768223) (lf 963872580610719802) (lf 140200551768223) (lf 140200551768223)) (node (lf 129757942939812) (lf 891790797853736974) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 131948912214044) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107521035) (lf 963883576800755790) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 738672808569372694) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 810734803271188510) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849705) (lf 9371909846634584522782) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396576851988690042896) (lf 846773493613166640) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040053) (lf 8560081975002093977638) (lf 2040053) (lf 2040053))) (node (node (lf 14698373279) (lf 13825515598) (lf 14698373279) (lf 14698373279)) (node (lf 1107989974287171734) (lf 95664357408814) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426865689) (lf 8560136003903971360780) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114718399) (lf 120959433162820) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1335443) (lf 3473723) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 10603446300) (lf 3288670247) (lf 3288670247)) (node (lf 13490495683) (lf 136353133035596) (lf 13490495683) (lf 13490495683)) (node (lf 13282196226605859799080) (lf 6789122476433113088020) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 1135043453861691420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12248998395249496195084) (lf 1117012562409111636) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129722499121) (lf 7674737329858134196246) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46732801187861) (lf 86870344908830) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482931) (lf 112161729380396) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 1130522267685158992) (lf 1728595) (lf 1728595)) (node (lf 2023639) (lf 990899681972748336) (lf 2023639) (lf 2023639))) (node (node (lf 18144022421519) (lf 16107217008) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665770) (lf 112162266251316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 990873291411587086) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3383707) (lf 1044956074325377112) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 12482723868) (lf 12416589993) (lf 12416589993)) (node (lf 927851487757353094) (lf 16912449620) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958125) (lf 7010609506107596963860) (lf 1958125) (lf 1958125))) (node (node (lf 81605370651179753903570950) (lf 3449251) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 102265185058846) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 9372081014206750490710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 792721501656055840) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429659287) (lf 918828887084204039) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 1116987273641771052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 7231790286609372577804) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136904835801273) (lf 7231979464182001549372) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521357582479) (lf 1080976068271767559) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 1080962874132299828) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 7010483402019495477262) (lf 69825364418639) (lf 69825364418639)) (lf 3326223))) (node (node (node (lf 1187975) (lf 3424597) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 112155823800348) (lf 12550791339) (lf 12550791339)) (node (lf 14027399367) (lf 17046683750) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 936830092662407188) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473615) (lf 3473791) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 8043708244528061857822) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 120956211978260) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007251) (lf 8560172043696106668064) (lf 2007251) (lf 2007251))) (node (node (lf 5973155865) (lf 918833288956182580) (lf 5973155865) (lf 5973155865)) (node (lf 12819308711) (lf 11677777966) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748119) (lf 8560009903114404757516) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585663037500) (lf 1044956072446328892) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88521290481808) (lf 117656670355540) (lf 88521290481808) (lf 88521290481808)) (node (lf 138551150149804) (lf 12483084346) (lf 138551150149804) (lf 138551150149804)) (node (lf 1712289) (lf 990888684574605326) (lf 1712289) (lf 1712289)) (lf 3244321)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 12148121765) (lf 1144034161046044762) (lf 12148121765) (lf 12148121765)) (node (lf 13356277955) (lf 9150548933142830039098) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 120955809284110) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 3342687) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 981902372551442460) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980235) (lf 9371909873022863589454) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 990888685111476246) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675923) (lf 10604306462) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 1080950779504541726) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448525) (lf 855787289937690684) (lf 14027448525) (lf 14027448525)) (node (lf 2007221) (lf 990895283255083046) (lf 2007221) (lf 2007221))) (node (node (lf 119857371824266) (lf 1106004) (lf 119857371824266) (lf 119857371824266)) (node (lf 66524279119897) (lf 9371909855430677545006) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900403601361141784) (lf 855760901323079692) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2089201) (lf 936857580453101638) (lf 2089201) (lf 2089201)))) (node (node (node (lf 106501) (lf 3309885) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 981871586225405980) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 117661569302606) (lf 1630279) (lf 1630279)) (node (lf 1117024664621220008) (lf 990879888884105236) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7600833264370896437278) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1117024657037197396) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510795824) (lf 936831192174034966) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 810731505810817156) (lf 1116979577932939294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1532083) (lf 119858310889516) (lf 1532083) (lf 1532083)) (node (lf 5704933395) (lf 14764761182) (lf 5704933395) (lf 5704933395)) (node (lf 13872496543863466164312) (lf 990910677089189936) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 52229017165839) (lf 16644087928) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751532957909034) (lf 119858847760436) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1126020867820241098) (lf 6789077437138304417806) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260681))) (node (node (node (lf 1630343) (lf 3375437) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 1116994970222805020) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 131955757547606) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 990895282047123476) (lf 2056431) (lf 2056431))) (node (node (lf 113811198713999) (lf 3219847) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 117658348077086) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 9372063002007264231514) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 7010609512704666730528) (lf 958547) (lf 958547))) (node (node (lf 14429708439) (lf 1144008872278605868) (lf 14429708439) (lf 14429708439)) (node (lf 103916265447589) (lf 7600869301964008489006) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486509076) (lf 6936651388628737638412) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007707) (lf 7674728343549600366652) (lf 1007707) (lf 1007707))) (node (node (lf 12819095703) (lf 963883575726948357) (lf 12819095703) (lf 12819095703)) (node (lf 68723570810909) (lf 8855401024664405458996) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913148743045081579550) (lf 990879888481452046) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326229))) (node (node (node (lf 1187973) (lf 3408215) (lf 1187973) (lf 1187973)) (node (lf 6862972516324592599178) (lf 1117004865827602460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 138555109113976) (lf 14564270277) (lf 14564270277)) (node (lf 16175177901) (lf 1044956069761974292) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 86870344319004) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 9298086841542593069086) (lf 26941189365801) (lf 26941189365801)) (node (lf 131405532684431) (lf 1130517865746268182) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023603) (lf 990906277968871456) (lf 2023603) (lf 2023603))) (node (node (lf 14563877015) (lf 963869285229969460) (lf 14563877015) (lf 14563877015)) (node (lf 16577405095) (lf 139649654702126) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 7969786150348663422988) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980484285) (lf 990906279982137406) (lf 16980484285) (lf 16980484285))) (node (node (lf 11476967587) (lf 139646903238740) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705567) (lf 139650460008506) (lf 69823216705567) (lf 69823216705567)) (node (lf 811043) (lf 828740403070435342) (lf 811043) (lf 811043)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 139646903238758) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161600707) (lf 9298239979323086733370) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 6789077440436839301140) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476787339) (lf 3424615) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 1135024762163740700) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504387) (lf 9371927887421373104206) (lf 14698504387) (lf 14698504387)) (node (lf 16175194287) (lf 7305757412386998288406) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 927828393583034398) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026295952) (lf 9372080983420424912926) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14027448465) (lf 972880880249536572) (lf 14027448465) (lf 14027448465)) (node (lf 8121147479) (lf 8560118009296671146032) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 14362402902) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416622761) (lf 9371927869829187059758) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 990910674673270796) (lf 16711885001) (lf 16711885001)) (node (lf 2040049) (lf 8560262136579375169606) (lf 2040049) (lf 2040049)))) (node (node (node (lf 1155205) (lf 3178821) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 1144001175226662940) (lf 7046897705) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 136353267253326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892971) (lf 7010510426915794632724) (lf 892971) (lf 892971))) (node (node (lf 774698310208405636) (lf 3424627) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 95668115193886) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 8855419057754612645974) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194289) (lf 1044956069896192022) (lf 16175194289) (lf 16175194289))) (node (node (lf 98966248267908) (lf 1134993975837704199) (lf 98966248267908) (lf 98966248267908)) (node (lf 12550824083) (lf 138550008840236) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 6936615359831718608908) (lf 14698602707) (lf 14698602707)) (node (lf 16712130777) (lf 990895284463042616) (lf 16712130777) (lf 16712130777))) (node (node (lf 52231030431767) (lf 16912523388) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325107) (lf 138550545711156) (lf 12819325107) (lf 12819325107)) (node (lf 16980353229) (lf 7969669057857863204878) (lf 16980353229) (lf 16980353229)) (lf 3244301))) (node (node (node (lf 598023) (lf 3178833) (lf 598023) (lf 598023)) (node (lf 3154468875) (lf 14362001436) (lf 3154468875) (lf 3154468875)) (node (lf 7047028807) (lf 14630568026) (lf 7047028807) (lf 7047028807)) (node (lf 2056363) (lf 7674701299961603538964) (lf 2056363) (lf 2056363))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 96218744414351) (lf 136350046027806) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 138001326563388) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 990895282852429856) (lf 974899) (lf 974899))) (node (node (lf 2214797335) (lf 11678031918) (lf 2214797335) (lf 2214797335)) (node (lf 134702591025301) (lf 9371756733043346669614) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 8559964867118130970636) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056411) (lf 990900782289698876) (lf 2056411) (lf 2056411))) (node (node (lf 18144022470681) (lf 981897977390645326) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021045) (lf 1116991671688282164) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810649) (lf 6494001589552452780046) (lf 1810649) (lf 1810649)) (lf 3293463))) (node (node (node (lf 1253521) (lf 3211609) (lf 1253521) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 963883575726948380) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143177) (lf 8855401037858544992332) (lf 15638143177) (lf 15638143177)) (node (lf 16980484301) (lf 6936696430122569564182) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 1105948) (lf 9731956877) (lf 9731956877)) (node (lf 62125695688721) (lf 1080950779504394270) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071971074416656526) (lf 138003474546720) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007157) (lf 1044956070567280672) (lf 2007157) (lf 2007157))) (node (node (lf 12416458905) (lf 12482723847) (lf 12416458905) (lf 12416458905)) (node (lf 12819161239) (lf 927837186387722286) (lf 12819161239) (lf 12819161239)) (node (lf 1108004270018969750) (lf 990893082486964236) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 69826975096895) (lf 1044956072580546622) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1351717) (lf 117656804704342) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 8043699252721969889338) (lf 12819325087) (lf 12819325087)) (node (lf 16443580613) (lf 7674701296663068655630) (lf 16443580613) (lf 16443580613)) (lf 3162407))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 548869) (lf 548869)) (node (lf 11342749859) (lf 1135024762768031830) (lf 11342749859) (lf 11342749859)) (node (lf 12819226783) (lf 8855364999165921312826) (lf 12819226783) (lf 12819226783)) (node (lf 16443285669) (lf 882783598598979598) (lf 16443285669) (lf 16443285669))) (node (node (lf 1646761) (lf 3440987) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 1144027563506122780) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107553867) (lf 1117005965339295822) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 720658410059857942) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456909) (lf 131948911755271) (lf 11879456909) (lf 11879456909)) (node (lf 97318524526761) (lf 8855401012569777553438) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434569) (lf 846767996055027750) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389566517) (lf 855774095462613028) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698143891) (lf 13691297868) (lf 14698143891) (lf 14698143891)) (node (lf 1107989974287270054) (lf 9371873826633658515502) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882121) (lf 7969840193544191967244) (lf 66526426882121) (lf 66526426882121)) (node (lf 115457101795695841518534718) (lf 936856480941473860) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 783718705347707014) (lf 1144052852743716988) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 97926090784102505085681668) (lf 119860458373196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642281) (lf 675621314274443284) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559947) (lf 3391851) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304812884109) (lf 136347495743516) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921869) (lf 1117010363385823316) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974385) (lf 855766398881218582) (lf 1974385) (lf 1974385))) (node (node (lf 1728659) (lf 963857187447488519) (lf 1728659) (lf 1728659)) (node (lf 3557187603) (lf 8855247897879028072492) (lf 3557187603) (lf 3557187603)) (node (lf 16174948553) (lf 936853182742134846) (lf 16174948553) (lf 16174948553)) (node (lf 2040055) (lf 846773493277622320) (lf 2040055) (lf 2040055))) (node (node (lf 1279055281669775372) (lf 835589) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1116994424494424216) (lf 102266661453876) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1558312547588464722) (lf 5903624714399380570126) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3293443) (lf 120960238469200) (lf 3293443) (lf 3293443)))) (node (node (node (lf 122887) (lf 3342661) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 12080021532) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 835668) (lf 118211393167559) (lf 118211393167559)) (node (lf 811051) (lf 6936804515414115024916) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 7896017198347805163550) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 9298239994716249522262) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177905) (lf 7010555469509138186272) (lf 16175177905) (lf 16175177905))) (node (node (lf 118207768879251) (lf 11543814188) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286613) (lf 9371909854331165917228) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 6789068428839538032652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712016089) (lf 990910677626060856) (lf 16712016089) (lf 16712016089))) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504349) (lf 8043708256622689763380) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451407) (lf 6493974567954688507918) (lf 69825364451407) (lf 69825364451407)) (lf 3244303))) (node (node (node (lf 598041) (lf 3342673) (lf 598041) (lf 598041)) (node (lf 12550774955) (lf 16912449564) (lf 12550774955) (lf 12550774955)) (node (lf 7047094345) (lf 16107044966) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 990900779605344276) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 7896125284738862252062) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465358) (lf 936826794463068174) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111830139851395718072385586) (lf 855771896439357472) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 12080021509) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 11677630510) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 7674566187574735667212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1711436586065756220) (lf 990910677894496316) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1297054836503805968) (lf 1135020364855738446) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 138551150198964) (lf 12482936890) (lf 138551150198964) (lf 138551150198964)) (node (lf 1777873) (lf 6936768483318561112078) (lf 1777873) (lf 1777873)) (lf 3490079)))) (node (node (node (node (lf 548871) (lf 3457327) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 119855693742170) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196232862) (lf 1116994970223018042) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 134155989450916) (lf 990906276760911886) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 2885787659) (lf 3162463) (lf 2885787659) (lf 2885787659)) (node (lf 103915460059301) (lf 136347495596060) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 8855401038958056620110) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 990883187553255446) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 10603446277) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849681) (lf 8855419026968287068190) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901283135817486237712) (lf 1130522265537675312) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712114357) (lf 990893084231794726) (lf 16712114357) (lf 16712114357))) (node (node (lf 14698373267) (lf 13825531982) (lf 14698373267) (lf 14698373267)) (node (lf 1107989973884518550) (lf 1080959575597416494) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12691760790363645214744) (lf 7231979437793722482700) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1148555360443678910) (lf 1044956072983199812) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 927828389891653660) (lf 3825541159) (lf 3825541159)) (node (lf 13758931139) (lf 138552156323916) (lf 13758931139) (lf 13758931139)) (node (lf 16712081641) (lf 6936696429023057936404) (lf 16712081641) (lf 16712081641))) (node (node (lf 42334217805837) (lf 3375473) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1144050653250650140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1144034160575987796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454063665) (lf 990900779739562006) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 86870479126558) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550840499) (lf 113261241024556) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 138002668699728) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 8560181059691454447664) (lf 2039929) (lf 2039929))) (node (node (lf 34636831121431) (lf 16107044871) (lf 34636831121431) (lf 34636831121431)) (node (lf 11585104751533025091634) (lf 113261777895476) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853203) (lf 666610816484802574) (lf 14832853203) (lf 14832853203)) (node (lf 3178761) (lf 127558113624158) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3260743) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 927843783054671900) (lf 15637815465) (lf 15637815465)) (node (lf 963880284776317062) (lf 17046683732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056429) (lf 7231970434992514236436) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723237347941498886) (lf 3473785) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 112160789856286) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 1080983764853375066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 6936804522011184791584) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546515) (lf 963864887183458348) (lf 10671546515) (lf 10671546515)) (node (lf 93091568025196665124454420) (lf 1135001672419688492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 990873291277369356) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9187586568371679461560) (lf 7674701321951836094524) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 105014166282391) (lf 1144026464464650316) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860061) (lf 1116991671688134708) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232641437727) (lf 7231844330904412749838) (lf 52232641437727) (lf 52232641437727)) (lf 3195157))) (node (node (node (lf 1253511) (lf 3490133) (lf 1253511) (lf 1253511)) (node (lf 11745452171) (lf 963882476215304220) (lf 11745452171) (lf 11745452171)) (node (lf 14564270279) (lf 136355548954736) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 990910675210141716) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957263) (lf 3506559) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 927828391502659614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 138003474448404) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007219) (lf 990900780410650656) (lf 2007219) (lf 2007219))) (node (node (lf 10268893333) (lf 927840488210939956) (lf 10268893333) (lf 10268893333)) (node (lf 12819308695) (lf 131953073193006) (lf 12819308695) (lf 12819308695)) (node (lf 135804250415303) (lf 6936723446222775697420) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549853) (lf 1044938474623057980) (lf 16980549853) (lf 16980549853))) (node (node (lf 2617548835) (lf 117656804573268) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (node (lf 120960776274080) (lf 792711606051405838) (lf 120960776274080) (lf 120960776274080)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260721) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 131948912361479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624713411) (lf 9371909862027747311674) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1044956069359321102) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 117654589980700) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 981897975310270542) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 792716004097916950) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 918821194328277022) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 9298239963929923944478) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132505178595533) (lf 882808887701962812) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023543) (lf 846767995719483430) (lf 2023543) (lf 2023543))) (node (node (lf 119859250970770) (lf 14362001413) (lf 119859250970770) (lf 119859250970770)) (node (lf 1405154423310975000) (lf 981880383124226094) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14564384969) (lf 990900779068473356) (lf 14564384969) (lf 14564384969)) (node (lf 16980582641) (lf 8560226107782356140102) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 172037) (lf 3309887) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 1080950779503951900) (lf 7046766629) (lf 7046766629)) (node (lf 47834058006599) (lf 119860592590926) (lf 47834058006599) (lf 47834058006599)) (node (lf 909421) (lf 720657310548230164) (lf 909421) (lf 909421))) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941189349415) (lf 7895981169550786134046) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082829) (lf 1135039055815114836) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194345) (lf 990910675344359446) (lf 16175194345) (lf 16175194345))) (node (node (lf 83572884127876) (lf 1116979578067157022) (lf 83572884127876) (lf 83572884127876)) (node (lf 1466531) (lf 11543560236) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 127558113624163) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164280) (lf 120958090985520) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 52231030448159) (lf 16643981319) (lf 52231030448159) (lf 52231030448159)) (node (lf 12819341499) (lf 12080431156) (lf 12819341499) (lf 12819341499)) (node (lf 14832853197) (lf 6936651389728249266190) (lf 14832853197) (lf 14832853197)) (lf 3293449))) (node (node (node (lf 139271) (lf 3457357) (lf 139271) (lf 139271)) (node (lf 3959791659) (lf 13690830876) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 136353804124246) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 846758100114833428) (lf 1958091) (lf 1958091))) (node (node (lf 113810124955787) (lf 3375485) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155279) (lf 119857371365406) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 9372081016405773746266) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 7231970441589584003104) (lf 958515) (lf 958515))) (node (node (lf 7895918115861830975622) (lf 1144008871808172039) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 7896017207143898185774) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7010438364923710062604) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 990899682778054716) (lf 1007675) (lf 1007675))) (node (node (lf 12819095695) (lf 963883578881130574) (lf 12819095695) (lf 12819095695)) (node (lf 68723570745373) (lf 8855419039062914973748) (lf 68723570745373) (lf 68723570745373)) (node (lf 12913288357382577569822) (lf 720654012013346830) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162391))) (node (node (node (lf 1253509) (lf 3424599) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 1135019264605519900) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 139654620758136) (lf 15638012101) (lf 15638012101)) (node (lf 2072813) (lf 1044916484390502420) (lf 2072813) (lf 2072813))) (node (node (lf 3288604689) (lf 229381) (lf 3288604689) (lf 3288604689)) (node (lf 26941189365777) (lf 9371873817837565493278) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071971074416656582) (lf 138003474464790) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056403) (lf 936836689732173856) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 1144013270325116980) (lf 10805780629) (lf 10805780629)) (node (lf 16577405079) (lf 7896125293534955274286) (lf 16577405079) (lf 16577405079)) (node (lf 1108004270019068102) (lf 990888684440387596) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980353213) (lf 936853182406590526) (lf 16980353213) (lf 16980353213))) (node (node (lf 12013838499) (lf 981902375437156438) (lf 12013838499) (lf 12013838499)) (node (lf 69823216607263) (lf 7600977394952135344186) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443613417) (lf 990895281644470286) (lf 16443613417) (lf 16443613417)) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3227961) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1144046255673950320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 9372062984415078187066) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 6936651393026784149524) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624270987) (lf 3457383) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 1144031961552699420) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504331) (lf 1144027563506319438) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 7969840199041750106134) (lf 17114718415) (lf 17114718415))) (node (node (lf 1237139) (lf 927828393717252126) (lf 1237139) (lf 1237139)) (node (lf 1080961228892078224) (lf 95669054717996) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 120958896332860) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800679) (lf 7305757426680649449520) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477269) (lf 14630469637) (lf 33537319477269) (lf 33537319477269)) (node (lf 12416622745) (lf 1080959575597563950) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 972854491634925580) (lf 16711884953) (lf 16711884953)) (node (lf 139654890193136) (lf 120959567380550) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 11543085084) (lf 11342766245) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 138552290541646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 990883187419037716) (lf 909411) (lf 909411))) (node (node (lf 918813498284261508) (lf 3473779) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 783713203426541598) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 9150566962934502342742) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507191877809) (lf 1044917583902130198) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1237015) (lf 1134993976576671774) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 139649520484396) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 7674485122781442850828) (lf 14430134467) (lf 14430134467)) (node (lf 16712130745) (lf 990896383974686776) (lf 16712130745) (lf 16712130745))) (node (node (lf 52231030431759) (lf 16912539772) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325099) (lf 139650057355316) (lf 12819325099) (lf 12819325099)) (node (lf 138553297944780) (lf 990874390923231246) (lf 138553297944780) (lf 138553297944780)) (lf 3293453))) (node (node (node (lf 204817) (lf 3211601) (lf 204817) (lf 204817)) (node (lf 3959775267) (lf 14630469660) (lf 3959775267) (lf 3959775267)) (node (lf 5436416069) (lf 131956025983066) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 990896381558767636) (lf 1663147) (lf 1663147))) (node (node (lf 7600770206283894702214) (lf 3473789) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105904783) (lf 138549069316126) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232238784527) (lf 792710506875322380) (lf 52232238784527) (lf 52232238784527)) (node (lf 1007667) (lf 846764697184600096) (lf 1007667) (lf 1007667))) (node (node (lf 3825410071) (lf 11678048302) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 102266258800686) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641470535) (lf 6493974566855176880140) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056379) (lf 891816086621175868) (lf 2056379) (lf 2056379))) (node (node (lf 18144022470673) (lf 981897977524863054) (lf 18144022470673) (lf 18144022470673)) (node (lf 139100906021037) (lf 9298239976024551850036) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832836769) (lf 6936723447322287325198) (lf 14832836769) (lf 14832836769)) (lf 3326231))) (node (node (node (lf 1384593) (lf 3227993) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 981897974504865820) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 9150548943038434689100) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7231844335302459260950) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715087) (lf 113258623778844) (lf 10805715087) (lf 10805715087)) (node (lf 62125695672337) (lf 1116979577060229150) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071971074416623758) (lf 137999447474208) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389599349) (lf 1044923081460269088) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563942553) (lf 918836587491065914) (lf 14563942553) (lf 14563942553)) (node (lf 16577454247) (lf 7896134300734210031662) (lf 16577454247) (lf 16577454247)) (node (lf 1108003719927611542) (lf 7010609501709550452748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529118) (lf 7674737355146901635140) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29140078370853) (lf 1080981567239487574) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 9150503897146556252218) (lf 17114325179) (lf 17114325179)) (node (lf 16443580581) (lf 990896381156114446) (lf 16443580581) (lf 16443580581)) (lf 3211559))))) (node (node (node (node (node (lf 90119) (lf 3440941) (lf 90119) (lf 90119)) (node (lf 99517413499043) (lf 1135024762902249558) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325167) (lf 9150512904345811009594) (lf 17114325167) (lf 17114325167)) (node (lf 134156258181316) (lf 7969885230639977381902) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 7379454317793767374980) (lf 3473755) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 117653516222492) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214667) (lf 1135020364117213262) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 8560009908611962896406) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940557) (lf 139646903238684) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526737) (lf 9150548917749667250206) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843434513) (lf 936839988602601510) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852433461) (lf 6789194543922755797030) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550660235) (lf 13691314252) (lf 12550660235) (lf 12550660235)) (node (lf 1107989974287270038) (lf 963865983540953134) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882073) (lf 990895281510252556) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783983) (lf 8560226106682844512324) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 783713199668314140) (lf 1384489) (lf 1384489)) (node (lf 11953832472922519257092) (lf 13691043916) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282160193960348811304) (lf 8559964871516177481748) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 42333143932939) (lf 3457387) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936768500368374268044) (lf 138546787434524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1144031961552699476) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 990899680227917846) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 963857190736281630) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 102266124582956) (lf 3959840803) (lf 3959840803)) (node (lf 16174948497) (lf 1130522266879852612) (lf 16174948497) (lf 16174948497)) (node (lf 17114783959) (lf 990896383437815856) (lf 17114783959) (lf 17114783959))) (node (node (lf 1279055281468375052) (lf 1089638) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1531963) (lf 7600896326860307644468) (lf 1531963) (lf 1531963)) (node (lf 1558312547588464714) (lf 6124985643284297842702) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3416479) (lf 1044956073788506192) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3162439) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 98961684070428) (lf 12416524453) (lf 12416524453)) (node (lf 118211393151171) (lf 16107044948) (lf 118211393151171) (lf 118211393151171)) (node (lf 614443) (lf 7969822183543728963604) (lf 614443) (lf 614443))) (node (node (lf 43433863667727) (lf 3408249) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957880799342247591950) (lf 8855247890182446678046) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 9372026971011221946454) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145169) (lf 7674638256163890004000) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671562903) (lf 11543830572) (lf 10671562903) (lf 10671562903)) (node (lf 31339638464533) (lf 8855419034664868462636) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 6936642381429482881036) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712016057) (lf 120958627856440) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805829775) (lf 927853682350473292) (lf 10805829775) (lf 10805829775)) (node (lf 68723570860085) (lf 8855364995867386429492) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 6789122473134578204686) (lf 52232909873183) (lf 52232909873183)) (lf 3260687))) (node (node (node (lf 598057) (lf 3375445) (lf 598057) (lf 598057)) (node (lf 11611234443) (lf 17046683676) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 16643981414) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 891794096388620308) (lf 7584194605) (lf 7584194605))) (node (node (lf 1140973581) (lf 3408255) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 9298077834343338311710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 846758100450377748) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023669) (lf 7305793446681575456800) (lf 2023669) (lf 2023669))) (node (node (lf 3825475609) (lf 12080685108) (lf 3825475609) (lf 3825475609)) (node (lf 12819308723) (lf 117659421818926) (lf 12819308723) (lf 12819308723)) (node (lf 103367511432038389123694614) (lf 990879888347234316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711436586065690684) (lf 972880879913992252) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805829785) (lf 1144027563976278094) (lf 10805829785) (lf 10805829785)) (node (lf 138551150198956) (lf 117660227125306) (lf 138551150198956) (lf 138551150198956)) (node (lf 14564335777) (lf 7010555459613533536270) (lf 14564335777) (lf 14564335777)) (lf 3178785)))) (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 11611218085) (lf 1117012563281772634) (lf 11611218085) (lf 11611218085)) (node (lf 1597507) (lf 8043744288718243676218) (lf 1597507) (lf 1597507)) (node (lf 134156257886372) (lf 990910674807488526) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 5033271307) (lf 3277151) (lf 5033271307) (lf 5033271307)) (node (lf 95119232770189) (lf 138546787287068) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 9150548944137946316878) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 747680007824130070) (lf 7449927727) (lf 7449927727))) (node (node (lf 7674638256168252850316) (lf 10604290078) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030833321) (lf 9298140884738121613342) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226540220432) (lf 846777891659677752) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2072821) (lf 8560118003799113007142) (lf 2072821) (lf 2072821))) (node (node (lf 14698373259) (lf 688133) (lf 14698373259) (lf 14698373259)) (node (lf 1515577) (lf 1144009971320127534) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 7969849200743446724620) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2089213) (lf 7969930297422576746566) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 86867055984668) (lf 7046766631) (lf 7046766631)) (node (lf 13758963909) (lf 139651667968076) (lf 13758963909) (lf 13758963909)) (node (lf 16175145161) (lf 7010483405318030360596) (lf 16175145161) (lf 16175145161))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1144052852273938460) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 136347495743572) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992464) (lf 891795195900248086) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980732527781374738436) (lf 1080950780913909790) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148170915) (lf 11543412780) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 120960775381080) (lf 6107603027) (lf 6107603027)) (node (lf 66528440164409) (lf 7969930285327948841008) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 52229017165847) (lf 16107233392) (lf 52229017165847) (lf 52229017165847)) (node (lf 11585104751533025091626) (lf 12080283700) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832853195) (lf 6124994650483552600078) (lf 14832853195) (lf 14832853195)) (lf 3211529))) (node (node (node (lf 1237127) (lf 3293511) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 963872580610506780) (lf 15637881001) (lf 15637881001)) (node (lf 963883583378350214) (lf 119861129461846) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1941707) (lf 7674692292762348781588) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723245044590043142) (lf 3506553) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524510351) (lf 113260301500446) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1117012562409209946) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 7969822190140798730272) (lf 974965) (lf 974965))) (node (node (lf 118208171532435) (lf 94564845453319) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593222676) (lf 9298239971626505338924) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 666609716973174796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1024123) (lf 7969849227131725791292) (lf 1024123) (lf 1024123))) (node (node (lf 105014166282383) (lf 113258623828046) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 1135006070466052148) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 7674566188674247294990) (lf 69825364418591) (lf 69825364418591)) (lf 3227925))) (node (node (node (lf 1384583) (lf 3539285) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 981896874993221660) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 138554572243056) (lf 15638012103) (lf 15638012103)) (node (lf 1974509) (lf 972858889681436692) (lf 1974509) (lf 1974509))) (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 8855364983772758523934) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 846759199962005526) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056439) (lf 891800693458386976) (lf 2056439) (lf 2056439))) (node (node (lf 10805780631) (lf 927840488345157684) (lf 10805780631) (lf 10805780631)) (node (lf 16577454265) (lf 136351119769646) (lf 16577454265) (lf 16577454265)) (node (lf 119311441649815) (lf 6936768482219049484300) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549821) (lf 7674737351848366751806) (lf 16980549821) (lf 16980549821))) (node (node (lf 2886000675) (lf 119855693643860) (lf 2886000675) (lf 2886000675)) (node (lf 34638576082975) (lf 136351925076026) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 8560081961807954444302) (lf 843875) (lf 843875)) (lf 3293473)))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 131950455947366) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 8855419042361449857082) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1044913185855619086) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3359079) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 1080981565829988380) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698537163) (lf 9150566958536455831630) (lf 14698537163) (lf 14698537163)) (node (lf 17114734831) (lf 990893083158052886) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220755) (lf 918821194462494750) (lf 1220755) (lf 1220755)) (node (lf 8855234388183685070992) (lf 9372026940224896368670) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448521) (lf 891816086956720188) (lf 14027448521) (lf 14027448521)) (node (lf 8523817079) (lf 990896382766727206) (lf 8523817079) (lf 8523817079))) (node (node (lf 119859250970762) (lf 14362386518) (lf 119859250970762) (lf 119859250970762)) (node (lf 11511308765289616048152) (lf 8855419035764380090414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16711885015) (lf 990906276626694156) (lf 16711885015) (lf 16711885015)) (node (lf 2072825) (lf 990910678565584966) (lf 2072825) (lf 2072825)))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 1116979577059786780) (lf 3825606697) (lf 3825606697)) (node (lf 56630151028807) (lf 13825261646) (lf 56630151028807) (lf 56630151028807)) (node (lf 893027) (lf 8560009907512451268628) (lf 893027) (lf 893027))) (node (node (lf 112711552835723) (lf 3359091) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994347) (lf 8043555122140730982430) (lf 34637904994347) (lf 34637904994347)) (node (lf 112713566560397) (lf 1144050653250650196) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192074417) (lf 972859989193064470) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 810731505810817156) (lf 1134993975837704197) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466515) (lf 131952938975276) (lf 1466515) (lf 1466515)) (node (lf 6107586627) (lf 5903597691702104670220) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466033208) (lf 1044956071641022512) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696838159) (lf 16644104312) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107379) (lf 131953475846196) (lf 12685107379) (lf 12685107379)) (node (lf 16980353243) (lf 7231799294908138962958) (lf 16980353243) (lf 16980353243)) (lf 3326217))) (node (node (node (lf 204807) (lf 3440975) (lf 204807) (lf 204807)) (node (lf 3154468899) (lf 13825064988) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 138552827412566) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8560136008302017871892) (lf 1958059) (lf 1958059))) (node (node (lf 113811198697611) (lf 3391869) (lf 113811198697611) (lf 113811198697611)) (node (lf 131404458762415) (lf 10604036126) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523139655) (lf 1135043453861691494) (lf 44535523139655) (lf 44535523139655)) (node (lf 974947) (lf 7674692299359418548256) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 810743599498428462) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 8043591159733843034158) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 990874390789013516) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072827) (lf 882808887366418492) (lf 2072827) (lf 2072827))) (node (node (lf 855771900802154638) (lf 963883575726948359) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11658617006051033448476) (lf 9150566944242804670516) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12913288357382309134366) (lf 8560009904213916385294) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3211543))) (node (node (node (lf 1384581) (lf 3473751) (lf 1384581) (lf 1384581)) (node (lf 26941055082509) (lf 1144026463994478620) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 139654889193596) (lf 14564335817) (lf 14564335817)) (node (lf 1941709) (lf 6493974572352735019030) (lf 1941709) (lf 1941709))) (node (node (lf 5436088337) (lf 1089564) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 963857187447930910) (lf 62125695688749) (lf 62125695688749)) (node (lf 936862535504150670) (lf 137998776385558) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1728691) (lf 972865486751203360) (lf 1728691) (lf 1728691))) (node (node (lf 12416393365) (lf 12482723845) (lf 12416393365) (lf 12416393365)) (node (lf 12819259543) (lf 8043699246124900122670) (lf 12819259543) (lf 12819259543)) (node (lf 972895731106496662) (lf 792710506539778060) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9335178535360133824700) (lf 990910678028714046) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11476983971) (lf 981902375571374166) (lf 11476983971) (lf 11476983971)) (node (lf 1432179320012783646) (lf 918836584202731578) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15906709701) (lf 846754801579950094) (lf 15906709701) (lf 15906709701)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 1144046255204073479) (lf 11342766243) (lf 11342766243)) (node (lf 945866985711370435) (lf 113263388508236) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 62129454243881) (lf 7010438369321756573716) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1400971) (lf 3309929) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 1117012562409111580) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 9372062995410194464846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718383) (lf 990895282181341206) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013723795) (lf 86870344761374) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 9371729710346070769708) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 138003474776124) (lf 14027432137) (lf 14027432137)) (node (lf 8523800663) (lf 7674692308155511570480) (lf 8523800663) (lf 8523800663))) (node (node (lf 33537319477261) (lf 14630821978) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 1116988373153398830) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 120955675066380) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162371) (lf 990910679236673616) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 11677319196) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 139651802185806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 6936768486617095995412) (lf 909387) (lf 909387))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 8855220868584682405918) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 9298140915524447191126) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177961) (lf 6936723457217891975200) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256524826167014998022) (lf 1144001175697211422) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 31339638579237) (lf 8855355984270085161004) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 990869992742436876) (lf 14430134419) (lf 14430134419)) (node (lf 16712114409) (lf 855785090578890808) (lf 16712114409) (lf 16712114409))) (node (node (lf 10551960982613844549654) (lf 17046683653) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 9224227824150620029098) (lf 8855355988668131672116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 675618015739559950) (lf 52232909938767) (lf 52232909938767)) (lf 3326221))) (node (node (node (lf 335889) (lf 3244369) (lf 335889) (lf 335889)) (node (lf 3959775243) (lf 835612) (lf 3959775243) (lf 3959775243)) (node (lf 5973286981) (lf 136354072559706) (lf 5973286981) (lf 5973286981)) (node (lf 1126030764565676202) (lf 855765299369590804) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 139648580960286) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 846753702403866636) (lf 52232104534087) (lf 52232104534087)) (node (lf 811091) (lf 8560136014899087638560) (lf 811091) (lf 811091))) (node (node (lf 5972893719) (lf 95666437783598) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 837765193840148526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 6789122472035066576908) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072701) (lf 7969930291925018607676) (lf 2072701) (lf 2072701))) (node (node (lf 10625473221738958618640) (lf 1080977167783411719) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100905971885) (lf 9372062981116543303732) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810641) (lf 7305658328797149446158) (lf 1810641) (lf 1810641)) (lf 3375389))) (node (node (node (lf 1646737) (lf 3277145) (lf 1646737) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 1080977167783411740) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5302231115) (lf 1080976068271980620) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 7305631311597431685142) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456911) (lf 8926167068) (lf 11879456911) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 1134993975838146590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071970524325265550) (lf 846766896543399972) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131093) (lf 990888686051000356) (lf 8121131093) (lf 8121131093))) (node (node (lf 14564139161) (lf 927843786880041018) (lf 14564139161) (lf 14564139161)) (node (lf 16577454231) (lf 8043708253324154880046) (lf 16577454231) (lf 16577454231)) (node (lf 1777753) (lf 7231970430594467725324) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 891820484667686980) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88253503491431971867082756) (lf 1080981567373705302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911243935) (lf 927843783457488954) (lf 105015911243935) (lf 105015911243935)) (node (lf 15637979301) (lf 855762000834707470) (lf 15637979301) (lf 15637979301)) (lf 3309863))))) (node (node (node (node (node (lf 155655) (lf 3457325) (lf 155655) (lf 155655)) (node (lf 11611185315) (lf 1144031962022789206) (lf 11611185315) (lf 11611185315)) (node (lf 17114325151) (lf 9371873833230728282170) (lf 17114325151) (lf 17114325151)) (node (lf 134156258181284) (lf 990900779202691086) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 6845792284) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107521091) (lf 8043744299713359953998) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 990882088041611286) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879587985) (lf 774706006252159006) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 9298122870339612098590) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220488) (lf 1130522264866586662) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980582645) (lf 990888686185218086) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698143883) (lf 13825064965) (lf 14698143883) (lf 14698143883)) (node (lf 1107986675349635222) (lf 981880382318870574) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426865737) (lf 846753702068322316) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783935) (lf 8560262135479863541828) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 837756396002066460) (lf 2751782949) (lf 2751782949)) (node (lf 11953868501719538221060) (lf 131955086458956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196222757367775272) (lf 6493974571253223391252) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 24740957921293) (lf 3539307) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 1135039055815114780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124497688531386436) (lf 1080983764853276756) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129722695761) (lf 882787996645490710) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190542357) (lf 981871589245796382) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 7896044227642150830124) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 138001863393348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2089207) (lf 855780692532379696) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 8855274923874838855732) (lf 34638576115755) (lf 34638576115755)) (node (lf 1558312547387064394) (lf 7010429358823966933006) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3514795) (lf 120960775340120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 1080962874132037660) (lf 15637749925) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 16643981396) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 990893083023835156) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81604190059559036492267526) (lf 3424633) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 9297969747952281223198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 9372062999808240975958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175145137) (lf 990888685782564896) (lf 16175145137) (lf 16175145137))) (node (node (lf 118208171548823) (lf 918828890909671468) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661720085) (lf 9371927868729675431980) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 7010429357724455305228) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 1044956072177893432) (lf 16711884985) (lf 16711884985))) (node (node (lf 12819112095) (lf 963882479369502796) (lf 12819112095) (lf 12819112095)) (node (lf 33539064438813) (lf 963869282075836468) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 6936696425724523053070) (lf 69825364451359) (lf 69825364451359)) (lf 3293455))) (node (node (node (lf 79791760605869320014184452) (lf 3391829) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 927853678659469340) (lf 11745452195) (lf 11745452195)) (node (lf 13490512069) (lf 16912449638) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 990906277163565076) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731791) (lf 3441023) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 7896134291938117009438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300615) (lf 936830092997951508) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056437) (lf 990899680899006496) (lf 2056437) (lf 2056437))) (node (node (lf 5972959257) (lf 12080021511) (lf 5972959257) (lf 5972959257)) (node (lf 12416606359) (lf 119858445107246) (lf 12416606359) (lf 12416606359)) (node (lf 119311441748167) (lf 720652912501719052) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347516) (lf 120958896291900) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805829777) (lf 1144027564110495822) (lf 10805829777) (lf 10805829777)) (node (lf 1135011022429913260) (lf 119859250413626) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777825) (lf 7674638246268285353998) (lf 1777825) (lf 1777825)) (lf 3211553)))) (node (node (node (node (lf 548875) (lf 3211569) (lf 548875) (lf 548875)) (node (lf 12148088997) (lf 1135026961791287386) (lf 12148088997) (lf 12148088997)) (node (lf 4765294659) (lf 8855401027962940342330) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 972855591146553358) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 139646433132572) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698520779) (lf 9298122896727891165262) (lf 14698520779) (lf 14698520779)) (node (lf 8523735119) (lf 6936768487716607623190) (lf 8523735119) (lf 8523735119))) (node (node (lf 1204243) (lf 10603446279) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 9371927861033094037534) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540187664) (lf 936849884207251512) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16980549813) (lf 7674692302657953431590) (lf 16980549813) (lf 16980549813))) (node (node (lf 102265185779850) (lf 1089620) (lf 102265185779850) (lf 102265185779850)) (node (lf 66524279119913) (lf 8043744282121173909550) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495359512) (lf 990896381021896716) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089209) (lf 990906280519008326) (lf 2089209) (lf 2089209)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 963857187447488540) (lf 3288670245) (lf 3288670245)) (node (lf 918844288368394372) (lf 13825114190) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016073) (lf 7969714097152671875092) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000833945388945089052676) (lf 3441009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531337228) (lf 138546787434580) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510992432) (lf 990906277297782806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 83418980840614172431630340) (lf 1080950781048127518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1130531064315183192) (lf 5704933443) (lf 5704933443)) (node (lf 66527500640313) (lf 990906279042613296) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 34636831121423) (lf 16643981317) (lf 34636831121423) (lf 34636831121423)) (node (lf 11585104750433446281258) (lf 117659824472116) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14698569931) (lf 6493929531958414721038) (lf 14698569931) (lf 14698569931)) (lf 3227913))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 1080966172666970140) (lf 1400875) (lf 1400875)) (node (lf 963883583311200390) (lf 14362132566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941675) (lf 7969840197942238478356) (lf 1941675) (lf 1941675))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524477583) (lf 10603888670) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 9372026973210245202010) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 828750298675085344) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 1080958476085460999) (lf 14429642899) (lf 14429642899)) (node (lf 101716973740197) (lf 98967723868206) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 8559955859918876213260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1040507) (lf 990896384243122236) (lf 1040507) (lf 1040507))) (node (node (lf 10671546511) (lf 113258758045774) (lf 10671546511) (lf 10671546511)) (node (lf 68723570810925) (lf 1144013269855010868) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364353055) (lf 7969714093854136991758) (lf 69825364353055) (lf 69825364353055)) (lf 3293461))) (node (node (node (lf 1646727) (lf 3359063) (lf 1646727) (lf 1646727)) (node (lf 12550758539) (lf 1080976068271767580) (lf 12550758539) (lf 12550758539)) (node (lf 14027399365) (lf 139654083887216) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 120956211937300) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 1105925) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 9150512888952648220702) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1130511268676403222) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023635) (lf 8560181050895361425440) (lf 2023635) (lf 2023635))) (node (node (lf 12416393367) (lf 98964972666932) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 138550143057966) (lf 12416508055) (lf 12416508055)) (node (lf 118211661586583) (lf 7674638245168773726220) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980484317) (lf 891817186132803646) (lf 16980484317) (lf 16980484317))) (node (node (lf 11208532131) (lf 136348368306260) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705583) (lf 138550948364346) (lf 69823216705583) (lf 69823216705583)) (node (lf 811075) (lf 990893082621181966) (lf 811075) (lf 811075)) (lf 3326241)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 10846892702916925472774) (lf 136348368306278) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 9371927876426256826426) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 5903633724897170210836) (lf 1908841) (lf 1908841))) (node (node (lf 1171595) (lf 3408231) (lf 1171595) (lf 1171595)) (node (lf 103915728511117) (lf 1117010363385823260) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893197963) (lf 9298140911126400680014) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 828744801116946454) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 927828389891653637) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 9298275992726942973982) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948559) (lf 936852083230507068) (lf 16174948559) (lf 16174948559)) (node (lf 8121147495) (lf 990893084902883376) (lf 8121147495) (lf 8121147495))) (node (node (lf 119859250872458) (lf 14362001415) (lf 119859250872458) (lf 119859250872458)) (node (lf 1405189058262794264) (lf 9150566940944269787182) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14564384921) (lf 936825694615896076) (lf 14564384921) (lf 14564384921)) (node (lf 2072817) (lf 972886377472131142) (lf 2072817) (lf 2072817)))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 1134993975837704220) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 131955220676686) (lf 56630687948871) (lf 56630687948871)) (node (lf 893003) (lf 6936723450620822208532) (lf 893003) (lf 893003))) (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349391) (lf 9371720695450234617886) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 981902373356781654) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194321) (lf 120956346155030) (lf 16175194321) (lf 16175194321))) (node (node (lf 98966046916740) (lf 1134993976442454046) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 6493893502061884063756) (lf 6107586579) (lf 6107586579)) (node (lf 16712130793) (lf 1044931877553291312) (lf 16712130793) (lf 16712130793))) (node (node (lf 52228882882575) (lf 16912449541) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685107371) (lf 136351522422836) (lf 12685107371) (lf 12685107371)) (node (lf 139103053766861) (lf 7305586271203111387150) (lf 139103053766861) (lf 139103053766861)) (lf 3195149))) (node (node (node (lf 335879) (lf 3457359) (lf 335879) (lf 335879)) (node (lf 3959808043) (lf 688156) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 139652339056726) (lf 5973286983) (lf 5973286983)) (node (lf 2056395) (lf 7231979442191768993812) (lf 2056395) (lf 2056395))) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221903) (lf 131951999451166) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232238784583) (lf 9372081028500401651824) (lf 52232238784583) (lf 52232238784583)) (node (lf 974931) (lf 7969840204539308245024) (lf 974931) (lf 974931))) (node (node (lf 1677910037) (lf 11677319173) (lf 1677910037) (lf 1677910037)) (node (lf 134702591025317) (lf 810743597283835950) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775720983) (lf 675616916227932172) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089211) (lf 7969885255928744820796) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 963883579015348302) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1080962874132447284) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832836817) (lf 990882087504740366) (lf 14832836817) (lf 14832836817)) (lf 3277079))) (node (node (node (lf 1646725) (lf 3178841) (lf 1646725) (lf 1646725)) (node (lf 33538393350157) (lf 113255335444508) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638077641) (lf 9298086866831360507980) (lf 15638077641) (lf 15638077641)) (node (lf 1941677) (lf 6789122477532624715798) (lf 1941677) (lf 1941677))) (node (node (lf 5436219409) (lf 229383) (lf 5436219409) (lf 5436219409)) (node (lf 62125695688745) (lf 86868264386590) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781587041621250719886) (lf 846764697520144416) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1126035163149123762) (lf 120957017243680) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 14563877013) (lf 12483338298) (lf 14563877013) (lf 14563877013)) (node (lf 12013854871) (lf 9371864819434403758126) (lf 12013854871) (lf 12013854871)) (node (lf 1108004270019068054) (lf 6936804511016068513804) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2089087) (lf 120959030509630) (lf 2089087) (lf 2089087))) (node (node (lf 801734203301724323) (lf 117656670486614) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819325103) (lf 7896125300132025040954) (lf 12819325103) (lf 12819325103)) (node (lf 15906709669) (lf 7305766415188206534670) (lf 15906709669) (lf 15906709669)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 1144046255808168048) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 13690896460) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 7969669061156398088212) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 3342697) (lf 1663115) (lf 1663115)) (node (lf 130304812884133) (lf 1135026961187029020) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 846759199626461206) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 86870478979102) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 98967589650476) (lf 3959857203) (lf 3959857203)) (node (lf 16174948557) (lf 103360737558588) (lf 16174948557) (lf 16174948557)) (node (lf 7986798679) (lf 7969840213335401267248) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537050976269) (lf 14630469639) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622825) (lf 1135002771931316270) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 1044956069225103372) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 972891875030270032) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1613957) (lf 3260741) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 963865983540641820) (lf 12416524455) (lf 12416524455)) (node (lf 98531217821735768159698950) (lf 14362001492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909355) (lf 990888684977258516) (lf 909355) (lf 909355))) (node (node (lf 918828891447050372) (lf 3539315) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770743847) (lf 9150368773764572102686) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 9371927891819419615318) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856689) (lf 990883188224344096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517438318590189256710) (lf 1144001175831429150) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339638579221) (lf 1080958476085788716) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 639588119208902668) (lf 14698569923) (lf 14698569923)) (node (lf 16712114393) (lf 990899682509619256) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960982613844549646) (lf 17046741118) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1548349) (lf 927840484922605620) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 8559964868217642598414) (lf 69825364451415) (lf 69825364451415)) (lf 3162383))) (node (node (node (lf 598033) (lf 3260753) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 16107044892) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 138553095848026) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 882786897133862932) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581174406) (lf 3539325) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458746023) (lf 7600977379558972555294) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104501263) (lf 666610816820346894) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 7231979448788838760480) (lf 811059) (lf 811059))) (node (node (lf 2214797333) (lf 963865986829303854) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 112161863598126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 6936696424625011425292) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1711436586065756268) (lf 990906279847919676) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10625473221738958618640) (lf 1080977169327194190) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103916332548268) (lf 112162668904506) (lf 103916332548268) (lf 103916332548268)) (node (lf 14832771233) (lf 7674593210272011567118) (lf 14832771233) (lf 14832771233)) (lf 3490077))) (node (node (node (lf 1384601) (lf 3359067) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1117005965339246620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 963883575726997582) (lf 6107537483) (lf 6107537483)) (node (lf 1957999) (lf 7969714098252183502870) (lf 1957999) (lf 1957999))) (node (node (lf 14026940559) (lf 117653515763717) (lf 14026940559) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 8043744273325080887326) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 936838889090973732) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 990893084097576996) (lf 8121131061) (lf 8121131061))) (node (node (lf 7969822190145161576596) (lf 102263507550266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577257623) (lf 927837187595681838) (lf 16577257623) (lf 16577257623)) (node (lf 66526426882133) (lf 7305757406889440149516) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 7969930296323065118788) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10773096719422698307588) (lf 1117010364258517078) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200551866543) (lf 7896134307331279798330) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443613381) (lf 7305793436785970806798) (lf 16443613381) (lf 16443613381)) (lf 3326247))))))
set_option maxRecDepth 524288 in
private def p33588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37f47b984d91edd43ce00e801f032143c639183a1028a0e12411c74d10453b7e3a68ede8ec31d343b048079166201a877c4831f69408e34b851709f51d8e3a687629f83095c7e04287850e19727fac5330b7e168a76fc76111c3408c47048579166215a72bc5bf0ef5362e01d8039007e395c76f81991b15208e7fa88228b23151c2c845678ace1bda876c039007a0c1c12f82a891331c2c44c4feb9fd61b8a44cc03b007a0ca41ce836090ab22644648854a1d70cc41c150e98e1218ac30250e78eae1d6c169840aa1cb1a2430847af91821ebc03347ef90c6077c41a87eea1c7143c3fac7f500cd438655c83ef1591430603390c103f9437e0b78084a19b0784866858ea18b21dc3e9c8cf0fa522de2cd808490f305e486247cb91ae22dc37145918b2204b443c88d10f95437686681e28b2311742c850db8fd2078a86cc815111e1f1a86bc111027d14962928084a1ab31d4869c3ef16dd4346026804f071522e646488b90dc521ee460887aa19f1f943dfc8cf0f7d433643d88c10fd142f686690bd197943362df85c9192d1ede46887b6a19703f427c50c982a20e1a863c17b218b041c04250c382120212860c7f30f591ec603387b110f91fd63fa87aea17f21ec3fac8c110b9065646087f4832706540118192a17b170c64750bb84a60f241d650b9860e1a6417450b79f6a1c0431b875e8b530eb441685a8a16b14e420c8446a1670e2c1c1811b02de054a858c7590d3612543c586ef0b6120b64168837111121ce4648872a15f042c0424fef8ea63fba856c8371059226e459889a91c32384411877d8e9e1df436c83a8a1573f9446950a98c9619242038faea06717b481950a78e361a243bd50a581fa036a851c4370c21415683d9054a1433eb484fc2490745427624584c6a13711cc04250998fd6425e3d88066a12b1fa440dc8c11035207e447881ea1271a0c43f50918f521dea847c6830ef522964528646a11b19c424a907291ab14fc01747a58f4a2352845c5010d613fc6198903a8f531d4447088e50f521e9446988811fe14226134865ca10f123432e508581ae13e243fc75120f621fc82a508384c640ba43fc87f0ef61ea436688d30ebd4206471887ea0ab1d442d285a30c7a41523c0c74f0f0141fe3478780a0fb1a5c805507b8e9a238447287a90f4a234c440907a9f7f1d6c7df507b8b4a168c31b86d10ebd40be3ad8331205d41e63ad84010f150c5e394857a86270c5c03d8312a0ef1d6c1fd8faea0eb1ca40a8838a8af305442bac5790dde15d2839c6970cb941c624b8493005d41be3a7875f20db40e4835c74f0e361a243be46158bda1852834c48b20912f2e3808bcaa0cf199c3b4c7010ed12286120823b0c0d221e3d488a10c8d1d9e3b3864711a6238c45047a78f4e221a832c5c30e9e418c3af88d30f5221fc4708fd2a0c7170c241868f0e9e1b34368877b1fc61682830c8d71101417e04f818b093200ba246c491091a00ba82ec77b1fc73f8c440505b8056064282cc09f0836048c0175057a06a239a82ac6d70ef5414e38e85c90ef5214e4598852a0a31994280847d015612b2827c6af209b235446b88aca0973ecc45550498cfa402a823c47f0e9e23943d2888111c21ea4469875f0da21682822c68320871d3c3be50418e1a19cc303503f81ae09a41fe82e8a07b19dc805503b8e5205441c25039a046238281bc6f50af540d64648898a06710dc30a50318c8e221445988a4a05f0fe41de4fdd9fba1e0a816c52b0abd40ae29c872902a215ea3bdc74f0ef521462d084ad10fe238c428502982fa0e8a813c5db03a9409643f902391c6234a405c8b3101540861cb8067103a1ec645487b0a03f0cd437b811f0709407620884488233013c1688222822f046408b86f6a0370cac1de50198e52054a80bc3290709405601d870b0271404e37886f50ae540460f78213201f1c441af4eef80a2105c24584469dd3013c12f826104453b967728eef08a63ba2772c45908be3b92806c46708d2131a805c75b04c61972804c48b0cb9401e027823f0109401611a8392826304540ba8130a00705e40f4500180a211b40424fff824600e40994ffd822a0d540984ffb817202ec33e82a69ff304040f446c588ee1d143628630817300e405c47f391a21fca422c8cf10893fde28e80849feb1ea446987669fe71d34411882b0f521e9c46988871fe3168c2d286d10c6e1d9a7f7c3af0dc2169a7f6c47701093fae45c88c9104d3fa608981369f971d647e54fe78d3e13f20c1c183030e00ba7f2c8e310453f8e3d288e49fc3111401742818cd60a027efc74f07de1a4412b87811fbb3f141d64fdb82a215da7ecc32b06c53f5e39486f69fab07e4177827a9fa71d3c34784830ef61b5c2d04fd18e9e0fc41e3825307593f3e19886f6885710ac0174fcd8eb214e47e5c4950b613f263818669079e1d827e3c75b06620ef27e1c74f1f853ef61d586d31f793f0e7e187a911a61d8c36686d30efe0eac7e2c8e5104b235c4124fc38e9e208c47083ab0db21dfa140c0ab05013f0618f83a89f7f0cc413483bc9f7b0eb431c87609f7711cc3184fb98e9e21fc44087a90f4a234c472875f0c661dea7dbc2570b461b841d848598f7e233c42c48a38c8e239446b88a29f6b1d4429685a09f67238c4704fb1882e113a7d7c7270f153eb603c807f0635) (ReplayFast.packedGroup 6 0x181a591cb2307a20f345a64b2397b60f4c59151af877619728d6c5591f3546ae195835ea3530ecc0c951a78bc6469c75aceb50352383a8d3c5e90bc63bd28d2c29f0cb945e61e89178a2b714ac8ad51a38422468633b860ca33f18dc3af519d84a60eb28cdc69f0cb9466613183bc8feb0cac37b433f90d2224445c854b067e1cd2285c46304721fd428551978f4e23ac3bf51958e2a1bec8c1519391ca1e943af5191813203828c7c2632035463604980b8a317081415351898a5a45ea872c48f21c9461e46e87df0345461620a842ea3073ee42d086370c7a1d7c81c877aa2f71c0446b8fb90b4223948bd51819f8a1dfa41bc83710b945fe3af86330ef545f67d985a122f718f43bd5179825206828bbd0390ec145d60f98212a2e704a41e8854f22e31d848b7c86b11b945b62088446a2d71d8485583aaa2d320ec212516791ba1d7a8b2c11b2031458e3d388eb214d45861e88760a2bf1c04896515d9086019a8adc57f0abd4566463873122af21bc46151558cea10b430251538f9623928a8c26905d944d63399134a29f025c06c514d8f4a23123b3c47d0ecd452e1268630a29320543d6514782ea04d28a2c2690779450e89e85a4a283025c07050b7a16e3ed289fc21106b944f68128760a27719a43b048d7a0c21e9446b47c18f3e1f0289cc70b06bd44de3e987a2a26b1c343025133812e036a898c11b031d44be288848b09e544b6333875ea24f095c893510d8cce4434895d0250ebd44a624a85b50b61449e1e58761224b42ac1d6511f81fe037a88ec8571109443629990f988fe1682872c5b30b611d9e3a6825707961d9a86bc235204142ee24185a0a16f15244348882a1671eb440a8300a14714e42d8504784ae0ec2808c24b0c613ff607e80de9ff7094445244f58ca613d27fac41108953fbe2bf87309f6b11fc7da4fdb8092447a2d4c7530b5121463a888509f6f0fb47db4fd3809644727e0c33521f13ef623f8fee91c7434485948d78e9a42da468c03d2021233e01c8ffa91931d347de48c78e3e428a460c661208d22fe2e18fd2917b17b488648bb8e523f6a45ac7531f8122ce02290d6916317b48724879849221e2454c74f1fe922563a990ba912705d47fe43ad8ea60eb2095c033025518462f6861083ff00d40ff4201806a08020fec03503f9109601b8424884700dc2114427806e109a058c031016102b601880ac815f00c405740b3806202ca0a0c045028104fe022813e827b011409e412f806604ba063c043018d032e02180ca8193010c06440cd8086033210cc0470431085e02382168437011c10d412d806604b221dc049087510f6024843c8873012421c443f809210fa3bfc74f0efd184e2f686129007235c401486791ae219a3d9c8e30f6521be471889490bf238c437483f915220fa409c8a910251f1645487c4909722a442f48499152212a3d0c8c10f4120f6460883c8f9b23043e64837918221223f0c8370fc121ae449886a8fc7224c3f147df91261f7a452c8b31149227e45988b09123232446348179192205a434c8c910d120d641a8890908720d4421489d906a227a431c83510c5213e41a884e911f223c44e4833911e20ca418c88f1061205644788148ffb223c3fe47f7911e1fda3cfc8d10f3d20ee468883a8f3b233c3ce488b919e222a3fcc8cf0ff11b8e45f86e2914f22f437147b591761b8a3d9c8b50dc5191e453864680cf1ed403347ad8f66019a3d5c7ad00cd1e8e3d5806680271e8c00947a18f42004a3cfc79f00253f761f786910e9e095c7ee51238b8e0fc41d586e10e9e0eb432286d90c7e1e0c890c8e51103235c44085a0a0ff1d3c83f43a98ea60ea21d8c75307610eae3a983aa875f1d4c1d7475f8e9a1d7a3b2c74d0ec91e0e3a787828b4b1d442d245a18ea216822d1c7510b45169e3a885a6a217014488544e780a2139a884c04b2211429602590a4a1f7144c87d50b580a242d285cc25f217140660269018823308f408c501d80a2407281fc69f207d414e3479052a0371d6c80d4131807604c2362c24d0d89088e027822288970144225444f80a2113a224c0510891111e0288446889b01442264fb180a23ec23c5c7570f153ebe3ab8fae8b631d642d840bf807202fa05dc039017504de01d8136826700ec09940dd80960372070c04b01c13fa601d8fe882a701340a940df8096037a06cc04b01b1036e02580da817b00e405e40c18072030209ac03b026904e601d8138842700f4109442f807e10ba1dec75b07793f263a68fc88eeb1d543ba44e9809613a2880c74d220143a633690e8a1db19c4876479d8f3a004a88fc0f708aa438a88ec0d90132026e04d865ca23731b45b782f51671446622584190ded445e137826d0dee445629d853d005d16460b180370b21444e01580230939444620d849d0046150a887cf590c1e3c42886c6890c2513a607f84e92211139e273910b882e1122884c09b01b50b2616582c90705441e13483f705d10b9e025804f05cd44162e68c8ea2070cc41fc9074a2031d443a78cd29b1f363c87fc0510ae943f638d871d198143de1d090f6973f1a443448b9e9b1f1c842ba85770832112245bcd8f1cb6066477045998b3222da87dc697091613e287cd0d10052046c111838aa1ef0e7c04250f598ce10dc62a4f739cde06646ce4e659cd236ac26c8e649edf)) (q (ReplayFast.packedGroup 6 0x4d291ec4790c1a19b491e47db8e22183227dc84f0fb513d627a84fa8f7b01240228eac8847108c42187bca40b01fc90252418c92194c266523f8cfa475291ec7490c6148ee08981328fef19843fb523988b21eba91bc3290a0d40de3948151206e41d291ac64d0cb60a9a25fc67b0e1e1dd21c4c4b3097e19721c0c3890de20e02917c9cd0b8627b290ec12101220ed40cb515d82421bda096c1110259439e19486f6a1970454099509b86e60d9c37b4fe186ee1bda796c7290aed34be04880ba9a5702740c847f1840208643fc87f09a5319dc32e828d0c0d3496208842e9a0f0cd40174cef8112032a656c08f01f2036a3becfb31fca1df25eec75317b2229441488e90ef92f6636a86df1693410c433cfc50751218688a92310ae605347f047f7a09e1d7a283c7230705103601f909a8603425c03387d7109e0504008843885b7118407a90e28133023c05c405f8a261a5c3378cef0d96017c1b586ed0de615dc32c848b09e611b427c8bdd093e134c3518ff50896132c01380f901721fdc4308c4e80bf144c34b866f06d6122c279805109f2487432e809906da017c26684c701f23fd4692923080bf16cc02f41f18a7215da02fc6970a26122c27c866f0cba0b6c2798cef0d961d14126846d1a520db404c861708622f7424f84d3071a1a8c0f892350896432c1d1802d081a1064205836502aa09c437b81a704e61be46328c4300be14ac2968cb680bf2d2462787190afe1ccc46288c310ce217c2a58563022204f43ec87d50fae205441d884b084a141c032805f06023cb25a4cc4f0e3215fc399854910ce23120f8c6970a2619bc24584f309f233bc3658745049a19746948099049e0dac30b805117ba48741f5838d246215dc0f882610dd214a4306841f1a561e5c6838cd516922f646568aa30cd245ca695c6970a2619bc24584f309f233bc3658745049a197469482db243a1e44205839b019e4002683cc6717d2341c1e48b329a0f1bec68387629a530b6c245922e9a4f16fc8ca4d2584c202e2685cfeb1169341e46c88d311223f9439986d9075133be34b8513091613e433781d319dd340607480e71d89143607a80eb1b85141e283805f0a1933c60f5821897bb144c245869717ba13ca677c0fd05a6439c7e946298f5a223c3144bdd8cde144c2458bdd0aa63fd4265869709f2023c91c9237093e134c35180b90fee218436582d303a60362430c5531fea11b41b5844b081a197443084610a0e217441e84251a4e155c67748619a56155c67847f78cde144c2458ff5099648e490e849f0d2e1fdc17786cb049a11b41b4900108960554206865d1a52349468380f7006e116c2128047045245723fbc2730cde144c2458ff50996127c34b84d30d4619746948d251a16116c3638369052634bc6838d010a0e08b40f581ff0fee218291cc48b0a261a5c07c84f8a46f144c245869709f219bc289848b17ba154c7fa84cb0cb21a5c07c82db03a63f4a655c5330a5632aa91acff500a211b4388923497bb1e445ee5235a2320d3c30650cb8746101c03c80d897bb144c34b866f21961b2c3cc9234979f2f3c5ee870519692f3e37e86ff179d48d61b5836d07d610c430b922d091613e491a92370cba0b6c5b852358916185c27c836d06d60fac218922d246a197491bc6f30aee315a91ac2b1049a122c91781d3081548ce41a87daa46344542bb522f813219641b2836d00a248741fc80d900f203e41d184cb0e22445c7fa51738e0645ca916c71b20d6415c45852238de2488637a8576a197144c245869721961b1c245866f0a261a5c27c9221245a439c1b69222a45b0db445d86f324454886124922109163fd426582930c113fd62338ff4a4470924028848b243a110c042816f0aee1ba437a9222a457098432e52299122239a913c3c71485489691283c1078628ea912cb25079a2922911c0510c0e197437b81f109f2026488a522185a603f4188521f87a228ea90ec03f0072132a90dc3d3243319a43b252178eb60cc47eb521582ee04e2909c0fb01bd48460488190a41f03e4060520d8d221e0a905c3310709482637d8762a40f0f4c89dc7012275481603c8318a40704a42a747dda1021f72900c1230a86009c0c851ffa22e0ef28fec1a102522f128fdc6670ec947e608d8152a3ef3f041118025032147d612882c6a2730e7489c51f383f20d328f8c1f9083e18328e2c715238947b644487a7215a23ac8f651ef87e61dfa8f6c3f10f021dfc31f86d9076147ae1f991e6a3d30f1445a51e78d221e0289cc329227147963808762a3c71c5c45c51e18666088a8efc3ed208d477631c8760a3b70ca41ce835ca3b3097c17451d78e221bda8eac25f0cb92cf63338b3ca3a714b42d151d18d3a0ffc3c551cf84220d8a8e6c32b222e406a8e5c4830d2613928e4c3b50ded471e838865ca27f1c4489f51c58ebe40e43bf51c38e2218128e0c6690ebd46fe381870117912e6e3488b9aa2c31c0c8b04ff387963fcc89145618afe15828dec57f0a9146ee33483d304f546e63818fb920a946de1088606967b19a459e4ffb8d263fea8dac3d10e061d8a163c0c50d260b1a417c6350ebd1f3641787cd025532c637d8701196146ce3d988d2a3631b744525099a132077260cc65b05552f6e24180c50d26138a5d3cba717b60f0c60c4ba787a20f2c5d34b4d8c2e) (q (ReplayFast.packedGroup 6 0x4e7e8e1821283ff07ac0ff539d8e12181a04dc26b05c2026a9cdc6970d964e6632684f8a72f16542ba53958ce21b2a9c9c10326d54c7e07e914e90b3039404484db263e216428453918caa196c27e44bd820a12f4697538f8c921954153538d882610ba9c5c8130fd54e2607f80dca6b304149ac4fed84963fb29c3c09f013a19729a7c105269d4e16196802ea1871a5c245866f0cb932fe0c5802e993305b486147f58eb61fd2648c66f091643ec587c2cd01fa3f4a584c47d094d2bce82686b085d70bac5848af30b7a2c3a175c2eb1922171465f42eb8b96170464c42e385d6195417153838bda1a0444353818dd21dd2960c67325814dfe80d870f0c9e1dd29b1d363098d4df60b681530a8216c29bdc20703ed4de633a84cca6eb4dd40df537781f644ca9bac7e311d54dce013802b031d4dc63758384a6df0f0c1d5536d82024dae04880b8a6d31c7c2bf9158a6cf198492d53658df64a627cbce0f1f3e13647cb53638cfa02e426453619f66414a84bc45b081e135c992412d82ae04b243ed09710fa163a9afcff509e94d762179339082613ca9adc66d0c0d4d6625d80bca2bb048c8ae535781ca35b29aac6750c0d4cd6146865c8faf135c99a41418fae05029a9c38901754d462358084a69f12ec05d534d834e07a239fc73f0e72495a9a5c1a724a94c1624f842e855f0d1498242a5854a193c15744fb89f610f2796d1151e594d260bd9312a68f00a4111534584461a643185343838a4952287c8590a1d4d06236844aa67f4ae4109474982fa1d2423c859ca67b040405d533b820202e28ebc32923ad4ce62088467085d02be07884a5015d4cde3929310a66b115421c53338c9a13f2998c1c323f14cbe04480e501914cb692b8152a12b077484a8396a6570dd41be86f6a653023c07c80baa64f073c98c53258aba10e2991c36d06ca1bda49fc247200124f649f893d0109233e04888cea60704549815239809248e200bc017003e021280ac015003a02121abc11702650d3e1ab834f0ded04d609a9015022d4c861a981308127024c04a865ca63f136c0d880c8a55f08ec957531d83a6453a98dc089094a02c298cc17123f14c5e5158a310b8628e298ac0f901714c4e01c810101094c4634d878aa61f1bec3b044bf87ba12fa16bc4ef09e21972166c2cd05ae1972986c02d04450a0e03f80810c6109e613c863905054c2e236910aa6131eb41c9c81f07254c1e3fe8218a60b08c41c9530382ee04ca980c223004a036297fc24d048a181a001c849212e000c21c4fed82163fb297ec2cf0446009406e4a27806e117484b435986b204c2512ca39144e0fbc51252fb854e0ab408180baa5f304dc099835502ee1d2a97bc04b00d20bb418c52f587e22b02979c157022204f2978c0f9011e0362977c03d00720ab2976c35f070a48ee0b5923a881310243c552eb8e5e31aa860c1eb21814ba60ba90caa5cf1aac85952e5803a01a405d52e3811e0372970c7d7027d4b7e03d807907454b76040808307454ac607992b0839705b40e581e8a5b705cc09c48378aaa20da96cc115026d4b5e3df80c6a5ab008c05d52d38c322972968c159027d4b3e06784f8a59b091c154488f911e1eb2965c24107054b26472882507554ac63d792b0a293452417e52c782fa021412492c5848a0aa2961c223070d4b063868774a57f1a0c38a9042a36f1c448db47b18f62162a41bc46109ae10e441b8508a57b1eb440f9004a577212443e52b98cee181295bc1710ada4ad6235859c907f20fc43e52b3892a13e22b8c56f0ae21bda958c7e903c13f8680c8fe0a55f07bc10952ad866e09b41de52ab8c1a091c30252a98cfa0ab2953c73b0e821bda952cdd31d0606d477152a381f6453a950c65b04da23542d8529f8a661682922c24d02f249128bdc52d0b8645ea94ec72307094a6e3d388eb20a54a668bb877a918f17b4463529782da054a94ad0250b4d4a4e3af9025217541e634d9078a5231d7c8a68730a51f1c9c7e751678f4e19848b3528d8c221cc4218857d0ae54a2e21884ff09e5456634285ed0c324562944c69b1f5d4a1e43788d2a50b236c44f86aca50714e42b95281840a498a72bc71d1cad436e3d790daa4ff1c8c7e7527d8cee0aaa93dc6170d593f3e3ad8fcea4f3088c1c15277892a13ca93ac3290e520e12935c26324d549ce07782fd015a1edc4075271a2ae1842937d0430c7e0ea2936c733112222ba935c3eb1f8d49a64438800a4cf22943da5265a30a10bc2088572a4c310dc82985c911d2215c27050e78eae1c9c873509d8a2242725aec66124c21d943af83cb0e022d72930c66124c20efc3b2526386563f641ae81750265498633087650ebe46d41e986f90d9a2d3c58d86610d06098c80d83eb208623a444f91b70c2e1abc17782110cee0a9a92fc6ef0e954976391839d202d496e38183c50ec146de33b91b6a39b1d6c8e652598e021d7a0a1c0290046050c91841fd868a07f292bc11f023a1bda92ac08f01f202e405d8cad01b2494e245869f247d494607d81c503d11fbe0b8856d02a504be088812e89a3192432984ca8993134432684c88f9f03d43f78508825704ac1c9881f0f9d493e0b98132a49b0b8491f524b8cee181a804c42f0cea4022924c03101e21e8a923c64f0cb61332922c74507454376032806100ba43742c5524386aa) (ReplayFast.packedGroup 6 0x40eaa4cc7170c21525e2f6868b1149525641683aca92714e437b5491871a40ea7f7c6fd1fdd523e8308825291b169c32283aca8231bf4a08548b8a5646f2a3bc68528ed522634f84950cb9521e04881969c973b4c0cc8e4aa90b071c0f45483883e04942a754818d3e13caa3fc48f099e50342634fef8e323fbaa3ed15d032d51ee9e78182a84b38f4a128d448fbb50d43ee81a4a8f33c84a128d84a8ef140435654758b4e190445c52fb8422515c01392faa8e71c7c45c5471a56e13d2a37c3290e220844965546d842a0e341c1546b8c2e46daa34c52d0d0e095c3a98663286a3b6436a86df0761519e2bf854aa8cb1a6ca1d43b18ea6220c44488b9215a190c1d8546388e210baa30c52d0906169a76cc47f1db1375677d8dd5036e3a12a1dc48b287548fe20a94568827097c209867d04be468c108923e882719dc8d1841328ad517e01e80390549517634e84051f5d128e25186b0a8ab1f6ca2a8606a8b7468c8db91d728b31054a2a45618e321582a2bd1a3236e5156239842ea8a71444a28c48b0999473e38891cea89f1b7c4524fbf87d23efaa26cf41094a35e2a25d2df20055126055866b04fd0c4603f807906213b668189434901339446c281991db10b1e163943f20c2202273dc66b1149372e6e581b71cf5373e73f81b71b9d511e6e38e79036e3b6aa22c19f1db1510e11f83a29be3374474081b71ded37166e28e9f036236ca6e2c1ad035237d26d8cdb11d9e39dc0db8dc49b6337c474b81b11b61510670b8e33036e368a8c7c3d7231d50fe29685c52175422e342908aa87b1864357543b8a2213e2215c711085550e634d9076a86f195483b44c3896a130c32e54358a5a50c2a19d2052815353e0cd819d1a9d50c623f85a6a85f024c05d4d43833606746a1542da77e0642156d2fb01220ab2a15c3db210550a61258318a84f122c842441388261972a12c1030181508e3248653098d508633c909ca83f1a1c357541d9be63b640d48e9c885719d4302842b0c0d506e104802ea8330fdc7df5417a7d24fdc217505b804e416a9ecc3fd27b1218e03388630a1150560558d728823181c3058467082219d4217541380fa02040f454118e3215fc39a540f847e088aa06c10526d549c6938873290df21bc4554f2b82e2054a6f6cded09be3caaa05c10703d1502604f80910999501e7a18e470a8e3cfaa02c52d0b4d500e155932923b15006026804b03a9334699c860508da4aaa20dc41b0a85331e6688c9d0b7a331a46ac75b0dee45740c688d4a14b0b9485282eca7ff18c430353fd885e4aae95586310c094fee2ce817102fa0e029fbd3e9010611cc9fb53f99142088a9fbc2130c0d4fd67e386551f5d4fce38b86810c32184c8ab8732a7e31324266803f09194fbe4508fbb8c0e3eec30650118cee0a44303860d08e64042965c6070c1a11cc7dd914b25954fb603f823f02660d829b4c6fd26d14fae388802d082a1f6c955835124f110ae104842aa7d318349558212a7cf226c30a53e5866214e40c6853f11c6088401753e39e6238fc2a38f28a7c30c1c81f53df8e2a1c7465150858d3e42127dec48b0cde43ec98a84cc8c8f11fc32388a5215a22147de51219cae14cc2df9120a74b16e49d2518b84c2462a9eec16f02a54f6e30b86aea7b309a480d53d7819e13d29eac11302a54f4e133822103ed4f4624d802ea79f14fc24c85b0a79b123c8244ff78cde123c32e45218a423fda9e5c5c720a94f2634b84f8a78f19c413182a68753234c31f83a8a78b14e445d53c384c63f1a9e0c25f0ce219722d4c5c70f021dfc31f863d0dae16a283ec671092a41f29bac6910b9e03149ba8782a77f14e487253bd804a00a40c8514388fe450a934c2f504a249a413f526da4da1aba9ddc02504c24bea9bfc091017d45de8bb90428a4b148c292536fa4b642ac8f45365863e4dba8ffc75b23fd46be3ad91ae91471d3c451400188ae000297bc06d25ed4a8613792a08257058409551598e3e456216dc16705b5445e3ad9116a233014488c485188fe21427dbc7531f6d4aa638892a8a68b01e4865440f88ae103a930c71526c9050e0398142a47b1a3c9304bd9849a48f231dc63b17b142de29690b691a308ec4684c99809a326298dc24126894bf6075931aa44f03f497e41fd846207f21e0c3c1244d487e1e7921e8b1b040c2c652d788da1122921c3d926fd474639291d0a46f05d49214d01873a48da463c68b118d33be0728cee967b03ac680450d81ee143245ec661167922ce38d88bc9163055c45948938e3622c2406c03b11250bfe07482ff25ae203295dc0f925754c560479314a77305cc86552e381f24b8a9dbc4072511468e38891a2a2db119c8b644e788d2139a80ec46720394ed634f80d705d9228e2f688a320d537c60d481ad1be14e161fd8fc6865f0cbc9c24e438332390a954c21123461304954523fa47e12d41544bdb8b8a2f6a9d9d0ad11be1d8a1d4cfe507514ec6393915ca75f170c2d253ad9fc61e0a41fc6330c722d222c6c24305260c6a207c15d081e1564213883f0b190d660ba8358a7574d5421753a988c203dc3d153a7820a03029d2c6790ee90d661ac8356a577023c65683018d3e03620a0c69f229d000e2aa80032576162a001c55509ae10e2000c0490ab20c04001800102814e8e041807d06314e86022815d0f5d)))) (q (q (ReplayFast.packedGroup 6 0x1e343c88c6cabd31e4462855e78e1a53f2af2c869112253f2af1c70d2bc319cca7e55df8ce6541aaeec0d71fcd576e03c8526abb3107c30b9134a117198c84555d7860e4e52ad8c5b50a7256c43ba55d58d061ab28e3c697238d574e28284e0a9af1ab4a6b84aaaba34ca427c55c783363882a66c6672999500e3a9869104ae22928f8d1f1050147563aa91d48dc7571c2e186e2a247097ca0145a9a2463f142d44cbd8b9a32f2172c25f0d320c1c17255cf8c32231aae6c3a507bd572e2e48c4cab931a3c5e255c78d1e170c3c155c58d1e17243c14295a6e61122142c285052a1972ae1c81105f947d617a91f4a4fb098c93e4a4b8b92292aadbc8692b6d570638894fcab7f03142e78dfca9fb1bf4a7e55bd99a213d2addc3cd2b73094417a9448a24b0f2c8929564a39703148e555b783363b4aadac66d28371c44a0d55b3907e45da8eac69f23a90a9610891a309820a92ad8c6e50aed54be2e3952f0ef54ffe9ff92069da71bf476955af8cc21d7a931c32b06c6045493155ad888a1072a9ec48f0b6e5654a9e53e78052063a43ad3e710e956ae33091269cf71d4c129847d1cf5458e2df9163115156a630c8610ab4f1c5484755a5915247367f18e568e1f1c3c1ec91ccab471a0c72b55a1a70e065aacfc3bf0759513e1e382530cca513aacecfc5257d53f629594fca67b024499e559b900a0a02accc3ef257d565e1f99042aa7b19e4a9e52c98d1e0fc42e792c90f05565637485b0ab2315fc29586fd10d22244ac8854cab270c7c38a8b4987de1a4412b8b48ab23535c7f7518187e23f442e69180ab1f14e490b558da70e063aac5c3f12592410aac4c3ef28d1561e06b869f2b0b421432d82e8ab07030c1765581aa8a194c851557fa8da52b2a65c69308fa221a44ac3c9112a44ea7f5c48329950d2629681290dfa0c7c1e183490b4e19143208feb075d137632a82aa890b19b430244818ce20aa21d3c6890bda0fbc44d83a7064e0c944528485090213743cf957111261fec1168216aafb2364434854aaaf703b40f055798dfa16241c88734a7a34f3c9e885b0aaef506492983e8aaeb1a3c2e7877aaae719c415555718d121852ab7c1b3214d467e83087a5233e5012ab6c3ef2a6955aea0c92ad044555a60628daaaacf23748da52bd84ae0eba453c711041e0d82396c23525790d2618f86fd110622243d38869102e42b42a58349075e1cb432188a6aacb0f2c3b15563891e428aab0c3c922754ece1e293b2aabf0c7c8d9925aa7ff40948e953f784264fdc9ff5227847a489aaaed3f72a0e0212aadc3ed26dd556607d80daaaaf08f418a4d078666341aaaad3451a5d554e32d849909364bbc01755518a721d643b691c8912b42ac44a541baa0e506aaa7c86911b244b2aa6c07d085d552e01e803b06c55526347847d17b9551e34e95458e4a1e2a9eac16b27a9228e34488a2a0bb41747da54838cee520a107c20f0412088aaa1c5c723da168aaa0c25f0ce20c1ca01553f8b8643baa9ec5b70ee954ee34b85130d9518ee3a7863aaa7316fc8c4553781ae43eaa9ac691208554ce3868fceaa631a0c3309176a4df075406b95268dc73f8c85d463b8c761b8c45c90ad11ce49ba31dc6430c7554be7f191d2aa5b075404b80dcaa57013c3ad866f0d3209a41108181210d4ece9d988b4a1131a6484455298b8e46229e0c6992781549e2bb85750a761122a52c5770aea1bcc29e853b00a25292a92c7570d3a4222a91d08128c154861db865c9f7b144c7de4e0f818a172c70754a5a94a1972a28c66f0a2651428dec41f2379547e289951d8916132aa8dc4071f5d54661ed93c2a26f44dc09f551786ba0d641b15515a70e51f2a89c41f23454aa613192a8a3330f6c8cc5511889215d28eac67b23a9543e56293b7178954363928408aa171c34a84c6730c19541e01f803d0c19506ea0d945488131a74204546782a207521a5c1f906953b4e29594669abf357c76a84a51da515862958560a14b4294110905e85cf09a434c830705ce43b43ac83f705ca088482f93c0aa0b07bc15455038a3e19bc2d99501891e1332009c013042d53fe2f6868b090622928f1c5ed23c53f5633686cb1faa181aa7ec57f1fde535c2a454fb8e524322a41c2110fb6520c8e754f98de6430aa7bc729222d53d60b7909ea9e7024c05f54f18cda470aa77cd8504ea3c02a76c46510f953ae28885eaa89f513c1d754e98b6651eaa73c7010e9a14aca3954e58c2e1c2aa71c5950e4207c2a70d23b24b91c2e391870b073a1d2a92fc6e924bd537e23187aea9bb04a44b954db8d3e13e2a6cc5ab24fd535e30b841f0c0953562318508a9a7117443e54278a22509aa68c6eb0de21d2aa67c6752739533623e88a48ecf199c3498766a9971a4c45254c989ae1842a63cfe5210214b4a4654c58cb60aa2a1ec6812879530e0418222a98310c430a54bf94de4efc54a54bd83de0e1aa5dc1ef044552e634086190e2e184aa5bc725250552d61fd918ea96719dc30454b1a96217842ee8ef2a9633e8c2f48ef6a19f433c0ef54af806600dc2a7485d90ba20f421254ad8c321c5c39954ab8cea18229fac3fb27e952a61319384a8e717b4a3954a7822e04da009c7fd00254f4e19993d2a94b09ac133802ea947140458454a1a2ba063aa4fc495210952761108d00a3b71c2c8ed549b8806) (ReplayFast.packedGroup 6 0x4a148965585964a02ac52455478dca1ba463e53338c924ccaaa2cfa31c2213647cd55338a2213d2948c6fb25210c5e29c8316a97f1c9429c8c7ca7771254b4351fd88fa48f28dfc68f2b093796035806f0b39335e235847509e52f161e89676927f00f449f4bbd9bca2fac5de8bc518de0624aa24bc5978a335c640c7290a7254ca5e2cbc50b9e3204636506d8cee081c9dd4c818a7244a461b4bc583122b5a5decbeb1bca31bcaa3969d0b9e2ef41f581b307e626a4394853918fa062c0c6958f20da4f440178bc504c630dc5b5867729112f1638886f9277e22f43af88dd0fbe46fc2228a7d178a0f4464051bf8bb215ca836c7110df24ab41df876311ba1f7c52f8c45034204a45da4c81990247f453e4bbd8a721ca45de87f58e221fd263ec04d00a215ea5ded3bf0aa646fca5f8bbd18fa41b48da51bfa37e199c8378c62ad3b5a7456b5547ad3a3794637954598a2173456b4aedaa8a17342e48aecaa8b2c0c2e78c8aa70b16cc28884c88f831f04064435f86521c441f2835ea5031ca419986f69bcb2fac1fd8de49ff71d6438886f70a7e4a040174de5ad3a2fac56b969f2a8a19fc32a8649266e551c8a09581277e1764a5b8431203a31143c78c6b186e57ac6318c2716d61d342f6871708fa199c8af80c511b6226ca4b8ffb2cd6185459a8617057e0acc3048de505224e12b4fd69f15ae172caf4569fa51230dab4ec18917d54dd61f993749323263c4c88084818302ec060867101254d4602893508eeb19ec3ba519d878e4672ac1c2152b055a6e7a98e510a8e3d8ab4cc3c30b515a5e23f85a4ad2b0f2412983ef2d271a4436656918a2a17aab47c66907a61d82b46c3cb1f855a2e1c181d1070d5a260cc8d7aad0f1a6c27e568591a64204a1856838a6642eaa6dc48b29b55a060948e6aacff41ac82b88b28f071c742e68782a0671c7c819567d8a561c7431d56718a7e15043269670acf70bd484556518b8a169276fc0fd0631219e41183ae895f095cb2844a9895e18dc25446cd9dbe1b3436988668d9b410c3668edeacf30bbc84556778cc21d821a5c705069556ce1e4866904a620ac46e87610da60eba9d7c66126dd461e8c38fc8a0671a2c8194b4d8ee22d343574499893210728c1c5330b7e1c748c151cf89064eba8b0c66722c144fe1eb832b239e4ba489f5197a32e16928adc3d722b5524e3ac9492907f55c442a84e4875320fcad983a90ec159d604b81d4ace71c4401e803b06c1545e3889516ace3126c247941aa2b71c44195954b22b54fb611d93ecacdf0f2ca63525b8916496a860c0472181477e3a991deacdb2fa412b8b68a3bf17142418feb105222148ef86e10b4159ae3468610a8ff16cca3f56698c9213ca946c7172519599e241965caccb19bc28f9663891e16cc263566181421342b1bc3cb14c94dde1f69126a2b758dc8c741478dd21b942cb81470aed392e38c915a8aa307149bb41278b12049c2a84d7d9c9635f2b2fc97712b2238447a565d91a64204a0255978d22565ab18c69709e51f66245963087270e4c3ec517da10245f2b2dcfe32c5959668538c668ae71ba43728572abf31254afc4b8b8d061a445c556579eee06bc7085655a14e319254bc71d152d594e81c8780aca30fb41d64f119e4237cc15d8f10ac9f040c697564d87e20eb2577c5c315dd592e32d84ef05d93fae12b8feaac931a543c543b187621682b23c26307ae40ba43ac13b042a21d42b25645879645dc36c916aac8747ac56c55398e3a54e2b20c6830f0158fe2969292ac7b4e8c0858526a993532435651dd904a1e948ee83acac77481c8558fd09f6f42047f28fb6a8db236444888db11361c5c37c86eb0dca184ca368732ac73527c2ee8fcaac6f0eec8d782ad040a417ab1ad435204a457a35fc6bf0cb92386348825707de0f2c4709564ac6701240239570a29b45348af56318cde4222948c7170cc21864948562f8cc252e4943875e81b303ec06c562d8d1e170c3bd53ad8b7e4eb4454561989065862b15c6850d0e2e0ab14c6e90dca16c4329878aac4f1a6c2795131812e44c2b12c6830b9a1c743bd562388d6112ab10c097031d44ae390874a8daf199c36b86cd225643e2b0fc107063558762e7907eac37147c26456198d1e4482b0bc6832241577624a95dc90a319ac0558850ac2b1c7484756138e461d2ab08c0d7210a3f9c28a844aa21b16fc88655858e2a1dea81bc2672911235e3c088d711c921e60fa83868af340e48af426b82a21ca434f80d708060754ac2826b0442087c81b92310af215dc04e84430dea0ba443c8384a06f05ec042846b08ea13d2135c403206e41d49da844504d6341aac2c0d70d3e04240839584ac1f07e4820560da67215e21a5c1290695582e0128029032d48a67f792291cad582629c9128a183089c86056078112031ab02c6f722ba16ac0cb56038cde147c36556018c2e1822289c48b0a26131a001c4570005466e134919aabff14cc2de90baabfb430c61e55fb88fe22922d4c3f10b5142263ad9088aacb1c04ab2544583325112a44c759291157e628b93c8828701ac0a155c58e3a5712ab8c71b2ae1547e337951e867f1bfc19f55f79ee63bda209c699060e104aafac469088d57ce32985b0abe3220c44488b9215a57be32183aea4b7144c27946358c6a496aaedc0812bb557b63c88a5eabd7)) (q (ReplayFast.packedGroup 6 0x355c002809b008636f40238e8d048217d42fb8ea71d1212944a482751d2603f418a400b8012001c6ab894f139202ac48140098cee026a003c09b0cee010c98a8dbc800b010c6de80051aae03e40044005800a09cc16b80431b7a011c74682cf1d26026c005800700aa016402b82751d124abc19d835106b6180474b8e231d4e40140958819015645a2004c00504e6010c04c8dbc800b0b5c04d80431b7a00146ab80f9011e0a8c16c80bc800b0b5c0218dbd008e3a341678e930562026c004800500a6015402b82fd24e62044407881b032a1edc05880411c46066474180fb038a400c74b900503fa0cec744829f255d01063de82e1008e3a3410f8221008636f4020803b098a3ac407f84ed010a11242268597004e3cb2262c2e1093e12946928ea685c311a42338eb1094a3a9a16bc0471d1a087c0218dbd05ba0b3c74982b1000a015c74f956b05c20b5c74184c51aae49cc0cf8e23022a025c0e2818e898b011c74680431b7a0b3c74982e126520b66023945d0136012433e89532732253216bc0471d1a010c6de82cf1d260b8416b82d885c3026c0218dbd04e609dc6ab8675241d0b660218dbd008e3a341678e9305620014029805500ae33d417e88150fda49cc0ee934b1aad0b5e04d80431b7a06746ab8eb7098a4ca204dc0431b7a011c74687bd19ea026c03e82d705b20b84068910b0cb90b5e0218dbd013601ec03e80471d1a1ef467a883f05ae2834111483f813601ec0238e8d03ea088a278cedf0d563a4a04dc7bd008e3a3404d8cf5008636f441f82d703ea13c47e984ed1d620124111823d04824edc74986cb1d761aac5099399143920fe06e8027004a530c224409b808636f40238e8d0f7a33d416c82cf05c2026c16b8e930cba036c9858ebb2d8620fc27386ca907f1ef423d89dd1f62010c02380492a1a284c50e868b107d5b0e3558eb10bba3ada76fc6a3008e3a340218dbd059e08f476f56c188d213b429356bf85760bf2b5ecb712d770fc45ad5307a42a1c441ab50278eaa1d6c1f14f839f9a05449e280d7204d3df69838f8309b23df2983c4df09b63dea27dc4fb116107ae0f5805d260d4e2e126840c83c7078c9c582fcad7308a413b82bb24e50bfe04482fead6f04240f456b587921d822a7c52b0a9d4cc60b69330ad670cec7f456b18d5631aab57c8c50e610abe0b082aead5b04040bc9484ad5703ec80156a982f2502ab53c0fd2d4b073c8a742d381fa0b4c98e42db89b20b6ab51c04b009e0bb2b50c6af209a59dab4fc07f03d159468e78c6eac6f2fc4b1b8c74abfb405405c5523a1da2542a6ec24104454fce08392cb82da070c0f4526f89065942913c16d03d1326e34086851935473e5b882f51675441e2b684f2a2075374482507981da057c0cc81dc9fe31a648834a0b8e22485a0a3d22722060fe47f8823f0e5205443ad956b076e051c1ec83a302fa05e450581d50aea1dc416b4a0b8102473a0a3c3f91fe2440c11f922714161ca40a383312a1a088c0f790a92a361a54965506588fe120c60e41478e22051c1d14a0ba0f2419450583f922063fc411f956b076e0efc1c6821503121d6c6308c6918ea4fcc3b18c6f11a64204625963528c257f46165079a44e41e463851cf82fa549a83cd0651416440c1fc8ff1047e55ac1df922703121ca462e8c4718e61d8c83c88d32a4630e2832d22720ca473c3808c46a39f31c4832c6fd0df63122505c33107f2440c7f881850e0e0e3439490d102a2473c38d969f2d42473c88183f91fe208fcab583bf244e1c1c10a8729066243440c4815118d631c462e86612cee236c832889b187255c493785970862164c5058084ad43473cb50871b07f23fc4881823f2ad60edc91381890eb6311c6388c5d22f658d461c90c318515a868e7871b06620fe48818ff1030a1c1c1c6872921a20544b4fd6a10e6a1ccc30b857d246215dc2ba81ef2d3d5a868e7833107f2440c0c28707042a1ca486881511196226cab888b324de10c430b857b0dd214ec88a81ef0b264eac30551cf98ce5a841fc91031fe208fcab583b7077e489c1c68729031205443ad8c6518b21c543b188d911a622448408735239e15f461a8577218614a4a188c24ad43440c1fc8ff1047e55ac1df9227071a054439496a306a2319463396a118c55a8e631833107f2440c7f8823f030a55ac1df92270e0e0e3439490d102a2319463383a32d4205f40f79230ad431c54b3b88d911221cd4399857d0c2e15dc2ba969f8dd21042a33c66120c94e6685390572ae149beab884310ae9489e0c283f902a21c1c39483311fe2440c868859524624e5c3a0874503de10425eccb6705ea2cc2507c3e9205d283601684489417033c9eb810903a9263e32493988e0f5a74a0c83bf02a20fe4a868ff1071a440c10a81890e0e263c5078a0b14221c6c4f687010ec6236c46c889b112255c42188575272e15f439a8a0c931f1c1c0a883f92d3a543400d803d007e01dc7f891030e525a7ca3380d705c2489c224926f0af61d1c374879b17b2580c4c7569f8e0e00e401f85e90bc213244c7c98f137258d44c1555d87d25062383c72906620fe486891031fe208fca8c969d28320f6403983a30e0e01cc03880190ce65572b4ec3f90032440ca078ff0a6ab185c9aa4ee19dc21dcc7684fd79a0e3f5a693c5331a4d5a1e33386fb0c32) (q (ReplayFast.packedGroup 6 0xefc4bb890787de241a40ac7bd0cc225ec1f7890726de0efc40a490392061ef4330800912ba25fc1f7890726de0efc04d896e92134dbc4b2490784ae5a4a366c3c90d991ef600d89a90f7a240a482c97711f62592481c0092cbd1ef63cc83310f7a026cb3983d7077e0e343808009136225644a187150d2219a489d917711b20fcc448890d28225a744ca47bd93622594481915f1f92250c3de826325de0efc8f249038e2a00244ac803d007e236446988911f66565c486969d132a3fbc336960091f70fbc8f447bd8cde19c44a342e1a07256ba004c7bd1132002204cc03d007e19d430640738d061aba004c01b0f7a02640398071007a00fc03a807712ca1c141708943017a43a4384860d137226a432f89a5079e1a0c38d800925310b863de803d007e0b823dec09900e601c403a807700121ef44698fb3214e26923dec83f11f619a44d886fb0ec20efca0c809b0f7923ee4a190ed1352097c04c883f136201cc038807500ee1a0c330867725de0efc004926091e31a0c3309298907f02f44dc4815813625a2407c0ab0252352a3f6c5471f111ef67e4876107922582300c47f224117d63308764898b199c8a142e18e1246820fec1651c8907c606b93912769016639281f080af10dc816401b80e601c403a807713210026a2e8009010a01644f882e100b2015c0048085098a006c4f685bf13d1006e00d81fc898b015c17084030012021480a80171f061312170c05900120214170922f0012021400d80570bea112481545f585c201640048085139a17244f442e180b20024042945d13e1016602b8009010a405400b805905c2006c224902b098b1c1c0cb43e7889215ea170c009010a015c02c87070806405400b8f83032d0b5e39481512a4d07f622595dc80b3016402b84030012021401e803f28ba02f40fe8a07138e280c33a95070c121f6c384861712e227fc4fb86310d1243b4a368fc9129507f6004808500b2015c0fe85bf0b92006c01e803f05c20b5c384860d0c9a19d4b0889c485af00f401f863105ae182433a89c485c319b4a8386e905ae276487289c483fb00e401e803f28ba272c33a95070c121ba438486312a3e07f48728a1080b3015c00480850036405400b82e100b20bb624a961080b302f424f8403003600f401f945d00b2281c4e98a0313ee1a3c17689fb21da19b487495b51296541c30489ff098a25c2176c0bd1406199c347803d007e14048af968711b60bb44ff40598036111c24f803b28ba17d44f28a19086e0f9c2938a1b00b21404730854722063e3444c859c87cf02f4511801b007e43b4a9190e92b6a167451089730afe0f3c0c483e71ead17d62e48988898b185ca368fc885c3517416b81fd142227cc2e489d883fb07f42df85bd13c907f60fe8a0685af035c00d803d007e112cb0890230c9a541c30487090c6107f62e189d280b3279424f803f0a4e286c2808f7a80af0024042945d202a005c02b81fd127a0b5c24a891d00b20b84489869f098a24a2278d14d1fdd131605e89370cce006c01e803f0d12112c27984ff0a2e24b4b43915f1262236c176c709113e49ec3054059923a016424a869f0eb21ca429c80bd126e0b8448988f1031e199ca0c83bf0ec223743ef91d7121204a40d280ab207a241a16bc919123a0b5c49b818f0b922484394955128310b5e02c85c912424efc48985390e521d64333818f28320efc478876111b6237444f87df05ae475c48442d784d200e401e8129034a02ac48390ed0cee0aa4b3c892c83fb015c004808528ba405400b899103fa036c17693bf05ae27142e789ca85db0bb42e785cb140d0bb64f285cd13a50b5e0c782ed0b9e02f44f086670e0223ec29c87290eb200eca0c83bf0ec223743ef82d70252475c4b54195863e1c14333819485db0d6ca2e82ed017a288a1adc7290e220ca4a4942eda8ba241401d8973220645841e888dd0fbe0b5e0c781a107ee06c40d98da683fb005c80a8009010a015c4c8945d0d3e125417682d70e5214e40fe9129031e241451194191f9e1c0433383bf0e221d8488188dd0fbe069481e80ab12a10b5e004808505ae0262176c009010a015c170945d139617340fe89c685c300e401f938485b306b40d142d78b9a26520fec0570012021429c91291372002404280571322005c80a818f11ea50641df87011f9a1ca49df89830cce1d8446e87df07ee00ec0fe81a1034a075c0d881b31b16369c2528e590bae13b494141fda77e260c1fb9419134a04a41df87010cce1d8446e87df074a125434f803903fa02ac0d181d7035a06cc6c5812b1aa6151c5de8d8d0a2e441a0fec965231e250a0cac3c522d504ae330906e817b1c34aef409b8e220ca4aa54099a8ba26fa02cc6fd0e0a24c444c890880af0024042945d133a26fc2e3890c8013517400489c280ab013c02686f50dde0e2a005c04f0096196c32982ec80130024005898b0b922662029c041124a172448d40418b9a173c4eb400b80a2013c02687290af61bd429c838b0806002c2e385cf13b5002e48d85c3124d0026028804f0096013427a869f1fce125424593910c9a0bb420180090e5215ecaa391850a2e4e5c9554009801217342e389f4801324942df8926800b026c33a8004800f03f4aab4005813619b40218dbd0f7a001475880ff2d8100160028ebb09e2002a002c009000e) (ReplayFast.packedGroup 6 0x1f864c688f30e0200c401b8033277e264c2a7886d0fc206927fbc081255526de4db8795135d3fb691d8360895700c401b847d0cc614042554feb83ca079c0424fd9918e415c8294fd78e424a0a7e4c3cb095d3e0e9b088649efb14b4a574f7b8e3a1b8a796c765204a57fa794c67d0eb2123c2d9922b1d1100260048ffa9e3b00249a84f1b80123f5a78ac009238d341e0048d06830700240c14eed80124f42387c0090e1d3b9e00494f69dbf0024a954ed9801253a2758c009294910ae004842a9d4f00249f24e89801251ea290c0090a41235600488d48a4b00242924c9980123262197c009065d32fe0048cbe9cc300249504e5980123fb2722c009258d218600488609c0700249184e01801247fa6ffc0092229377e00491169b1b002482c4d8b801243da2ccc0090b31354e00490c69a4b00248384d238012417a246c0090919343e00490069a0b0024800402f801200ba042c009010933fe3ad8759032533d63488a1a99cf35cc79784a51e51338e78e8f1b09b2378a666c2ab04ca098c0c74ca987660f8a24ec09f093909ae004826a889f14fc29c844e99231a741114bcb801211d48574bc587a2461a57fc7012249276e38889da93af1a1c4eb4a2381d25afa093c6fd024d288601a90c0943b1a0c9144a1b8e3a4eb250cc7511fd5285e380963e94271c049bb4a118e224fb24a5c09d1295197e280865e941b1d6c8cd4a0787e65aea501c6692d6927fe3818bc493f71bf4a4549f78d3e592a4f9c6fb2c5d27c6380919e92a706cc4a940db81fe036a003c2cf000d27be2dc942093db1a0cb1549e981ca581a4f2c71123550d76388835c86c71c441b14005808a001236dc1c525450e9e36d83a693c31bbc9f549dd8ea6513a4edc32925d9276633b946e93af199493449d38ea23b624e6c67725f5272e34b8c9093931a14ae949c78e9a53324e2c71124c526fe1f995be93731c0c9d943498ea20d224d8c64d2aa526a638e9180934b1c44a2a499d8eb219724cac7591fed00060ae80009323013c97b49898cc6528a4c1c00908f2092c863497f846a4ac24bdc5fb223125de1499392801f06dc0ab81110aba003c970497395b62b241e48aae819303241e983d1163d25c67e794a092df0f6c960496b87160e0c08f93dc92d300240c68653092a42924b2cd651de21294773496187b24b024aec16702ca1cd24accead09b23ac24a9c04b009a06bc0d58dbc92a301440258ef31ba61364776494fa1ca123c9df916d216a11a4235900d099217ac33e936c929b144489784f5257649024a5c00904da32fa4a4c1490aed251e1ba86f692870f941f483b506c31c441b049378012341c83a48498012407c84340c9a43e290a007c7c5109203240078438925317ec37b44ed806203943d140db89da036a490d3a701760a6c049491d80fa01ec31848558e321a1421b86190c222154270490d870247841c248fd81ae1a7c1fe915091eb1c5438d8ccc91bf1bec3808ca891331bec41fc703179520ae2e485cf15fd205639d874122b91ef60bb93068de32b4456b8acb08fa14043788add247a2b52378c78f15b22b5c5688acf26d22b52358c5330b7a4a4a32fc47d0d0a138220bc0f70f610f3e15e82bb1e290ade6f48de1057237ea05ec66504a20bd413d4099814e0bec13c4077804e00ac0cb407580121bc437a8c7d2b5a00ba038c091285a34ba01fc15d027d00f641590ad0f4e237c2d386370ec900ee336862b273900e620b93408037002402690de80331c0489e9404802b2f6c88e943e801300244bb8015007e468c00a803d007e1f6c4a18019002a226441f83c9102a20fc00a8711136219b437d89a90ec21a1c17a87bd11b5006600a803d007e197c3ed4009803626fc41f8015113226c437d800912b21c4401d803d1fb20f5c4a182510cd223d400c83bf0ec2236c40394490132260a00cc3fb002a1c9c388803b007a3f641eb800912b2250c17a96491351005600a898311fa24744d48815002a259405e86871372260c38186610032250c1e782f52d410066004807100ea247418c80bd0072248200ac90d13122054494883f0cc625943a687030ebe1404331869300e201dc48e890d093e149c00a800901ba259400c807511b6234c44f86b1056e338ca6582b30446377a15bc5010cc600ec01e82bd056e0aeca658d051a46339c67f8369068a343a498c65b0995249e38195ae921b249c486492d8cc2556a494c91d1351249e48e89a9107e4a244b2800912b219841f5936f07f625da490c3e328bd247600d8791137d246639383fb21d5244e198838a921b006c4df49099efa380470184d71bfd241638890e68c8f1d4432349038d2e145c93b401b817a006a3dec89f007a00fca83860b0cbe4f6a383c31f1691006e00d89b8813716b40cb401b902a006c04d87bd0d061c1c17a87f711fb185c01e803f29551c1e3de86a30036240c01c894281371be404c4039801201c401c803d00ea19f413183190551006e40a88fd07e6243404d801b0e0e26540c49539133923f63de88fd120a24244f782e1257d24264c188fd120a1ef4330915f11a641bc7d992bf142d241637d870113dd23f64c18899120a23943d2915f12de458447e4905a0d6269240ac00912b1026e00489590f7a198404d881507de242240ac81512fe457c4698fe5120a026e3de86610136))))) (q (q (q (ReplayFast.packedGroup 6 0x51926e0c24b1b8520466aa81991c410f3e1e782b68f5f37747728ec70f5e204417e82b9057a37029b0c3c307a22fba6c9c1991b254d6605a80b726c51bc60d986f0a6a745741d995a0a6a33f04477534b85120a6c32e5335a6c602ea6b2c90525bd30663268c1889bb192426e4809901235947184edd8dfe1f2cb574809901206740cd8d4a9acb51146b24e35880207526b4cedd1c6a067c6b44dcdaa364c6259ecb3d1b994696235844c85170a2c8d253258cfa1332985c1991a794c1e1948360a5f719241545289a5122cda64dc683193513de69284f6a5ef1aac7b4520b87f6482a150c2a1266949ce32694c49e6f517420392c69bdb37b479b51438e0659da84ac165212937760248047008637726b7d13508f2450a6a4c033006e00c46a44d639ade358a761c04924e537366e68e1702b638a26b7c0f31add358e6b780f701de358a73acec31d9206e473a52ef87721bda976cab905ea2aba970c09709f14b3ea118faea58f1c9c48652bb880e075293bd45d0e4e498c9db92f0a4c703e40479263195936b60228daca28718c412395089d8b13d4249844a8a1b03cc2864e93859a0c4a6f3cec50a19078e07981e2967b057c59e4daf9b5e379c0d88e929d8b03dc93b4cef89da1efc6774dad808e010c6d64e778fe6080270cc04f047a02126f5c0431b7536be6f38dae83fb47840fe4dcd82c2057c0ab8e769b87012c8a14d6f9b8603b407a8d6e9b87356c0788ec49a6f34947f340e59a6e370c0728d5a9a7734ec6e680f101d634d26e6cd6301ca373269dc0ed01ea039c69d4de7835206b46f54b3d82ca056470c450d967a14346f352a3848609241b051f18aae47c280ac46f20294a866e18e75036e3b2269bc0ed01ce34da378c6f115994a565f48be1118e2f92949c6610df65a8280ac1052029192e3258657099942be8578b28a5130bd45b6494592b60bd44a2527b8df63df273fc15f1cfd49de0748dcc9f3311547cc446780a2119c04241dd82be0772939c0431b6d49a607480ef1a69498e20480dca47b06c40d48eba9c4706c40d48e229aaf06a46ab4e7f82c6055c73f4e1f82b2059c70f5015a02a4d6239fc73f02a5369615c82bd1b49484e39383290705144e33785129e3319dc786c7090c093c260b6817b0aed3bfe6879074815f3fa438880ae9dfb3bf478b822f1dfd3bf611882351df93c167848f05046e08a47864f059e123c141168f189e1308ac11c82351e113b9e11c94de8727055c1c992f2928f0cc47734591856650f20e6c501245102be2b48946801f115c0074011839a484a006c5910a8e003400880aea463516437b400f89be003a443c257110d470633482510e9a120c3499231114a221446d90bb0da24702918c6dd0d9e4a4a24cc197093200ba917d1290b6a4e02915c619251948a647484a78cc6227c42984a72bb21ab2901c705240541262469048a43f14cc2e085a2a41f097c906c6770cb941562e391e511a6420482a46cd84a61b328ffc6692d2947d608a9210801f039400751f188ca08e4397887ca3d3115499251e182c6059c0b48e28a38f2b4456e85bf15a546ae2608d2e90bb116c42e8508a33f046c9ee519ba4ae4a5a8c3c74d2abd460691e86ab1fb145c640591f4a2d34d947e28782a2a310dc3e58871205920b61d7882d115145360e482e2a28703f4042513dacea065a89dc6832b914476026804f07011a96055866504a611fca1a88851112214c40390ad095a512435289dca22f013c120808492ff05944bf42798d5609e25bfc6870d0a1a045bf5115833e067471950ed8a3214540424ed18c9a1924025805109f938b698b85c70b9e29ea6b0c5bf0b8629e26a3cd471ac23b440cf8e2c9a8f43b40cd8d469db7361c72981991db5443e7aa8e530a8e3d92881c3c72205441e32786492d45005e80a8017032d440e129866b0c8d43de1e18706a1db5a2472450eb84ae0fbc1d650e7aa2e1c4403f824506ae403a86fc329073a0d82867c1150321351e716819d1a8d35760cf8d5c910f1a1c44350c78e0a0c7cb3e50c5848e09341b050c1ac22100c32d8d2504424ed285ad17d11a52e6e344868317352576130937a851b0414146809326a5128e331889f0946229201fc15d0b1e431401f450b88fe585a211c0f50e6a1cc44ae850a815f02bc2528422a15f309c17a8b5e92d309a41fb800b12d142ae38486f6a14b1c6c852814715a9429638e871b189d421e85689dc86bb0ca41ae50718066057c07987a2a0bf039486789e8a0b312547e684bd2ba1415e1f7920c87571b841d54b9d97d250645ce5007a92a518234ac6950f1a319a34ad0070df61a5456a85c528ba1c9c61a869b262241dc1f58be92cda449452e4695aa361a5480386fb20ae318c62196672b5d415e9db8c34a00f1e3c632500182d24c227fdd0fb25e251427bec47f252a44b24dbc23b2975269eb3a8d068a37146c96744a98156214c40391f10951263617a941e92c71d44afd4941a21e3da23f0c9b7135e1f844a08963131a1c048b88f7c92c719843cc89a6928323cc1e883cb07a6258c4ba913f128126063808f7d22de56ba315c62b236d23be048818e90db42acb3b47e1935e26dc3f088f3077e0f441e583d311de266c4b1897512820cac0c6818b0e4600223f0c9b7006200cc4c6899b11e61c043f089810cce1d8446e87df0349) (ReplayFast.packedGroup 6 0x26e04f809a8a371a5c28d498d8cca26324a7c5b3129d13b602184ec9057170c4154a238452288a678c22719e104be0ab812e9f1f04047c74fc182423f02905c7272415387e0af8e1e83ff089c0ff525b8d2e496a7ebc5951fad0a6611d82989093447442446d98cc6535a1d3c6d9074d2d363868b4c93c31bd44f053eb87e25912753c3f71d4d4f763409686a7a34f446f881b3035a3a829edc1ad036236ea9e8d6571ded4ece042832f21894ec6b5e8a0707da2fc29d6c0490086381a9d5c3dd26294d763b287012af94726238935c84e3098413850d9857a033607480cd05fb436417e4ebb8eaa0f6ca3e4ead8eb64722746d2390f85183e7568ebb0c1e3a329c6c5c31fbd49ce22a90209f134e3493996689cc73e8c6ce84a51f11364e6c98e629ac34eac6b08a7b0b922a429d5ca9b154216f45414cc7995a4bc499493150916475264accc7192a170c2df8c8c992b32542e48cbaa09741148258072a71b49cc154865509e53a5e0b281591d2d4e066ca86ab1b3d4dde77d8ec90d563bca9acca6514b616fc52c51c3821a470a181c30506060212739ce411ce61aac7344f6b9e463dac3558f60a61705940ac8e9490f323bc404427190f209c2778cef11cce06646ca52d583f202f2934c0ff229d3e3e96a924e9df349a47c74dd5840e18326e1cdc31df136fe6df8dd4a5c319843318a72a3d3135c8f452cd8b562412950c66122e5389e0e991409b5f36bc95040e59c4e039295dd5f71be206b4408526989be382a931ca63148628f49b78a48a47b140452a51c3a59a02128bac3c707962ce2575c61915d53f0604883b5031d26e655c8ac915b626e45604e2781e649a26f3c67d04c20aa2286c50d1bcd356e14994b2896b140454043cf848a45d215bc3cf056e12d47924d418422437a0bbc5e30bb235040bb8d5b1c4e025c0c98ec1831e048c7e54e278d364acc0c94e15a77a43cc6e6c1911a4a4b826add43902ed35069db81769a533c846948ec6921b243495d8d41033a38f2486cec11ab6067c7134177a60605dc98c890c82ef1e3c9d6817726d61e3c9c28de5275a24340b8808508e211e46e690292152470a6e6c78f270a24340bb878d0bce17642be8dcd24c63f041f489430532484a6dfd23d1c2a36fa97dd3cf20b5243639381770f1e4eb49b593850f1a179c2ec857d121a40a4194871125f61e3c351878b0716192414c93ee921b1e3c3c6890d25f716347e0c8091f812436a2e890ca57706640cd8d6ca4c7074498c49318c9e24c291ac49126f1370e73881991b3d35a66e18ec69a9f353c6b44e8f9e463b040d68e8e9f83298c5308a5514b24d6452e4f07a61636a26e1cd73033238fa694c19d1ae516361d983e4898728ec17a8a3c896b0b0c783428f8652403a144d2af22ea0e0a0bbc17725f6370c3c786a327561e3c2ec85e325f605dc7e085e70cfa0a3c694878724c60a240be859d29524aec238966303250a2697d8d290f1205dc3ab86a3096a163414484c3296512d697d878f0eae05dc6948789096a1bac9c2828f0f0e17642f18fc1246a48341309376a46b1d5c3c484b50dd61e1c91a820726ed34a63c785d90bc64bec0bb8fc10bce4e14147872728ba52a493b92bb26a112d695c84b51a514bee3c793ad1a5e05da923c7190e2e313a0bbc28f0afa17642f185e70f1a1e3c92384c908e216740bb880925f54d6637d9158a5f72984531929114b9491e3c7924702ee167423c91b72429491e147878f0f1a179c2ec880914c24b4c37847af8c2e1bc65308a5314ae298c2788a58891b44e4151ca49147a290c4dc8a62851f17642f1878d0f1e4eb4981848d051e0a8c69787af0de23f060b8859d1b9a11c432993588f5f1e243c38ca90e221eba378d303091a1e3c9c285e70de240a4393945d24ee3f041eb81d511dd1bc63c7938525f512363c786a327561e3c2ec85e31bca1bc4246829124821e348db93d12495123626493250cfa491c3ab82a90c06081c9d8848c8de31e3c35193ab0de13b0e0228ec2a6ef517496146f18f1e1a8c378945d26ed4696238938c8de31e3c9c285d927ba4c648d2808127b61bc49c085b10dd2492a70ac1ad1c294e060c983d707660e8c97dd45d258d1bc63c793ad27ba469423585e327b6589c899808126324ecc2f393850bb21d5c14582990f0a1e2437885b10dea0e2a378c27303260f5c1d18b3d0de146969ee878f0f1a17642ce817d27b6469497d85b10326098c33b82a8a5f71bd4377836119520f8c3c5826325f546960be93db02aa4f749d9878f270a4eb42f385e30bb209cc3ab828b05321a743c4869b229e4694378c6f127014f6e9d9878d27b54f763c793850f1a4f74a8d86490caa0aa414c91b707c64f961d18918a7bb179c3c793ad02e24f74a8d53b38f1e11c49d981710b394e160419384a7bb1a743c4869b2a594f6e329864d236e18149e8cca90dca1e2a9d9c5e70bc61e3c9d685d908e24ce48c2842f271a16c482d96270b6246dc33b878d195201dca92952ca75b01f403c859ca75711e4318938580fe16729c0ca6114ae29649bdca5d26d229529bbd3a3240a167220ac471082a4eaa3d7c7570f16197424793528de31a8cafb88b70de222dc7828d491ac61eba14cc1ef19210a1e14c82869cab402ca8a4d8995920f2c56d4d4f9a9e36240cc8e549dcb19dc9554dc3a4ee)) (q (ReplayFast.packedGroup 6 0x157c34586a7981e2ffca338c0c8d17157cb364565996e22fc644455f97ca313c62883cb0e36198434485ed0e561f846188c3f0e02559494c917711b6265c429889f074e3a6429490e51842140473d89892baa59a459744e1886e1a2c38f85ed0a6616f424195ff110a220c42b889b10e6139427089c9118e157c2b286a70a0618749d08a1927da1f0c12e80c6889f1b442278c74928357fc3d388dd2411113e3688c6f17e2113c3cd45858b0a4c22227c44f12813a663a6870123661da24a0c3cb0cc2599c61e444f889e30f243acf5b1eae155c74c444f98d21c7c2f683cb0cc2312c29595651dd6236c44d88c72066185c10a8759177653fc8db870b089e0f942ec89408da31b4443a8c6ca2774734aff4edd9fc6569a43ac6d110ea1e6a6a0c31f1db921d65f78c9b10ea42f438e877b11ca4184b2b48759876172482988e910ae319c21b8fd90cbe185c43a83c322ea46dc5dc48759a8221d47ad91b707c535061f2965f1eb521d67fa8f188da31e6cb2486d11a8230dc34785c92276100c62d85332bfe220c6228c6329ce10dc18f8875176944ee34795a5194e23845ca4d418e460f2c64d86612b4a241caad840322760e7492e89db247635041f2555b8e3a2e1cb0b8b7c8da3556c64d83cb0cc2241c38e96790b92414c94c88e50f4a2d7420187010da25914621843710e959e639187590e9e59e42018c2f0e0214ac3b488d9186a51cc18e831f21e22eac388839d06ae276c1b0821107c959e61e58661120e2d82b39c3cb117d59b61e58c31117e3132b34c41f0c2e3c62b33cf2d18c1597e4a78c2aacaf30ecaff8c5eac974a643808c0aac932fac5f08be320a61c0417056178b925292aadcc452ab630da416d1830da620b289dc3cb0e3a44ec62d8c332c8a19843419616ac8b1c043818bacaa93198caa4563f87961984822890711ca1e945ae547591a6420446c874d0a6651d2afdc5330b7a57ecb4151498cc211f4280908b20a212b40549148a7cf0f0c9f351b9a2de3b4a89dc71d2b4a16fc8dc913aac2f172494c48758e3e340443a925c90df21bca1e55678ea21dcc6849616aa3f155c2aa8eaaa91b547c7fa925a87570eaca4650bb8a6616f4ab390ba90cf1254b1346e18ec2234c84085a50b4619143708866ac5f0fbcad655678f4e559ab15c7a711ba47eab0bc483206257fa262c7030989581e6ce87731b0d503ea07838aac031c0c8c1482d905a18fcad255fb863e1bfcaf8c7532be1577e2999430abbb186494955d38cc21bec34196772532236c46c889b11225742acec3ef2b3a43aa20bc16908ae105aae8c619112615543984eeb8e06461a277c4ef1f61364e6c98eeaab8b0ca41c554d78df614cc7be53e787de4f9c45a430381ae0c0a3b4c3cb0cc21da28ecc3db0ee9445688a95c486071a7c18191d89f8b3f14a6b55c98466438aadfc3e307ca0cb41028360ab6b024475d936a9de739047644d979b2e39a40cc8ef29db757dc3b98d4d9a9a3b6aad6d535222b3f148754d4da22a359c0cd8d4caafb09b419b81f6934f50044d34cef808633baab5c3312539557e32b84f8aab7414c81c9564aaaf08e41c955538eb21934329848f285d39f62ab85551cf9554688e941eaa970224b5c55479c3e39fc717553b8bea479457c552b88da0a0c88b4d45806600c46a25523848a084aa84c46f2309541e32686530d95023e04792f1044200ba704c049008638220a0c4f3028213d2a7fc72323ad3c8e23284611f4938760ae81631c393c4e7918df505763c4aa7bc6c9240953a639d874102de4cb2751cac115b60f145644dab9c4636aa6abcd671aae34fa6fecdfd1d4606a477141e3846a078a6eac6771ba9537e9b887749243042c49053a7820a537c9d3492192424d2ca6fd18d0711395626e8e54a9af0fbc82354cd9e8a3eac3978fa69def3bdc0cd8e6ea99719e4a8053718dca4dc25d3c69f241d293e39e87370ded291e5d38a47154e0f1452754c5820a34ba046c4591f19022e046808b1149289651283f31479471637d91c4a987307c2858c44a95f1a0cad254ab848a0e8a1e0d22507822c7aa52c7012531528e9ea8dc4819303245318b39079a2ee21e4c3c922ea2c941e98bee8793292451d83c914c552863a09322a92b0984017509ba136584a846c759211951ee1029516807707e401d4f039cba3cf41a28f02a0e71adca3d4f378ce241ca04ad315017e4e9c04a84f89c8339040cc8d74902320447404e3982a23cda6d3cf071ba136966d28e390576369aa45c4cd0d6e1972489c33112260e12a3ec17d213d244e0be92df25ba343c489547b8d82197223ac47908ea1b2a27ec69709f951be07980ed1ae951b610f8380979b1bfc37e8bcc8617012c02884f486130c241858084a8bf0c341878084934f269c1c2545587e22fba5c9d06b172551463339176a89f1d3c38d9153214d511e337953a888b111492d48bfa0c61d8c46990811f6622faa22d0a718b150fe5f583ef16d50bfe15e82fea7cf3f1482b539d804a4f9a884c1f927390b3688482cca7b70d6c1f1504f8cc2413c2fa50938cc2424a165c2cb05aa19726f8cdf127b63adc0d48e1095e7198457985f4a85b1bec5ea44fb88aa13eaa11c14707bd50862459626a423046c908541f9a0e0e124b5c6f512d537166e2944683fb057c0fe53ed8ea253fa8e5c5c52395) (q (ReplayFast.packedGroup 6 0x16cc30895711c9a2f7c30b82b9094a3c64a12452f8e022f8a28fcbe71a4e2fb2282ce5717cd10d634086192972184410a843103e1016e02d879a885701dc08d90c0864b1bec38c831f28ea46d2181c5ab29fd016e009805b0796315c62889990cc21a0c4838b65284e100c02a83251842313462790f123f617b438d88db2206226c1818b2e80b7016c009430381ae0c0c12f8515276a13d410a94c0875b0854680405b8796016ca138055075a10ac6308c2d0a6658aca18442b879620b402a8403284e035c1e58c5b13423164611868323f6236c46c889b08564974680814b042a088430a84311a6d10ae5d8831f29ce3102192c055066a01dc8604055880658e42a0853f00aa430202dc723075a016c5b58b7116d21984341963f0bda56941f58b670eb22d8c380852b1d32461c18e8b4f0e220e7492e8d01203e276c91d8a110a09016e1d683cb04ae016c19283ef18de318463486610d0e14cc2f687651dd6191c46d8bbb185a226c1f5851113864974680814b042a185430984310c2e13d4069842a864b00f4192405b875a016c1f5843518de312c3308701224d0eb638e871f18d1016e3ac872300b60fbc6378c4b18d2198429585ed1dd63a645dd831d0e220e7468090f106ae229a02dc75904ae1c8c1e5805b21e20eb43748357086a31bc330936f17760e74680913921be08ec282d5bf044510d6470963f18890eb63ac8fcb030e449437c9604807b0f2c299803d07590c9662d963f18c1016e18e832916922eec9d78c6e8027004c3c8801300b60c9463a8c5f0827315485e8c3b25365a0a192c05b064a104c60b8c13180e58dc4a087991835104e5f38be51a4e1e645f6432588260c9462b87990869104e2098325864a0f2c28288bf186114161e58d27117e1e6461c432580b6313402d8c3307961e6419244d58dba1b5436f95f10b4d10d61e58533187a57fc44187a710d256cc63987190df657ec5dd8b3b234646f4625441380b63182192c5c9082e317202dc05b18ea016c62a805b0f3230ec2e4905311ce21cc6248c7121ea392a133c753063e1c14685405b80b610d45f882670eb21e6434c874d080614141928bff17ee304423e8667082e4c3c46d885317d2525c127866d0cba3ec42098b2707ca53cc05584ad09ae35fa209c66d0d32104a192c71d09aa199c192868f0b92105cb2545058d320efcaa083c889ab2fec5f9844f8b92105a21ac05b17ca2fc421a8bdf17c22f8c2bc9052886b19bc24785b3129e147c26692e317c21724aa243258cce30145fe857f0a56457c9ae88d9025219b443488912b822e9202dc32500b6315c13383cb0eb2100c6108667187e1c043b088db0d3230c43478c4f0bda39ec597866d0827104c18383e322450c9602d8267064a1e641e58c4b0e0230b4333876111b221a44488c7313f63b4c7f7841f0252185ca788bba864b016c13387990649099e34c87590cde123c2d9851f132a4f042668267231a01a476c43258e3a0f2c192868f0b9210d43339261294a311a21ac5c90796105c6144325983a0f2c8fd88d9112221a46178c391da604a41928baa882f46fc81c920880b7016c3cc8b6518ae0f2c1f790eb215a23b41d388e119450e9e38a9534864b19b4ae0425b87de445202dc05b16c22dc482988e50f4a55945b1405b8f32096c02d8c6918e617b437d8767185a599420f8c4b2aca45bc4fd405b8d26095c1e5871d00b5096e61e825707961c74348805b87de54d43be88e511a6209446440138026016c62a8c6d0f1e319c61d8c7126d2312202dc01300b62f943c795e90796313c3408c4f1862314c4c989970031016e009805b17d61e3c5f48be117da4da45f1405b8026016c3c7825b18d630dc62d83cb1281096e12d945d064a0f2c37d967711b6226c3308f2d064f573c62c432596fe0f2c37d967711b6226c38c8661186630d4370825d8c324a442aa861084b719841e58c391e5a317202dc0130f1e016ca2e83cb18d61bec6318c3716d617b421b84070e4e1d9c61385b3129e3d641f289d907c5016e3c7945d080e1c9c85486610796016c12d852b0ed2236c46c8807113621a4448825d0bda1c7c9b488c71dd62edc30b871113b2181c5b692d5166d09766328ed3025257045d9425b9886311c37d95cf250e59da02dcc35187230bc2bf92908027113c0098c56803317b43a686610df6186438b96772526236c46c889b113e2244a5c86110d5a52b43988229086a141426a81690f5a22943fe825704b6085a009c44f18aa113c2af805b0d4e0f2c2b28013197222fc64540138e361a242f683cb0cc2241c12e8c8d13aa274464383a70c3214b400c929313e63a64244848704520c94193801284bb1a2445f825d19750e9e330871b0d1232344ea89d10df61864b3b9293252227cc46d88d90452226c44f88910c22575420b94ac80b7016c6078bff17d2304464d86610df6186436895ae80b731442cf81a71936313c02d868a84bb198437d86190da259da02dc71b0bda0f2c33089070bea236c46988531136227c7d99633214e41ac36886190c3a186c3f08ca3074e3a64294852f0a62439463d90512116271c8a4825d04b6016c3d095c28da3234c7d990a711b6227c44d871b0c22135caea468b8cc20f2c64689d513a231fc30c92610ed24a4c2e8929113e6236c44585890452227c9d495d48abf) (ReplayFast.packedGroup 6 0x54d44729061188a518462d425b8f2e30da0e6c7150691016e01e805b02971e5c637405b8b6a016c1e18797043a1c445da405b8f2a1e5c0a58c6a807b27b412d81cd007a2dc44f680ce807b00f402d83bf07864e943888bba80b716e43ca805b18e500f63ca83ef0c3600f450d8647077e0f0c9d28711175d00f63ca8679007a0efc1e193a50e222ec201ec3ef04ae1df443288c3007a1c5487b8c4d2b822ec230dc79527be186c1df83c3274a1c445d6461bab3a32547ee41cd84b61e540e6861b17062e445bb8ba117322e342808719195616f437e857f10a20d2485b8b1d2a262d6230dc9ed0c361a4c353847f286a22143d388eb0d8a1b4628084a68d8b568c5bd46a7972e2e3c5be85c908fa140491491be8d272de45c38b8508fa44820e6c9ed039a30b461e8c61189611f42809461094e22120e6c25713da0fbc34986630d4e1b141f78c5d18664afc23e81cc8d4f198c1f793df185e411423e86a68d8b51a436789d28d4f0fbc47488e52806209436f90468d270fbc60f8c23183a30842968f7a8c8f56741f7825719ea401c646461b96ea56945b9425b84b6174e3ca859998e614be61e8c57189613569b48c6884b727b412d953d0f2a0efc1ab8b6d16c22d945b1936916d10d5e1f7959d2b5a1c74629425b8b6a1e541ab825b16be2d845b2847d0a0248a482943578b6a015212dc357097e096a1abc3ef04ae0d5c24b871521ee55245d444978ea6311c6148bb718a614ac331847d063e1c1438e85c91a62499a1abcbab1862431c617425ba1d620a4403835704b62cbcadc8c2086af3074adc8b2a843b0efc1e387751669052ea1f87152b5a2daa02dcc3d18ae318402d84832bfe12fc4428889210e2cea067cb6716c244ec5b2405b98ae31845dd87192bf501561df92c0807b32547ef40398d9e1352009c03d17de004c9db801300b600e402a85e9085500e6009805b08061a7ca1380d709a60c2c842949f131e13d4ac386570926125c76280390b7610ac4fb933905de4304b118d0700fa020c2288221029650bc9dc8d49019e1e6c35190b907ca45d4a3c939f1be63c0474e8f691ebe3d8c078804302ba5722067c81506ad016e009805b019e145c3cd405b843a00f402d44418d2e0304994955e843b033c0098441043914169a084f488831e6c0e295f8843b004c01e80cf088212542f585b30a0a146cafc890321aa31d42188ff5173e43f482188e7112214bc30b81d329e20872297d22d198233547f78cae8a0b033c3cd44418f364e1424a86972bf2240c66b9623261a074c9fd40cf807a016c06785e90026033c01e8440843b0f8c10e4441a1aa1c8c28885e30bba31d47e58b9f21fa410ca6286e90dea54244728825233a110430b86c52d160854a6e967f1baa2d2a220c7230e161d2c1f181311011033e01e80cf00b50d5e0e381c32539033e00980cf0e460c2c2f093cf038e061c0e181c5283e263c27a87451fea3c32067c013007a033a10ecd2f25b2351a067c72321aa1d641858c75019e01fc1cf821d0bb216cc2978617048e1cf41ab90df088108767e58e890dea0874b4540cf8e461d6463a85050bd616cc06786170e7a434c220851f8b56475a220c3e3294e110421884f52652074c6a34441a45a319a067c5050e160f8c2f587230f3212543ac830b019e0c6428f8081027214bc3a0859901a64ca448696052236341c26e844109e51666185875909ea11040c38d072c0914be391875929a2497c855451f8e16362c042814525b205fa067c0cf131e4d7c7864505861616642ec93d7279e588a215c40301ae500421581d4864b1864825405b98ea31545b78c5f07de33d201ec013276e00f45f8801300b600f462b87990a0a1e6428f8c7324b610c465581a718c2312c2bf83250e320f2c90489f111b221c446288690ac650447f795571da5147e1e58c730df630b4333876111a64204aef8c608a0b0f2c26981a70b3e240c323843118e61c6437d8c2d1896199c295857f0ec2236443488731da6392c2b185d324664bca01ec01300b600f43cc85050a1f147c5f24505894214bc0d389030c8e10c45ef912d11b221a4439889117c62f942958bed282215fc27885051da500f602d83cb0026145c34b86a309a6069c01e80d72a6e100ca4f9085217216ec76283e5012a37cc2288d851ebe4cbc075850e807b00f45b288e1187d00f630d87990c8e1a4c12b83ef11c200f462046478a2e0c2c34b85b3132a3b641308fbc8c371e64323861b0d272db4345cd2716cd191e1e587990e3a069c48184310c36191c8fd88d910d221cc4488b6d16c615fc2788ed3282214ac282c5050ac5191e5af861b8796241c4708667183d159637d87308abf04a41c9435fa3460d7a282c1292aad016e02d80130a0a1e6a297c7150e3a3042250c7010df6302a15cc5f511b6226c46986830e3619843809299025614ac3a6812922e64d742aa957105720afc57984a127050d2e375831d06964682282cbf117d62f945f4855f0d0614bc2fa88d31f6614122afc723077e0f445f18ba30e020e7409583eb13b514be2af852f2ced157e02a8be90e36234c7d9904507d623643ac872317c6539c18e90f10abe1c441ce8d0106ae407c1b08a112975157e5f1852b16b62fa438d88d31f66423c82288db11361a0c33083e3174604e4094917326ba394420f85550bba)))) (q (q (ReplayFast.packedGroup 6 0x1e5c5f8867b0b7e2fac5f68be32b4e239c43488912bcd08763ca82fd043a12fa17ecbe305fa1e5c5f38bed174616d42bf812925b2138473542fd8a220c2c3cb83af17cd08762da8be680ab00f49db821d18ae004c01e80550a6608743ca82fd029631cc37e871906922eec24b8329185a50d40678883167621a41ee948285fb312c10ec0130f2e0bf4009803d00aa08741ab842b00aa1c541a484ad284e16e424b831316a60f7c1e08bd116420bd4790442b86ae01543ca8c530dfa1c541a4859f18a22ebc25f84970bc23084215958916c90d5e02a88a90f4e23ac2df95a5214e1a0c63142fd80261e5c009803d05fa01541ab84ab095a138e33c85b913de514c98a8ff52a6512b66288c21165e1a0c01cc47f22060f1c01c44ab80aa52bc622435780aa30fc38a85bf2986509c2dc84bf16c64f9c5d642fd802600f402a82fd18d652bc65142fd8f2a004a10ec79518d61a0cad28c5280ab1e5c10e805518b5087602a879718de16d47e586e90f2e1e54635821d0e2a58bc1768b6a80ab0bf424b805506ae318224bc7110cf216e428889ef28a612b49d243578f2a0bf402a87110d4619cc1ab80d7085617a4ade435785fa01541ab879518ba313438c8bd918ba308c62c8b670cc6186424b43578f2a12ac17e8055097e178463083dd0856313438e852b0d0631745b386fd06520fbc82188e710d2520a02ac5b506ae1e541768c5716ca138c02a459985ea2d921abc5b5097e16649bf81871f960bb435185b5097e0c4c2a093cf06ae594459d941518590d5e38e805506ad0bb69e782ec80ab0154b1745998b6a19e428889ef28a654f4256d3ab26bd0d5e4ad867328350bf617e8c4d0b6a12547e587950dd212b434991d518ae0d5c5b242fd895616643ca8c610a56317417e8c588b3316d47e586e9095a4b643ca84950d2619ec8ea859918e62eec5b8831f02524af4ac888268d2716d43d045998b6a3f2c1ab84950d4647545b6857f0b32144418583ae8b331ba42cc8e6b025225547448dd5040e51648204599a79e3794a318dd51d1113862da8fcb0dd24f3ca318d6e8957138462085b5092a4f3c25f85992c221e542554599878e2cb2270c795188216d47e584e10dd2509c25684aa89c31e542da84951f961ba496c84ad09561a7c84291d5012a17a41ef8808895712ac62544ad877e1dd41e044ab86ae2d8a24bc3ef20950bf65d8871f0bda1d4c18f86ff0f6a1ecca27889b1186574201ec0130f1a004c17e803d029510ce2e1953f0f4e23ac8df403d802600f417e879508661e5c607443388662f8c3cb85c918d6414c47388731c9610dc5f444338f2e300a17ec03d17e2004c01e879505fa52bc5ff8c091822170c76e953e85fb00f4009879505fa2f945f08be720a6239c5f6953d0eda2244434867929fa2f8a1d7d0e50dea54f43b68ed90cf20e4e10393ef12b90bf6009803d0f2a0e4c5f285c90d06414c474885310ae227c17e83af0cbe0124219908b0956140423e8663034e12b405094b1033a25fc7b98f6726423d121d7cbf517f64da45f4439397fa2ffc4be8c05180215fc2da93cf1d12009401486730e1a4b04a0d813707be2e946ea812928c639aa17ec5b517f211f4368425b8cca0bd4128827e80b702ac6ba403d80261e340098393007a052c0d38c3d18c2315c4de84e118d100f601e805b0f2e314202dc393007a1e5412d81cd0b921c743cb905318d6239c472857f10e641848169683086e332a01ec39300b600f43ca83af05fa125c37c42fd8d060bf461843af8e22097c1ee93a513990e4e3ca83930b32052a1c9c05b0b6a1e5c01e8393135a3a2410493d287271e5402d86d9007a16d41c989990d8a1a4a1c9c03d0b6a12fc353833b034e172429587cb078e094c41486792a7a4394a3f86f50dde107c82988e711ca21a44398891104a0ebc369882d0afe15847f794110a9a188c1c9482d936a3a249e9822106a25a2a414c6a720a623a4429905118524da461247cb966e4da459946d9985e30fc82988e91136311c352d5cf1885174e201949c89c71c54629405b80b6052c3cb8c51039a1e5412d84e30b921e5c8298c6b11ce21cc725843717ad138e12d81cd0f2a1c1418f852b0ea61e5c8298c6b11ce478c63141cd8f2e311202dc5d3007a016c3ca81cd09c630fc62694610b861e9c4758647ab4e314a271c795092f1a0c24b95a518ba4da462c44978b923104aff87a711d6569c62341cd807a016c3ca8683039a0bf6ad28c32839b31fc5e08c8d039a321a067c3c70d49016e2da8795019e1e842da849705fa4394294953d077e16d402d87150ea6414c47488e511362094323831f0dfe57bc3e542fd834e016c33d82730d060ac42e4905311d2214c42b889b113e573c3868c250cc611f4280908b0db2138caea823701d20bf44f444978b6a125c8728529176e311c6298c65063e1c142e486438bda513a24bc6830ea62edc6238c53092e0c7c382871d20a614ac3219152819f16d406787a187be4b02067c5b5019d1da68ab94ac8df3313424185c30d06314c59795a711d2239441289dc864f0c9c62e469393321a4a353c98b0d4e1b161048e888d4f262c349d3d31d11191e5db861bab9e2eca02dc99900b5033e4c5805b9d12081c9e9403d80b600f45b88b610d1e033a01ec03d0296016c01e879504b60fbc3cb8c6b0e2a) (ReplayFast.packedGroup 6 0xe7410a901f2b4618041d78c6711d230ac88d8b6f2732202c1288431058a030ca9942f3812a5232178c0ab19b6083e055847f13ad02c604581fb00aa1d6c10783fd090e145c185826900aa07ec05881a7214a0fe48c7818905e22db43458b6485e310e433483d30d220944178833d2432308462788db0bda258a178c43904a219a41e986970a2e1c4419d84ad133631744cf84971846236c46c80ab100e224413f8fd505e60bc430b842a812b1a5c98a90fb0129121e10783f9231e087c1fc918f03121c4421c83d3090e48644698fb309122dacad18b6489130f4c90c88d31f66236c44f88070d22395c62880bd2b7226340fc93551841121e0c484ad18b6317438e95d318b110e659b8b311a4e2cba1fec05503f6022c107875b07fa145c185843904d309a40c080d711fa08844c78f14887301540fd808b041e0ff410783f9231e062459d8c7318c22dc433482510df65a3c46d80b118d230b421ac5ed0d1a258a215c7190df6159439985830b09087e1348181207e23f434f821f044226447d690ed1a4a42121fec71107f2463c1fc8c5718de2cec639866107a61c643b288db11360ff45b8843518d10ff61e986610eca236c44f88072b7202f44c68c2d03f24d52107c71107f21d6c1ce8723203e0cac868927f041e0ebe06b90c10ba6106469b420f87f23404107842a867b16fc6939091064f0f4c59b432185ea1a1c33286ff0e3249b435788af115a51cc401833d0179022e04581fb00aa0ebc1fe818918be31543cd832101622e7c1938c2a87fb022c63a432788fe0c9a1d7c08b00aa1e6463a8c6d18aa0624a578c5e864f448462f432391b2237443487df2406069420f966085735a148b04259a30a42aa12ac52b22e5022e0fd84d300aa069c045879b06420ae419190a501620c9c38191b52306236c469899318a62d9462789971842226c7d9868d074e17b43338f7d12c614d429b825904aa0afc3cf86132ae2211c30f8438864f2edc6938bae86470ebc190851706161a5c3a684ad0e3a02c419884e503122ec45b38c5918ba308c90481810d1a199c46d88d924c2226c19183e9012a2cc405585bb1b090c8e2f6875b04c63c544ae82150c2a156c2aa833f18810c861fe93e11f7d0ae602a81fb01161e6c05884ab18e6315ca6b8c2c81631a5c87d948d20d24c52045c1fb00aa1d6c3cc808b04d206041fe903f0d3e2644198914507d20a1c24990c081171e6402a808b01620ae4628960117690ae60c48c5a81631e64637408b80aa069c0c4832101163134330872b175e27fc46e87df187e0f44296812922e64d74053c1a1034a059c22e80ed2199022e02a81fb064e0ebc0c48bb116ce069c0c48c59133e1cac3f084d3188227fc46e87df11b617b434186610e9a14ac09482b922e616449ae81a1034a11743f38581011603b43db80a701610c866308c57043a17d446e87df11a6420446c86610a66169c2448487043a1cac3f0874d18d22eec4e0870328e60c8c190879d0fca312c2c8c12926ba06840d285812af50c9eb229182843b0f445dd41fb83f6087402a818918be31543c8878f18e231b42998c3b18ce120c2de95cf1102225a0fdc21d28ba07ea12ec6850c3253220fdc21d00aa10040fd8327231e1e3c2c887910f1e097459a8c3716d616f48e0425d96fe1a9c37d825d2b5d1a9e3308c39166e0f4c796432780aa08740fd878f064e1646af48c5318621becad788db113e19845b28c4f13e616449f643278f220c9c35395ff0f4e2374358d1b517691a9e3c88c36864f19845bf83270df61d7c12ec8db11a6226c84087190a66168c12e8694864f19843c78327107e1ac2193c78f187107ee0c48c4d064e06243c88c5b031210048c7869303f61a145ec86a72526186462c46a783121e3c62e469387a62cc2193c189186606243c78791075e316c330832711b61d844ff942c864f226c193442b87f210aa272c64f0ce2283a270c3d1175d10aea7090de882710dc42b889b09ca560c81943dd8cce2ca2176d1fb23ca307a10ec2ed08260bb402a821d07ba30f462b95ff0f4e237489f921b16750f761768055043a10ac2708b2b18620f4c1ee44e1890622fc34783d322422cba215d18f07d60ff421585c320f641fa215cc3119ea2d82176c05505da015421584ab83123182215c055085607ec25584ad83123132255d05311ca1e940c484979662481c620442b843a591c02a43dda43214cc38e85bf2169087602a83dd043a104e2cf841318e90f7602a821d07ba0f445d58bbb175e418c8c143dd80aa08741ee8c3d177642ec62b43dd917e2eacb008c30843b087417683af87a206245d8421d843a0bb60c48c5e843b06240fd8c6103120bb410e88e50f4a48248da8bd485db1e640c482ed236a17d45e942fd814206648f982a885db234c7d9821da0a631320fdc1891865029e2fa88db100e0bd412d80bd15e6029c0fd886280ab00f49db801380aa2f9402a8bf100261e5c01e805505fa125c10e83af0b6a0bb210ec013007a015417e84970f2e0ebc17e84970f2e08742da937f06262c945ad8beb17be0bd4ac28d72875f2fac5f3850b17bd0d5e078886285fb087417e94270d3e02545928ba317be0f34ac286932c0e16fc5f342fd8f2a1e5c5f1831307be2fb45928b5b17462fac2bf83cd02520bd478f92151c7908765f28795043a)) (q (ReplayFast.packedGroup 6 0x8ec3cd876d28460f6c14880770e521ed491a842f234108ee04d80b10bd6187c90a88090b2e164c3d987550eda1dc43e581d3076604341ef801700da08ec1b68e450caa545211dc1d1167a20241d981d3021a005c112806d07be09cc03b87711ac635a477880b10e521ed404e92350552470c217823b1b8635246d687248f9702c404d85eb242a187c40487b302a21ca40a396750f69159e2b585668f8b4b043cd47b58eda3aec1ef47658eca3be230fc7b301364b0430f80910f661d54058876d0766521c03b801f0a7a3c6a30fc0b128021ecc04d85eb0b2e164c2ca80910f6a187c96f81471a1e01dc49b461f8c3e0754a6f93148f6b02c404d85eb0b2e164c2ca921d0f6a4b7c77f47b5a43a40ec05847b38162026c2f58595092e1e6a3d0d5c71d391d9626b84db1c0d1b5ea0081510e521b5a392c46325cd1be673f954702ba385a353c72f29d9191e35386471f42117c7bf46d99ab2066471246c5923a54aa353c4610d4d07f60fe91e10d891b5eb3a85bc8ba711842e945378a6e39e2369c7290b09187e0a880b085e7187c7b5409b8bb202c4179809b25ca1a2a368cc3d02961404616468b8e521a2a2c8c1470161026e05881470bb20bcc058960d0162054424b85910f361b442ec80b10ed61dbc3b987550bc20bcc39488bb0dea14ec29e9605013659d472a840327464ff2368c4970b221e6c3b5876f2c164fa22c8c2f30f2a16ea179c497016216443ca858f05e51b16766816102ca38ba353c45b08c63e1a2d0c4db1c090bce05884970b221c842ee859505e60c2c2d0868b8122051c2de464788ba11947c2461588c2142485f84c68b43125c2c8872b01620bcc3f085dd284e1c840a185950bc21e5424f8d4d0c8e07440e98577131e1ba437a814703a634ec0e880b10e421cac2a9960b067a4fe42b2850b0b425a2c3a28d4f08ca53b411686148c8f0c2c05887210c8e061495688608c8f02c439085bd02a259d2310c033006e397a30fce7303364dda30acddb1e1e3af442c8d6a8ba711747a8450b8a163b5a2ded60b1c0605340cb42f38162125c2c88595016205441798d8e8b4301140218db28b2316e43cd458f828e0f8a2c2c151244240ea2b2c5651c56058c76b4583808e010c6ed456582ce057c727455b9aba38a229bce1b03323542285ce4f0332360a27ecef71ecd139623087b0828704e409b92150285138e1f1819701222022263c4610b1d12b62ba8d8f0aee11b492f449781624edc20381512a1a1c9424b952d0f1e179c0f2857709571bd41784497a76e0544392807d00f6549c71c874720511226131867b09ba306432e44879eca156474f44398f8a4cba05cc6992a81015e38f8056816302c405c442b8d222d82058c78d01610ff60558bc4878348941e08ba2879b2f6462d433da6c22e8c1e58bb88643230436b908e85e71c24317915485df15542ae8e9a85d3012c02884fc843b087463a420f8e2a41720fdc5330a5a30fa061cc330a02308a05cc0550162083c05c942b03121e5c06182f303f64b02171d5a7085631720fdc5b90bc24dfc96c8d4c818730f45dd8c5718c22cec637902f28321a141e68665049e0c4cb289567258102e605887950f2e0154107942b03120c8405c81e703ca17a41d983b5076e4db40e281c30ee61dc417980c31e660c4cb0f90a128d9030e21c868305e60bbc1788713067a1dec47488e51136418406182e905c6490410a81fa818710e434182f301862f64266847b0b4907ee0fd94b918b10ebe17a8b6281730c8402a80b1041e06243b987710eda1e543cb942b07660bcc05c83fd090e3b6c98a9393075d121e05882f30f2e0c4c799442bab46191a1fec3b31fd24c841c092af27dd02e610780b100aa062419082f30f2e0ecc3ca942b05de02e496c8edb262a0ebe1d7936a867b30e462e8c6518a6120c8c042f387fa0bca05cc321041e02c43cb8055031210e434187730ee21e54a1581a717b24a2406183fd25b210ac98a940d26d602e448e833d046a0bbc7398e0926ee00cc0b092b10c423eaa19ec7150d060ff43bd88e520c2239c448833c88571e5c215843998a2316cb0c8c3688572f6476d83fd8b8616fc61843af85c624749579040867b0cf417a8b6528222d8a19ecb2b2a7e2cb20fdd0650b49030e06181fa817345b426384911dde01f405c432180aa02c410781890f2a1e5c61e8c5718c231bc63984830a6616f42d088851136573c63442f3ab9630ca107c0b100aa0bcc10740c397b20bd406142f387b21c449d2879707f240bc921864f0caa196c3ca85dd19a213ca107c055041e02c2178c38b070a4b7468742c59aee390c7654269a5b2202210fc3b3116d083e0c487970f2a50ac27183f9030a02fc10f831303f60b141788b9b018609a43a8820f175230846128c29079a14cc30c832085e31d445dd8c2d167631bcb2883cd05e10b165d88c5b1662308c1e68bd9015635b43b98d7284d331443008c26841f0bd43a880ab19b635d410785bf079a2eba0fdcb7116d62d945b3850b16bd030e59d8b2f0c022ca2058c08b276e07ea045c1fb00aa022c05883f90312463c88080c30a2e0bcc1348c75173e315459c8c5f18ce30ac5b785bf0a6617b4335847f04a240c487c426986161d6c13440c398ea1e6c62a83f90312317c2df8c6d0d06463c59c89bb0e221d6c391927f1a02) (q (ReplayFast.packedGroup 6 0x4a0c236958f052900366bd8e491e923d340068f4a8ad70d6c19e451f9a9235f4285856b0b0608aca6944998a3e10643c7872b0c2e248c53289932272265c44689910931265e4cb89a19452173452c49979b0e3d947298f55001a3d824c9c73d29b216ea491c51f08321e3c39b87450e7a16ec3ac8d4d0b5645744918c2d187a264cb1b818f1afa05f404b84a509b634e24c9c3a513ca2ef4280821d02f9248e3ac87370e7a45743a282c51a9a07f43c7872b0c2e2bb493f818f012e44e46a68d49067a142c0be89231a8e264c2e685cf07e22ffa4c9c9370a022b32491c3eb2656371449149918b9e173453c497f8f02410c38e8a2f0b9e29e228fc5bb0e7a1cdc4be83e30eb2147a392c7251b2125f62d58eac9247248c4bdcaf10a022b92491c68308c219842fa88db11a6227c7d98073208603dc11a871d124621f224cd63712c6291c24c896b8ef61c7452c449991ca1e9424c95af124e1c0452249638d061a3c53e4419883219dc9bf495b95b612d61e88ac0893312d453944198b7616b42dd8419278a10643c787370e7a16ec3ac808b14ca16ac8ae937f2c9e06245278499293e468c1518957947a23b61f78a48893334bc03e818926fe061c4768957271e07cc226849892af0a7430648ed8eb223b4306495587d60a8a25aca8d096a2a9a20cc73d0b76106429c94e324fe216225ac66311d2239444f87a50d5a457c25a49458b9a23f62e78c308c5f0fc45f144198b761cf439b88fd26521d64317894509ea141420c802712e125162dd8759089a16ac048915d26fe1074836802e92831c745804937985a2b8c5708adf0b92443a47ec5bb0eb216ac7e08a4e91db0a84a794439a23a10e2047c04b011d22a637788a888d313fc234414b8f1a052a464c6ef12d5231e2db94ca91831bec5e644158dd21052004c32b001122c6236897a9153150475341e382ca078a366c6690d99229e1f89168911b36245144889a14e2972440ca950b9229f243bc9451359003622d800c90e30fcc5144859823623ba428c01f00d604ca423cceb19f2066c68e483f96e22d945b3916316d120b66d1819f1a691afe39390168d6b1ad435f4829a5da2b5a413d40f0709202e111838090073de47ba872f1e751af635986bd09951fb6012801d0046099478a42878d720a1a3c9c7931e411f2e23184611f311ed639483868f6740342244793a5ee3d7a08ec1530052047493c46d98db23a12392ce5d03323b8a2eac0910b0b05443948147278a582c11d44e38b7219e4a29449b87660f7a21cc729283d09a6131918c83a3175421c888c82fb39346c081991da902c60558d70813702c40be826902a20c3404d86c30d720742186c74728f909a605882690bce071c3694269813605f436186b90162126c3948147061a09a481383e3270e1db43da8539279e31f478d430d8162051c39481510936026c0be8103272634bc048830d2ac6065cb05853d047615ec2cb8f1c893702c40a885d9013605f436186b9016207460e88729028e4f1445d86f32a2908fea68929c82fb02c424d817d278a40ac7e693cf08d611220bec0b10e52054404d817d09c616142f381790aee1bd483a823f0f320e8a2c2c0b102fa138c39485e70b0916f60fa950489c7071c0bec0b1028e054427185bd280259d403b86d7126e1d1c0be94428b7b138c05881470e52054424d809b2c16074c2de8269204e0f7c1f187b50ce21e4c00e8023013a4b7c96e8f151c8a549a2dec14700ee1ca40a894870122007c29e85bd0af61d1c23592df089243ec69744e38162051c394815109c601dc4d344e38162051c04d84e30f2e0f8a271c49b04d2100c05881470e52054424d809b0f2e050c03b960b03a6138c048823b024214f42c985e3219215eca6e939b08911be6737819f1b390bfe11a82fe8d171c840a1455b8cde1d6c248826f2915126e04d80b109361e5c0a6c14d0b750b161628d430ab5126e05881510136126c359866f01624efc2ec81d111761bcc263455b8ab63b2a24dc0b102a2177404d80b1288e4efc2ec857500a24074345849a8dcb17642ba464da16600cc6d289568c3f05a40b08e4e8ad735ac71b81991d79132e3ad9520898f1ca40a39514893719bca8384ca892f387c37c43e78a161cbc162409b8936026c05884c70312125c96c856b1f9a0f8c30f93cf0b261e541f3902a8c3f026c9e280b08ad7428c32688090bce070cad894e30f35126e04d80b1098e4efc972937f1d1241b424b80b10136131c9df933d298a17ac2ca879b21464b949e7853909361d643b68f1a87cf14e42b592b707cd131e04d80b1029b17649e2409b829a4b6c04d423b8aea014470141d18dca1ba42bb409b8476053404d80b10aa607443958795098e051c19e44c78bce17a47af8e511ec6058c30f8877098d187e0d387d31162070c74e45919cde1fb47d3458f9f3a399c2a38f8089d739c47d485471f1511a679184631f5108ee05881d10f2a163a0e8c14d038602c42f381c703ce079439484ab1175053696c81d10476178c04d80b1101216440a641d1a04e08ec2f180b10c3e32a40e8876d0ee215d423484eb0e524d4a234c0b10476178c30f83b303a215d423480770891187e11d85e30162164436b414d80ee5314a4385110a3a0534a88429188c211547ca423b8136125c05885eb242a16542c9861f1012) (ReplayFast.packedGroup 6 0x180452c46d98f1e022a327cdab288113862508a9b0b822a82250c5c70b9a2a42166cffd01fa0b321f3c5c719790bce1798dc50b9a138203ac6812b51003600680750b761e6c2d5890525b10c0e1818dcf036206b46dc435fa78a022a181ceb51de908fe2fa83032b5d01d600680750e164b6202cc5ed0c323502006c23f14be003411f83e714c2298c03a89b511b222443cd85bb06b6016452b8a5928220e341af43e7847e297c006823f00ea298497088c10f3616ec393945d00b20f8c5298a6314ae290c5249263147a44b41e2892d07d6236c8878a292622226c44f93c514ba491c12e8a5480b3062402c42798afe39b211fc00d04f201d411f879b259a16ea11fc5bb01361e6c56b864f0db2026c635872728ba4c4402c8a4707c6353c2d5914113920f9c8cf8dc480b308fc02c814909411b662dd85ab1a5e01ec03c8d6528ba1c9c963935109420472327c09b15ae1e6c2dd809b18d60feca2e8a4707c61ebc6a785ab07ce0dac6b2931d1b8909e62dd827903124f1402a4565905a353228fc6d9037206ac77d44b587ca0f246e24295988e04a45db427980ea00342dd879b28ba09e42a9805906b652dc0a7814909420cf41f18859031e15946a782a1012e4e8c84f8d3b052a0b141f383790a3d12861ad93f520ee0fa4a59820d05324f9213cc79b28ba08fc13c83e507920c4c9bf82a182fa12d46a742798b761e6c11f872704f21e2c32486550b564e7448283e3055a0a6447186eb066a4cfc4778243199909e62dd879b047e1d643c485ab0b5a241419e83e304f205f46a786ab121a0a14a594279854252ca11fc727066241dc1fd864911c60a64304418797d22bdc4708aba801b01d42dd8759001a14e413c94e2801b01d40c3878f14ca16ec3ac85ab04f21c2c3ac800d0312128411f92a70e820e7c199864e8d8b292c52644a18e161282006c6c5047e1c8c385872b254e1d0440a839f06620ccc4b889a707c623bc4cb933f013a025c0068dfd0792173c2e682ad131e29e2362c7232942534485544a1880625520c3c0750b76061c25094e289f30f2c5f544a18b7614e43ac82798e12426a0c3c0750e1601d43c7818718de16ec250808b04f216ac36284f90b9a2ef45e88cc3194231e41f881948d8b12543ac83e319520ed41d2818b254e2ef439188e32ad608540a98079028210c49cc8c6284f301d40c3878f01162bb413c84f99a9a3c649bf44a18f1e022c56b418780ea1c2c250818700ea1e3c04585bb0b5613e463a827905e608743c78c2d0d8a1ebc6af81b318962fc40ca8bba8d8b1c8c3ac8331215513e62dd85ab0f1e022c13c82f30b9a31542e684e1092a1b143d78d4f02fa1aac48684f91a8e0fc45f244f988160b4c16a84f88d8b1c2493f44a1830e01d43c7808b15ba1c2c2508ada896b1aac48644a18b7612d4a9d88d31f661a0c24a827909420fac2f993730d8a534494e811b02a6020403c844b02811b169ce8741073e193e99f860a8be74f0ca0c937f06264bb448644a1a08641ac4a0418780ea1c2c0c34283ab5e1c04567418780ea1e3c045818704f20bcc1418c2d187a17cc28085cb1c9a3d747a8854719490a0e250828285e73534b2782f2894317cc250864f0f5e35346a385cf07e22f82327d2ad0e12182c78c8f0d2a46193ca6883bc89430fac25045f39e320322250c5f511a63eccb12961d186109e678c83e8830f1e3c0458add030e12d4a9d88db100e1c243058f1903f24dfc1f48d4d1afa353c0be89370d8a129413c42838b9e44120c3caf115fa2b1c583897b02521724734407580ea061c14184a08b33166459742838b764b3414181388943061c3cd4303879612820c3c5bb0eb201d439e87370606529a03ac5bb00ea061c9e285bb0312185c02a86f0891b29441f78a40830f01d42dd8759030e14e44e694b700b211b424693f5052a1e242f94295a66e0a52246c5bb06b616ec1f4848d07c527468269476939b01d43cd49c98e5215dc0a78859031e35346a38097105b06cc0dd882c936b56bc38086fb1515248e38a8a96905b20b46e347afa65221646e247859bfa495439246c59566172455844998e2a1c74582418780ea1ebc03a879b0b764b3403a81870b761d6419e85ab0b5a4e743cd872728ba12643628faf29ba19241c183810dd63fdc99646c58f365174393937307c60fac3c489b90be6371404b8e271a0e589c36283868be74cac08d85f32b191a764db838289334b748a541878b76061c966879a830f1e6c9fa879b0b76061c1f4448d84c61d642d6818d123a483433b80bb0f0a1a744be85fb28520aa2151cad90afe2b420c3c72720ee0cc41fd945d0c92238c0c6891d0482537405d83190b7901d62dd8075278a16ec03a82a303121e3c0458a65030e527c4ab949f011612320c3c0750b761d642d581870b5a293c683841d08da113220cc2152cfd0a8e03a85bb03120f8c2dd8759065216ac527407588321cac2dd87590e7a1d1439b878f0932125449185530a72538ca499257136a01d40c7932b012e34ec27c869f06ee272453289a706520a8a4e4c1fd1a8e0b149d8888d0a3d01d624a818d066e01d24dac3b527b5269e51483f11491265e4468a2f145a28dc519871d0e0254c2491c5bb09321cdc39e85ab24fe248a4c9c46d2231248e3ac915d26e6063c04b850489331cdc39e85bb0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dcc86584a1810210ba1acc2950f350bb62b9958e852b16ec38494d8829b4b64388800da9fe1bbca2c83590e95001600287910019001600680050b760bb43cc8a65029a298c52b8a530e02199c8af88db11b2226c4488a6114ba41bc1f58295134d0bb62dd8005001a299453187990346295c1768a5314b2457c4698fb305fb414c52a42eda93e294c491915f11a63ecc51e9535031223b20d1c1a314ad0b9e2e690531455068e4d08a5322be234c7d988888173128451785bf14610016002814d011500160068997000a02e42dd81a3057f15e44f641a3834631d42b58c49077e0d6ca0c92d901922ee45b7907d025230ec4aa85cf2ad1068e29c81a30ad60f441df82bf06b650645d68ba9169e457c1f99039074d0afe1e8835b176d068e10e8a0b2c6d02e60d18adb0b76068c0028997001a02e456c42b585ce557214ac6890a720d6c3948331250615dc94684310292185c33695710c120854a558382817348244698fb311b6226c56e8715159e0a54566868f20860fac5658acd08fa1a3c333874f15aa17b4a4b82b51592238473d835b15722abc1f180b8856b19b412787590b5a197484486b30d722ae48a08609056a0afc16089b71bb10a5638a8759092a1a5cafc890315aa10c434482950c21068e0028997001a0bf42dd81a30ac630ac24a869720b20bb46338d5f0d3a41ac47288250cda132c310469da8aa41f41ad83e88ac731c438a8c3b2aea2394412866d0ac65154310cbef26ca0d6c5dc45639876173c2d6908922822dbc4df80c5095f0ecc6fa42ed8eb2125434b95f91206319c21884af11d2226c44982958c2e19b458786ca834700344cb80050b760bb446e87df11a63f947d982fd052a1c54acb95750ac606840d18621183e04a41ad8ba88c4302843ac80ab1abe18845b08b2b0b5a4f02310c62107ca468c1f146218d2e125435e45638e2a55d4acb84af186a1d6424a8b6927822ccc7e8856317d10a5617688dd0fbe234c7d9862103420d6c14a462198ca12beab7906a8857171c21542fd801a265c00285bb18ea30b463986fb0a720d6c3948577029e312c5dd812923f623743ef88d31fca236440b81a5034219b40558b3b06960bf43ac85ad207a563217ec0a10cda195434c86b30d720bf425794b309ba0e341d9869c88571c5437d8fb9279500164cb800d0b760014310842b15ba113c2bcc671077e22344ad818d0316463c8ad80090d720db46669555051d10ae3108005001a265c3c2842b0af21c5447e851f986230fc610851f18a923f62e687150b7623f461d8c492aea15fc47395b71de923f61e886fb0e2a1d642d693c1228223f4aba88e50f4a44b460f89cd16bd23f68d18baa8af3314c38e8c391852311c638851f8af255d2215c00d132e001431087850a3e276c47e85bb0eb216b49e0842b18a9276e2dd87590b5a4f048a085cd085630ec6248b6f139b15fc707442b882e10ac4ee4785987a31cc62b85cb0f0a468c10e4785985a31d437d912d11a63f942dd89cd0eb216b469793c1268a312c3c2910e939b31d42dd87590b5a4f048a08c2d0df644b44698fe5139a1e164ec83d7095d188600289970c422b744f6844f959a2b6c568844f15b11886002800d132e16ec2d6937f13ee0f941e489db0f0a18844ff85cd082e3d847aa8d87094a30aa4fbc4132282191e33690888827104c32383bf13b617346a6923b06060c9c2bf8b2d07a63122193c32718e1276e4fb8c7288271e144fb871513fe173c3479575139a105c474858d076e315461589db08fa1a642098c6693ff2cac60e8c31185e02ac16cc5cd05b127de61e8c2d18962cec62b857f0156172c6cd478598e6147e61c8c531852311c63885cf0d1e1c7433394a4800b00342dd8759092a1a5cafc89030a3e265c002800d0b7657e44f693290b76125404b878507ca063c08a850b05470a8c56749ed955e0f4c56d4785a6521a5c3c28ad893d3185c2784785955e2b3c5658ad1015615fc6c186bd8cda132a16cc57f1b35001600689970b76240cafc8697092a1d6416c851f012e4ca400283e5031e04546a685cd0c432f9461f8b2f2c763152002c5bb265212543ac818b0c420efc00285cd0c8f2cbc1e98c54800b134ca0c80048c4316ec3238715092a18842e68c3f18aa47944698fb32b2e158c5b246218c4216ea323c0972652314c2e6862107ca063c08a8d4c8c4312543ac818b2652134c00285638cda283216cc903086257e434b84950eb231d461682d90a3f19c483e8b0f26e64d049ca42d998e61bec89688dd0fbe23644398c4b1676315c28f80ab0e3214ac2bf856307a60b6228fcc4b1c96315a002c6a3229e4c7c03c80e32196054c3108d4d092e365c002858d0d7a1e14323851f21c608dc7208e74895f2dc42578bf093bb498420b8667183927666258c2d18ae27645dd49db8e2a1d3c59c8c3b16de30ac335825123de11f4474949718cd276609491b920cd275e66485c119a5275658385bf1619274e64385cd15d12736a518d4c93934ef46e6450f8796143a4cbc7990019255699491911ffa55ca4a0d2910aaa230249bc47f0cc21d34ad78f7d2362236a437c7170c3221bcb3547698ed22302486c6832ca617d2460c71700e920b6812921e8f5f18643c5c72925191cf62e390928e6f459c93746f195ae171c83d86eba14e318a300ca5b14a6) (ReplayFast.packedGroup 6 0x5f6330800d11a6236c6259081280a18f4322848b034e19d40c9889f100e1984506913f2ca22cec35791bb0c2e442205cc0050b66022c0be879b0172095462f86a3093e0a8458b8afd093224e449a8b0713aa14b42bf86fd2c3245f47cf8ef51186108a150c3e718e2315438a96192b4a18f4348919716de51543ec8c3a84ab1a8c12a8ad3189a237c62e8715093e17344cd899f188215fc7cf8ef50542236446988911f6646fc21142a1a41246d41df850f0d264aa45d8425584aa0a846938ad085432c14a9c8afa84ab10ac12a8c532a72586464140b981162b7462b8c7518e6068c14a88d3210231842e080b8852b5a3c9048b3b2c6e44fc10e4255885631ac34b842b188e41542879069064d07f638a952e83471bec3808cb482fb00142d98799034631d462f817d18d9068e3cc808b034607f462d8ad30aca19846268c412c2a1c048c941fd8de21cf414188d31f66568c56841a381162b74637866118ae3184416800c82fb52bc62a411d8eb655da05cd1d3243e3292006d25918950016002841f001a04742dd9339296e298c3c8878f14c202e40be88db11b2214c43481fd10ce068a0fec9fb14b1047600285bb26720d64002800d0b7604745329339083e09540fe8903052a2a645548a8d15023e0c4fd429594ae0a5447388e510d21e948af8a6b13f629c214ac2fd14b107f60fe8a9915522a3455389fb10d623347f78619154907f649180b902fa236c46c88d310a6226c4348fb305420ab414a81a3110207f44fd905314fd0ab64918495293e13cc33f877b2086123415689fb149a0fbc51f42ad95122a144a08a868543234c7d988db10a6248c1508295057e1b1417383f1145d0a8624a84f30cfe1a7c5129042852b258c150877a84ab001400685bb023a299420f879904aa298c52b829511b6234c4298fb3055a258c4b5888114a6262452a42bf92c61e0482188810e3a07f2156d49f14ba255c83542558f3216ec532841f134e09544b1897f054323a447288530f4a068c14a8a73150226245534295817249620d1ca691512262453b411d800a4ce42dd82ed0b76062414a811d001a248c002841f03462a645548a8d146e15fc4fd85cd1dea21947d9885f0efe06ac2b041a3801a068c08e41fd94d6262453c417d8ebe26d4658411d852a001499c85bb001a107c5478a75023a0bb454d411d95561bf4556954f13f502e6330866714dd020e3808a568103138405c8a38801b001400685bb267252dc040818900a9020600685bb0f1e1e4400293390b5a16acb1382a1023a4dcc217807d010211cc697913305e634ec24b8ec3010607f41f1833d25ba35346a782c50a1635148f8853681070f941e484b501062b5a08ec005001a16ec3c8878f0b5a16ac99c94b702fa1c9ca2e93f520ee0cc448288e3076e0fa43248299055a0aa48d5807b00f2359408e92c6855b5174902909f05e6482a0bec78902fa17fc8d742a1920a05320bec7570f0e4bba006c5bb06be003202dcbbd214d00360be8005267216ec006805b0f36362456e890306b2113a12ad339092a4dccaa6814082fb16ec0c48005267216ec006805b05da2b743cd8903057e113a01fc6992bad003602d80050e561e642dd93391fae1b6456e82951b1200340fe83e3029a4ce42dd841f0b5a4dcc217807d01021144697814105e605f42858d4d0a6e09545768557007e198457a8ac30a6245ca0fed37328ad003699c8fd70db236243cc841f07ca00340a681fd01074dfc9b9842f00fa020c239831b054100361f291390e221d64006425592f62c4a0fecaf916262b1458188bd04a9016e2dd805b000a4ce44818759034e16b42b181fd26e610bc03e80811a5e44cc17984b52782515c20583e3094107f6002805b0ac616ec2d685ab2672240c3ac87990d46069c0c584130ce2098c9e0865d22821acc35c850d06e646ac03e807b00f210bc89f802d25be088c0fe8f051bba0ab49e1829d249615cc0a983031b7e36c4232872f0fc218a2156c2630ce20ecc156860326560c0c6d78dbf1b62119439787e121ad0dce02d80050826098c2dd85ad0eb219c432e86b92672240c0d393c1228214343598273031606342b185ab0f321a8c666810d05520efc1da83d70766180c4db86f71bba2574389820d197e10a404281550af20dcc7828609029218442e6851e8c2331d44ec8c728c1337742868d970f9619347794579860636bc6df8465046e1932209c5bb0b5a191c9bf85bb2672240c3cc81a722820bb420945638b764ce44818799034e48ec2b192d9219615d403c8d2f226644fc20945658b9a3132250c5651a8d053609b81390056128202dc14d000a16ec99c875900b631b463a879b17de1a0c7eb8c55114e2ee438887230e160ca4918405b800a05342dd87592672107c6368c49185631d43cd86831fae315438e85cd0a561dec47488e710a621a44c4920318762ee424a84f509e64ca4324869f227e2ce488d8e9300b50f9e1f389d68ad7333c2e08cc4829b05343cd43598e524a0a179c11b22ca4a0c0a9414d86b200142dd93391fae05346378beb09f231441f885cd1f8505362dd93391fae053420f856b0b761d6499c81a70b5616b49b9842f00fa11cc3848141226653fc84d83e305e515ae3308c2d189658dc5f891fb1426236c5b88853131230f424a9480829b16ec3ac814c8ac7)) (q (ReplayFast.packedGroup 6 0x3400285b301aa02e40bec055080e1b5a05cc7270ea2127c6c487910f1e02e45648ad715b2236c46c88d30cc21bec44d889f112242047f286e107561a541f585ed0d0207640be8717063a14d445c40d58e4e0fec198879126221e3c9fa83bf0172236446988912102061c04d89050a52169c24180d4830f2b5c56c8ad50df607620c0c8910cc21c04340943d13e64a44a5686190452011c2c381a30d5902e63b185f51961029e00285b3034e064c0068005014e1c9c2d981a707f60cc498893bd28ba41dc82d9141104e48ec08d802f0122134480e8c3b16de17140628e651ba6066469f40a7801a001405380b903b61e44a2e81810a5a27c40c3889711a642047f2926f0b4608fc34a9421266e10c41f5966f17da23045f541db81721e440ed423f96c23f245f041dba8ba06040c388d321023f9490f8b651f922f920c3c23f09f247920c0cbe3188e31145b183ed0df656aa05cc7910302171493787a711ba4fd41df80b92412311a0c0c72707f61e44988833101ab30e46178c37186a1bec4f888c503b102e638093ff23a61e9c46e91b52b5e2ed489f8b34814f1e3c006c0050b66029c62f80d5014e003405c80050b6606046388c4915b61c54296809b0f36051c39488bb0dae100c1948bef0de60fac5b786e32c5e30ec1df91752186017c8738ee929f5035600285b301aa029c62f40d5814e003405c80050b66061c06a826d04aa239483081da84ab30ec56d85c304aa41fa136c0d50e422b6c04d942702a20ca41ce870b070e582ca6e41db989254fc61d4187830202e4053814715b50606053800d01ab171c06a88e520c2474c62440d58b8e5962053c00d017200142d980a701aa060446f8187055a1d8c4698fb318ba1c540ed82be84ab0fac36b41dbaaea30ca0c3c0050b6600340538181017203540c381da8477053c11d41db8b6609520c3cc5d1866173c20b83d10d2644fc5d84181800a02e400680a701aa16cc141818103b6061c38a826d117e45ec1e58be284db2f8461788e10dae100c5b041db9b1222fc5664187987259cc5f64181850606040a3818711ca1e948da9209158244fc4f641878e2a58b456641818506051c56c40d5814e003405c80050b661e6c0c08c5d030e0ab490488d31f660afc47a925b0886111434b90fb0cde122cacb81db01a203543948eb10292053c1848085005e511c12393d283b7281c5c9418784aa069c0ed4181814e02e43cd800d000a16cc0c088e50f4a46d40c386fb24120efc1e5826d17460f2415286c7236d09b63d2968f0d2e41a44f88b2c830f0604474889b05061e6c92d8431088a43ec1628ad90136034c1978c652ae2085415086d683031e6c22290fb030209c4141925b0886111434b90fb0cde122c39481871d62034406a8149029e0c240179447127e4f4a0c3c18721c241aa0c0c4450d2e19bc245875b0cba09b4137802f0302076a138c09b284e034c19787290dae22ec0a8886100be09c4a7c42c5888a1a5c337848b0eb6197456c826d04de060401742838b8e10ac83d9654834703dc800411dab5e46d4b478bd3227e2d12053c00d017200142d98799023a068c0538283057f2f9c5698c4111c20b9c5b342838f32047405385c30f320a0c5f58ad7188a30dc470942716d50a0e14182bf0dae100c5f48c4311c22da215fc09b0dae05441ce870b06520fac3da861708310a0e330828315922b3c469966f0a5a42042d3877915aa1904775829525e9029e12a80a7028e2b5a053c0a7028e0a0c4ad829515a9029e2fa814711ba1f7c46c88690e56154c56787010a5a2b5414a8ac10252480c053854a852b234c7d988db1136539414a41a3800a16cc05c800d0f3204740d182bf055a0b145858c15194e23845ca82e788061b5a162c90d07d61b5c56942bfa12613e43d486ea834700142d980b9001a1e6408e81a304ab051c56941a38eb600142d980b9001a1e6408e87212126068c1df83d307a22cd45da8ad706561fd4a3d81851bfd068e3d490a7028e2c4208ec11d0346171c12a8c15194e0fc457f87010c7218fc9f542558d0619845f38c410e024faa0d1c25518b60ab40d1890d0e0218ba156c3cb17cd09567f9873d17d5047612a85c70b9e04741e886931762310462d918f0e020fac0958c58823b30cc1568c5b023a591462c8b6707e604aa156cc5b0bea236c469889b1f661c2c30b8c59052b41ac45983eb0759095614a825507a22ec439e8bb4852b069c39087f5052a09541df93bd1bfe02446a6923b25d212b214ac7210fea14f419587110eb6069c12a83bf277a545c6ff89c901221924a8e8d4d0bfa4be212ac25518b617d44698fb3288909563d4873d0dd5068e330868327d62f9a006cc75017200142d9800d18c231cc0d1829511a6420412a8add055a30f424188bb0a52169a156c79b21f6034c2c242a180be53ea12acc7303460a5446990810f36069c9378c3d0326076e34b90fb0cde1d6c86189cb24aa24c44a385f90d950766abf89f282fb186494888c1287a1ab407b8836801b02e400285b318c21e646378661001a234c0be8add1896026c0a38151073a2fc493a83eb2cdd05f63cc8c6f0cc2003446e87df11a6420446c886911b6227c3958553093e49bc61e87e1189614b43809405138231a431e817d043a2eec09492030342152c22e81d903b621f430a861d0d59) (q (ReplayFast.packedGroup 6 0x1c9c1fd85308017002c88395248a6f012c0268dfd12a6254229ac5a11f1914c619890d08a4727f430c8a008a3f0144025804d1d52136c6db450f89ea262a285c6752a0113ce3b2954489c3372c0d881ad1b69132e2e785c519a50f8691f91a2855b1c4419786f684cf0df413383e30bba17842ec83d3009a0144a5f82551409099e3c8878f279e0df43ac8c7118da2ee44dd8bef189251745b782ad092a3f2c7e6869b216214a42a08c5502ee0fac38c857f04ce346426583e0855b30ec1568c2b277e3154268d36918cd0ab661d945d17de1d4c23e82ac89970d7c906437d867a0df4531448d8d221e0a1bec33d091a0df225cc4d301c226fa1bec33d14850d5e2528356815f0df405793d489231244011835f016a522a25ac23504721aba258ca6514b616a452444ad89965632239d1a3236e11cc3a19264894f118492444a19c5a4c5c55085c515050d561aa92ae893311dc88b4497a2ba521a246c3c5149112261a18a42890f19c43f6444f849a3412222c9591b79110e44f81808857026c521442987665072211c3670aed10664848e650a8e3e5a209c3ef14c90f9e2ca912a879f013487f434fa1561c2430592b929a20d3c1e743dd8df61c54a9843d3818617aa02cc71700b10b9e35c865c8027026c009832929f500163b985d900090b8e17382e316290ede4918a9b0e322aaa1d6c1f916990eae1fc924286e71c5cae9435f84ca52521acc4b909621972193c5c50b8e327216cc2d9238d0c2633483dc8603588c27a42fdaa660c04897411d94ca296c08e8a56834729940d18a5a85b30b642b28c6085c70b8c2b542ef8bb2030a173c2e305ce2c0a175c5cd187d0b9e2e685bf16150b8e2e385cd19710b662e385c118ad03564a280d483eb0bac0fa82eb105616fc2e38ae6858b19c480542bfa78213a485c42ad8cc62dbc6338c3b17de095c30c9383115651da152c3f316cd09c62e382711f6909f61f98b5e84e31e9c475964084df1c846ff87f4849f0cfc46c40c3800a1e34058c0050f2e093c00285b514b6093c06180050b7216d404d80b1002605442ba87950ede1c4466840b181360ca43ca814707f20f648cc937f228a31041898c2318ba2cc41e68c4d0afe02c2127c0050f1a00143cb826f049e09c452f80050b72093c5298683000a16d4061824f08fe198c8908a590dae0b9c1f58a3d1492095c4518a5c84f318645f44271849e2992137c24f018600142dc85b50ee629940a39419147a1a44300424f800a1e34061809b0e2200142dc824f00261dbc3ca879704e1093e12780c3000a16e43cb8c2d184e52bc0a38c20849f00143cb826f0186093c009809b0e2200142dc876f04e3054415f426f8f2a0012127c005018609bc3ca879701360f644e2821101360f649ec9435110621a44488271110a201c4e281f9028e40bc5978c51049e19ac055859904f909c613894111da60e3409289e484e331aca578c7284df030c002809b07b24f643cb847f18962e2c8908147187d030e002878d0185083e38a8a608187030c3cb80048297416c9de94168187001406185b50325030e00285b90b6a030c532879514a628a452f8a5b14ae298434185c7041d030e00285b90b6a030c3ca8c2d18462b2c6138c1f18521a0c0fe40c3800a16e42da814b0ed61dbc2ee87950ee609bc5698c5b18823174138913f17624b640948279189a0a9461980c30b9e39a213cc5cd04f109c69de8b3101560ab462e8c4115a64dfc16c8c4d04e20afe668857484e348ec4f2836b128e3f1a137c7730ede1dac137847f04e22b5c56c8acf0d0610cc8908acd15a20a96668875509ea404c92a919905a61222138c3a50b8e16943d388eb214e47ac15095a7173909be9de827115ae2b3c13791c719a215d415282ada0b6505a152d23b13ca0dac2f9427188fe171c2d287a711d647ac15082e304e2485c29d9416854350645b54271ac820b8c1f587290e1d09be34190a520b9052e00285b90b6a1dac3b785dd0ee631849de8795029611fc625943518e62214441941910d222445b894fd0d0e315c25392170da237fc04b95bc84db025c9c4425d8b5a416c24e425590ea0bbc243423f8a2e148c3948449250507d641589d283b726446fe41878f024afc51a85cf14fd035662b85cb1879034e07f913281734ccc30640058bba001202fc5c7001b170c5784005800a003402f85b314b5017e0068a6300be003400285b301a6035405c417d8e2e097206ad3b70325034e02f800d287202e63c78a6114ae57b452a8a5d0cc226d438b8a1711b6226c44f825c80bf0034531800d000a16cc06a8a570a5a061c0be879b03b614b40be80b92a72296422290fb1452034c45d86d702a2341c6ff94f900be07d43da417d8f32068c380817d0b8e297c52e8a290256509c4ab4187801a03540c38a5683b7298452a85c32329068e52f946714a9061ea9c8a5902fa171c0a38a2882fb462438d8a5c823b54e452c40d5801a299205cc5c72a86465452840a78b86596c877400d800a16cc00680a70172317c3c782ad11be1d8c4698fe501aa05f456940d597ce3f24a2e8b668173029c00285b318be029c00680050b661c9c1fd83310f221e3c46f811d11b2224462e8c5b03b23162053c00d000a16cc05380b901aa05f456d40d595b6026c200814721522414a2e93f5024627842a140b9814e) (ReplayFast.packedGroup 6 0x4afc8358aa28c1b23944128a49116a290a305c4b11451182627180b7016a17cc532809b0c060bf64f796091fea0bf2301c5ff0c030f6c0c945ff8b724b022fcd5950ee917762ee8ba90be714dc25f45dd985a1a0c33d85dd07b6098c3ca922f205e307c6118c2903fa2b2a2eec5dd14a60f0c5ef45dd985a17743ca8c288bbb0cec341871514a62f7c04d831f2b162b2a275c4eb0b1e1aac9f145bb98b6171c56b45ad80a616922d3d3b121c22b722d2c72923ad16861ed93a48b0b16541e941a38346298a2b9c8992ced15aea378ec901de359a0a9c1cf02360cc47e7949305d2054c03c96a48acb11842328f928ab316542aac1710e7d15164b085378bba17842ec83d2855b22348f24117822e451a005c00b05591246005849087a7002c1e94005801600121afc00b06bd09be005826e8163002c05840c38016030a177c00b05dd13de00584f68a6b002c7f545318016517a293c00b2765149600593f08a47002c8244521801643b228fc00b1e51143e005938a89c3002c86044b58016252a257c00b1795111600593488887002c4c1400980160022206c00b2ce110060058f1a87ff002c74443d98016456a135c00b04d50f3e0058f14865f002ca0d4317801626c20c1c00b03050c2e0058eec8607002c76c42e9801622a210bc00b0a4107b600588d4832f002c292413380160cba042c00b197d01d6005931280df002c730406d80163962035c00b081901a60058e0080a7002c6ff40518016377a027c00b1b1901360058d8a8097002c6a940418016348a017c00b005d00f6005808480430eec4ca401f8df619843af88d91122236c44f889b0bda1a0430c89f325221c5ca1e94ad003e12d4356816908f64ea445287f9056607b410b401f8d02186403a928b0d59007600b8adb002e0074a2e8ab928721c9c98883eb1592095c3c78ad90df6449200ecacd002f51743c6809b276e2dfc19d8c3b186a261c5b0801717c20f2c3c78c390df659dc46d88d9088630ba00bc09b028e4fd4a5a8177077e2cac17a904f2bba185c3858c388017002c3c68017032e266200bc01d0096014400b850e803b007c4e1813320a623a442b804b00a2013400b85c9088a23e404d8711001613d40cb8795007a00741ec8f97274a156432f8984803f012c028801709ea065c010806b00d201b4037893d00a6002c00b802100a2012c3ca8933003a3e5c2bf891e803b065c6f2400b8096014400b84f5032e008447c806b00d201b4037804f0016022c492891b127624f482988e50f4a56bc380891e801723e40cb80210096014400b84f5008201a4036806f003e007449289f9013600f436c8401001618c4291918f06320c0c6f6401f91f200840258051002e13d4174891a803b013c0cb81770042005c028801f003a012c185892b086e13cc18b8f910a0224542d98190862f005c028804b0a3e155c29a430b85d223e2027c04111f20084497809b032e013c0454303808221da0cbc051009a15d401081970606246c00b8051009617642794303802e0c2a174c04f0135005e00b82e881774a149874017802e17a4a00401785d20c0c02088f900d601a4036806f01361c4418b80170ad60ecc05d8527274a0ffc04540bb8bba007447c806900a2012ca9980bb0ae50c5e02088f900d201bc0c48055079e4efc29c85d71f96149a181c06b00d2521200cc68500310ba60108910826701044d6402180420ba41858051034e01a400e82fd017621442f485a480430ba4028804b034e007c00e802127760642010c01d11f201a402881a705d20bf405d8ed10616012c9c8804d026615d4020802100de0c5c4fe8a090b8e27d4a4489f912be214421789eb07e617a418192bb09c215142da812b14090c5e02882e9061604cc02683170bbe547c7ca855d1d650c5e0998051009601341818e7d0aaa155c0d88db685d301ac034801f003a12bc05d82e9062e169a174c051009a04cc2ba82e90a62007400f81a7031d12be0d3801d003e06440d3806b00d216cc0f4804d009637c2099c1a700d2014400e813305fa15940998537277e12bc174c1a705d112be0d381330a6e15942d993bf00de01ac2ce87950b0a23e400f801d031e4394294848f00d201b42d09363083e19d426695fd095e44fc4f189cf254225b2257c06b034e21440348051009639940f484ae8b4315f4025804d234d16160208051143e27f457689df142a10dc7cd45658a6e01ac03794bf0f1e167229bc1a721e504ce099831780d601a49a6413380d6007c09988f9003a013402580690176176495d42e980a6279c2e58a08808301043c885650eba23e4035806900a201340f485e70aea022a020c8f90082007400f81910f2215943ae85a080830144026831700821e442b2875d11f2022c48840418b0a012c0268df10b5a0ba402044af91f2007c00e81a7031e0144025804d088a254429b81a9033612ba2d3c1330b4901060348051003a01342d980bb10a2169437280408b4b23e400f801d034e063c025804d1aae193c6a6819907664a922d0c08b032f23e404d801f003a051c1ad81968b0b1e444e14579835a37222b9c85110111006200803c8ad701ac034801f003a012c026806d00de064471a80168acb1e5c4dd456388c2438a1ffc5e3079d0ea638a83a8809f013c0268727080e5712005c3ff0015150e8b888e88a63)))) (q (q (ReplayFast.packedGroup 6 0x1f5c2f28d1682af055c0ac8cf682af0de4688923b06de34346728171083a12bc2218d1308e20dc468f81b303ba1f943f4884510360abc67e815702bd0dc60b884bf06e21672221c171095e10741b78d0d06f2344491d8ce50066346c22c84bf212a110c3958049256e345225fc1a723f1110e25780610886426422f8d20895f03d40798d171a1208f42574459a476339401980610ada347c68a81b30092114c84c80f50bae345a20ed23b06de0a3c1bc837719ca026c0cc8d1b19ba046c98c885901221fbc2b483bd255a4f0c9bf802f0cb6130420e444388f2445c2ce80e306e31cac84a415f8bfa34820aeccd9045608e41188d031a4233f41bb837f125105662ed8d1a82af17bc2f685530ada345422c843c80c708a41168d0908863482030c5f10bda01840318cf702be05940ac815680c701842f885ed00c634640b1815d02d2055e6728ced1a1a0dbc68182190ff61fcc25f8fe880c701842f885ed00c633b40ab815b19ca34341b88d0304321fec3f985f125b612fe40684be86e3018c676815b1a1a055c6728cd906e21ef225fc33b040233f2031c1c30236018c030815519b217c42f785ed252e1fbc80c85530ad234548eb843d109a1ff410c8d0306de34347f4816119c90c6e951831a8957130c52f43d981362eb4b4c8ace869f0ebc531923d07b229842558a6509560ebc35181a30a3a295c52a923d0cc612fc267915f20a6185c46d8a5910a62c2420f87590e4214e42ca834e8a3b295c1d78a55247a23a44728853113641843d2915f0b42147429c87210eb2198c584841f0b2a4a0c1a784310c2e224c55245a1aa7e2a7a28ec8e50f4a295c1d78a55247a457c28e8a988ad7173c2e58a9a8a3b47f455244cf8cc627448af44cdabb65ada255c4ab0f1e298225fc3af14c512ae1d7923d14c60f669ee8a5c875f078c38683ae87631e5453043af8ee648f452a87950f1a1d5453283af0b8617242e78a5b14b228a41ff853925010ebe5308a650cc646fc474889f25a65752058c5d701610d663c68a6486931504017432787da120c2e291df0dba1b3c36a86df07610c969e683d886230634004430394aa10dc52e40b18bbe02c2063c0c714c90bf605885ea841b14dc72841dba5b238fa0e6c1db039907ee188940a83b7076c1ed81e38a6e4b020edc78d189615143ca86a314ae026c339870d030e04f46238b2d159e2d8c62187150cca0fcc192418786620fdc9de93f700fe228497f838122ca0e0a09ec3af165903362458a0c816f1be47b340b5831a0212059c21f00ef369c0dd95f680b316e496083270be61e5424f84bf0e9e19ec3aa83db016a02cc05b8077032656849c38123019a0f4c3b6857d080210ac5248a5b14c207ec02c8a5c819b14740668795016619ec3aa870d0279033624f84bf05fa02d405b83db077e097c066413d8d460d6495540b787b617cc06340b3816a0f6c2f980c7016602d41ed83bf093e0bf430586530e5202dc2f1851d05ad033651e8a5514924e3452d40b78b7219ec266876d016e56d2059c653064e16e43ca86a30cf602cc1e984cd0eda0a749c28fba818f026c0c940b38a3a02d41ed83bf064e17cc3ca849f097e0bf435180770326112c04d8d610b4228f43868ee5097616e433d8653099e0f6c0c984030d461e5404d81a70caa127c13987550e1a40442b582a90bfa083410b8155028a075489e924d021e2974307813d0faa1f4c3db87e50166077c6b340b5891e16e42d88541279e19ec35187950eda1bd41af849f05fa267405a8393005e021c19383490606034c26785f325b2253cab184bf0d42404415882a90bfa083410b8155019a0fac16f8187018e03966f88a28818f039476d8d931b4e35a46e192bb09be08dc06389171d19061e072813b233e3c140c38edb1b26369c6e184df01961f0c4c39238830f1a0c1398a29030e264447587e3037a3d140f18f32819b0f6c1df827303b6467c06689a714523b84792899103c63cf2066cedb1b26369c6b48dc3116e137c11b81bb0199076e0ed8edb1b26369c6e188b727a2137c57585dc83b7269c0ed8a288693123c2dc85b12ac61e5433d88c72cc60f4c14e8471270a18c420a43278b7217cc3ca867b064e123c2fc85b12ac60f6c2f4940926621bd43778541118e063c05b81c703ca0bc2193c5b925820f6c2f984ab077e1e5424f84bf05fa0c9c2ff83bf0136180438a868306922b24a978be286931c541a485a9159d180604d8ba30b522b022ffc09b17621c543418be715a616de18f958a864f026c5db8c5d0bba0c9c2db45dd95b20fc45f645b7ac822394412936517d90c9e1938aee89570f6c1df85f30f2a127c25f82fd09560fac2db9641257e2a742e18a7e8b6f0fac3068a3d0806182a255c5f30f2a127c17e85e70b6e35842508729117605440f281e7095516de2f3876d07b616e42f98795093e12fc34186a31eee269c2db83db11da28f43b68617248a1b4c4b58a5d11d2404444d88b3042a45341c045b7a2aa41041068534816b02d414e802f27a61a822d0cfdf149112fe53284bf0be6026a25fc2fd0b42180c2db84bf0f2a4efc5e78bf115ba30f46348bbb189631cc62b80d50ea60c7c2bf85dc8b431c342d045dd8a5617b438f915085fb17743aa92530f2a17cc27180b7016a17fc1df83db0c12184417e86008c23026c51e88ed0c1a) (ReplayFast.packedGroup 6 0x47a49688d150aa60172033c00319da001c0338cf680cb00dc68980a301f246ac68d405da2da4ce4269849f0f9e53540328d210bfa1d2402e40a3800e33dc68b800319da33840d480db19ca0444051808919ba346c68b80371a26000c67684c126723454052855d1a3d036e03593031a3102962f785ed09f501ae035800719ed028e07580371a26000c676804500c217c42f7879f01461f5426984d9027e34542a9916c814717c42f787c080d7075c03540378bde00dc0368d1908ba039c2128ce5093e346c0518d17094a33747c780c2814701b4047cd1b010f177c061405d9a1a017467e406d8bb2346a033c1ad1a3d018e96b802d29b900de01b845b1a2e11741b88d18806f01b468c80372606339201bc0371086018c67b806710721f4c00192f319d9019e0018ced008a01840d481ab19c234441698d0901e6019c11a82291a1a0da4681406d80c601ae2be80c31a35018e42087fd00da01ac0318d190a8e4ee4672406390821ff4036883d0f72210c41c8037000633b402280610be217bc2f28d17010e038c08380fb0202019c6848ce119ba018c11a822f25fa02246818d0d19fa09cc3ce835502223392043c5e51a2e05ec42087fd00da20e44228037000633b40438d15212e347a043c8431082000c676804500c217b42358f1d044a019c07b8d091c32090c68181eb19f901b62f6845d08b6117c2298d191a2e348468a817b0212126449f8d0319e233f2035c8430fa220ec42d8839108a00dc0018ced008a17c42f785ed27723394088812d025e1e7419d8087013601ac66e8089014a028c670855109a610ec68a80db0a12345a035d3b910861f440018ced19ca04b401b8045025e0cec04d806119b24d0c9b68ce11ff205e4686834519fa0a4c684823501d2019a003c5e11a35000e03080031a06023c0b7836b1a22001c68980ed19ca01b4112822d04523484684806b020e03f40818cf719c233740cc81af0586417a036c0ed19ca00cc0038d13011e05bc0018d03008e055c68c80610be217bc2f682190ffe1fe43fe884f00da09140828d090226345c23092490f5a337407180f501d6119c67b8ce11a2a072465684d30875044e237810b00350416047806d048a17c42f680031a0608643fc87e501da339401980071a260dac688804702ae346403093a91a2e11bc64c801b19ee041407f8cdd19c206bc83c406d8be217b40018d0304321fec3f980071a26023c0b781571a3233f40ff8273022611842328d171a4201b41268d09202a09d466e41138be217b40018d0304321fec3f98cfd03fe023c1b380ed06c61ffc44e87fd19ca00cc0038d1302de011c03087ad01c6143c69086270c4a1cac17d94f51a1103b604780031a0617c42f681131fd248dc19d8cfd044e1fc2003c00724763392003c1571a321174047836b1a22000c68185f10bda001c42087fd0432086c11482b105863424b538ce0811f000c68181571a3217c42f68d0d045608643fd883b247633940478d1301cf1174003408f9a1a000c681822b0be217b410c87fb02ae34643ff889d0092348491d8ce50fe601742fe8cfc80bb17c41a28200809317b4397823908ca189a001c36f1a1a055c68c80610bda000c690872f04721194313889d10420e5a003c5ef0a8e109a001c36f1a1a0dfc1bb8cd90be2000c08f837f06ee3364374808f01da0174684800304820dbc68681571a320184024845701ce345c07b80071a2617f41ae8cfd1fd200d467283450e59039e23b8c9919ee03cc0038d1328b212dc68d408f80ba3424001824106de34340ab8d1900c217bc2f685530ade34540248457087a2134422881f200a0cec7f48ce5006641c49d48cf71a2e11dc64c405d81ce053c0a8814900da345c08c856f0a76345402e80eb01e233840478cdc8233039c001836f1a1a0dfc1bb8cd90be2169408c86f681cf000c1b78d0d06fe0ddc66c85f101ce047e37b91d7023317ec7f48cfd19ca0d1410087f310320aba073c37f06ee336437480e700ba03b64c98d1481cf0dfc66c80e71a2e03d40758cf719c207248cd40e781c6090423b8c99093233dc0a280ed01ce337467082cf25e101760ab8d1908ae0124001836f1a1a01842f880071a2617f41ae8cfd1fd200d467287ab068a39da003c1571a32115c02480610bde17b401b8a2700ce20744278843087a109c2bf8547072a5acc672400384820dbc686837f06f20ddc66c805d02ba08c411a86e9023e33f468481ef0bfa046468980031162057c68a88d1051205ac2fb806d02b201f43168315000e0b2427b88490cba10348884003823e1ba40ab8d1900c233642f785710292347c68a806d1a2e000c2a38d1b19ca493c061415f850a0c5c20d41598bde01b46e0803d1a2e338408184d919ba129442e415782e248ec0ab81591a060dbc686828f02ba08e411882350dd2348467e8d0908f2445c95781ef060a17dc9fc415982ae33641158227045a05646868cfd1a421ca42b4836712510566115822d1a1a1d246904157a476339401980610be217b40ab8d03008e08643fc815919ee057c0ee8ce101ce1e8c1b88d1708b611546898ff51a290dc62eb8d1a83bb4c9c0afc5f10bda055c68182190ffe213c2f7855302a215b468f8d150fae10fc68b84d309be034c67041598be217b40ab8d0304321ffc42785ef2662154c2b68d1f1a2a)) (q (ReplayFast.packedGroup 6 0x93a0f5cf7910065ac479241df83a22b642bf8ace8393026c7a28e471e8237bc6bc8f431e2e072426d816308c232a4a2e8f3b0c6206ec15e8f47157e2af43118cee839304e479c415fa0ee324448c413d82464392082c78f020904e6064927d067904163ca81390136502c03781e92826018403a81c9021203ec07181d70bce17843cc92fb02be10bc08284491f9a112a082c09b05e613d47eb813d020a0cf4b4d8255183e329463f8af50357173c731413d8e12026c97d8723066202d4ab583871baa088465480c92d3606ac60f813d19cd057e384809b19fe1c8ca09819306620964391809b03263f3c29483310e561f8467f805d02be49f4654929d0ae213d49d684f303be501c9f1858f046a0774148902083bf310460f8bbf057232120afc09b03ae057a0eec16902c239aa0afc3e902be0324a0c81ab027a3c820e4c7230212026c67f87090cea45742f09501277a14920aec6f5084501be04d8061074601bc0ae81e90212504c03a81c901364ef408283b519fe504c2f08795254e0fa402793252309072604d815d00de01841d1809b277a01843a092450f2a4cfca5983e8835f3a847bb81b71bf50576037809b00c20e8c08283b3076a502c391941300ea1d043ca81ed2b1e0fa447186770b7904163ca83e280df4b6c04d8cff00c20e8c39581e90212504c03a940b00de0dac1b2810503264dcca7185e1102a1d1c3ca92a7031e112c19e9235230a0572082c09b281601841d1941300ea07a43a28109020a17843ca927d01921e4a082d41901f60424037836b25b6026c3cc87232826075c2f087470f2a49f497d80c9035e041493281aa820b112c27a8104835f4904a1d84491b1e041612a810519c6322a037c09b035e3f1c67f88150bc201bc69541af8e82026c9b9941325b61d1467f87990e46075c8ae81af031e0f043a385e10f2a48d42178793035506be33b8ccc83572c8cb4d8cb317922cfc1fe8c1e8353064c2a880971d8105ae1bc8fc681d33c44042819b1ba23afc15d8ec6810b38fc71d82bb1b5100069e1927d0202098c3ad8091267a4d0c46796ad038e072c0f4941302f617842f492fb295202140c8813f089654cc0fa8f451e6608d4708816b1f4e13cc7cd80e900010216103808521c9066673783431e8905be6378bbd0b75040e5de82e2810b063404285ab279d03c604b8df081cb51047118da1035a193a056c0f124e501760c992011f9d01263e683d4806b00d402482d3039100d601a8049831a062c95693cf005d00d60c48e9d015a00d47108049272635540cf8a29035e5aa46f84049815a00d40c48e9d19e60174740940b020e05e40d781dd1aaa0a6caa9934b05961ae4024405d806a06240eb87a101c900d605683bb031a3a7467993b91d0205bc0ee8d552726040c14d9553059600d4024c10300ba0c6201ac9771d0e00d49c98cf3020636ec0ac86a31e6e012435a8eaf266a3ae4981901d04663acc16d8eaa82df4ee40c480e4815b3a440b781a9035602b20b7ce911b7606640d4816f035d06660cc818b026d06667488dbb031a062c00481df27723a041b6930b0331077e0c6818b00121bbc679811283533a74748818903ba35540b58e8103521e846dd818d031633cc0ef8d2f00f23ffc09c87f50e220664991930a83330db40cc8e9483bf1e8474883bb031a062c33e82a7101a3a5498581df033309cc19d81990011077e96c87a082d74ee40b58e208393062474e8cf324aa35540e481dd833e067471093b91d01072674e8e91031233cc92a8d5504ee49f451d41af9d2a3a7471089e5091106ae74e82771aaa4db40c48a29262a37c20d4ce911d3a02b413b8d5526d601e49b68e8121961e82056ce9d1b763a441d2818d015a3a040d48a3b25d21e82056c0e927724cec7108d55033e0224aa580ad1d161eec41883d506760d1c9578e868353063474e8e9503524ee499d8e2113ca35541a1819f148506a67408a3b1d3a1e840ce8d55268a4daa0ccc37b200a3a2c40e8813144505be1fb8369147a0aec745416b9d2236ec074815900663a7408096ad267a3a540b08343046a5a7c9848451088a3acc230845d1d5e12ec752415fa8260fa4064969b20b610ba0aecf631d3a3d4c7ac969b081d05660228dea82af176c177413f804600a4394823a816302c42d8413382a249d404d412f825e04cc2e385cd168104ce5a385c1168504be55b8ab50b7e2aca096c2dd2601047e1358a5482330e8c84f8245054d044e3889323051d037e06f86971fa503be07780e926ad03be6f180ef1a71042e3a98886820b166462840f98f1a099a07bc21f101103ce67f958c81db09ac16b400987ae0022024c10b009103ae3bb85a681cf026c4ad40db88ae1592052c1cf2261021e2eb808681470cd4014811b104d023e0b486a680f733fc4b84071851a4e9a036c26b09c101ae099800b28f6014a033c6ed0de615da032c0fb0392489a030c07b2d3d01761218e8704e608f474582491d2a0a5c74e834104963ae403f8091219638840b0805d1d5e092c9a78d5a80bb118c51080eb01ea36ec74081c525e1012635d80c10966248201bc10100e1001e6998d2d08ca08e44478048800701b404785ed1346345c0038cf701ea01ac68c80371a26000c67680610bde019466e80671a3e036c67281110332077c3f287e70fd621143e987f31096) (q (ReplayFast.packedGroup 6 0x4a407381a5041a068405481d703c21f9444585d109a645040028da919d20b044e340cb80322b3c0218adb15961c04047912d11a63ecc46d889f113601a45698add15b21c54560866714524b6409480e7041a0f8c1f48969056a19dc5068ad715aa2b340be908e811f51740348ad315822b3c0218adb0e0200645658ab90a6e1e443c7912d279e2b5c46d889f011e56047e683eb159a26e4b3d80b5076641b4557408f80322b3c0218adb15961c0489688d915b21d345688177054614ac38c8d2d067d01a600c8acb00862b6c567915f00322b2c23f965d159d010e0348545159e28a402180690f2a2b6437e808f19022b4c2968869158204a42a5857d0196178406140cb808601a4640870d0ce600648ec814a80df05e403740698086064c38687550b6a14e49b980692145023e00c8acb159e023c569852d110650c2047c70d00861d542da853921464f3c034c09f0801010e00c8acb159e28a43aa8ad10f2a2b6438c80430f1a16d456e879715ae19cc38692c12bca2014473904520a62b3424a912900d2150434f84ac80d30efc55c85a72b720f6c5574043959e1e5456c8ad100322b2c56980431f6a220c023c8691122578a021c78d05b100660238adb00862b74567879115ae19843c78ad90e021c9c00c93f506620fec1df8ad50ec2236444881d88033010c56e804700d21e4456b878f15b22b3456a8ac915b6243c485888d003101a60218add00a31444a32848b24ee14dc9bc4043959e011c56d87010e9a010c569852d23062b4433a80cb0eb6023c566848b0a22033456a85ed0e36038c56b95af025623641f5889111720c7439481d915b21654384829500a201a4560865d077e28a4094832281c714dc7fd408fa8ce10cc04740cb95b61c048c18ad10a5a032c56688bf28ce10cc4b98ea315ae18ac56c40cb95922b6c380890b15aa17b438d80cb15ae1984ad78eeb11b62364560889f03022b642ca829481972b54288848b0cea2b6c34b963121f610c406586171126225c3d282ac81971ca43658b0f01fa1b9c37986070c0a090c23385971291023e56b879915b1011e567879515b216e43c6879715ba2b5c0218ad300b210cc5578acd0cca138c288894d198e10c456a94db25da21bc55c4043a77e010c02380751599010e9df8ad10eee2b3c56d870100861e640194075a77e01d2021d3bf15a22b3c02185c900ea2b32021cadb0eee1c04021408980662b42023cad10b921c7456786790f2a2b6415186fd0f2e2b5cad388e70e1a21cc44895910ac2504439882390abe28a2019cad90afe2b7456d8d2715a6154c02385c9159a01d4565912d09e2236430b886900661e6a03ac5b30cea42744a693cf085a112a023c04315ba1c742a98adb0f322b646938ad3008e2b3c4fd841f2cca2b2c15189e9006714ac2a48ed3083e121438880331581011e43288691f6623648bf404395ba2b6c56b82e12c2900ce0948a288063136c26b8df6803b17142e38c3c800f026c2f08007020a07a4a09806100ea01bca05801d1e8a4b6c07181d7013652c42f085e71f4e11840b48d9d1e6608d407d8e1109da1efc044810900c2504c05b92fb02723ddc15e81eb0195007604d85e10bce04140f4810901f6038c037940b003a4b6c08885530062396c7ba8f3b1bf63dc4792803302c2010c11a81c88063026ca05806f2826018403a81e901c603ec08481050bce178400e92db0222154c67f8159023645940b181dd011e06ec6f48e0d1a7a36a470582350062072402393ad1366259c6f0856f0e5e0d147f08e130bf6375a0e4c46109ca04a4984408f82c6077404d808f1bd2383469e8da91c1608d423080311582243c09487b0811f058c02181c91e5e36547ce823505fe00c404786a30c623e920e4c04303ba026c26d81c91ae6352c6cc82350066118486c84e510c6203c56041c989b6010c67f8031265e1f0c3e387c90f7e3b9c41988350ba2167c0c993bd1a5606441d28fc7076a0e0c0e48f311e6a129c98d8efd270e0a7c14441c9857a0fd20b1ce471e8237bc6bc8f431e2e136c23081bb02c60af49978cef0f863bf411b887b1e8e162c2fe940682b31ca491083848223026c8fc811102b2067e0dd81b91b75056604d8ac105465a04567411182b2396c7508f751e7637ec7b88e1d1e4a00cc08881b70aae118411a9136803b026c003810503d2504c030807500de502c04d85e10bce042407d806128264b6c97d813903d6007209cd2fb195246a41d9849b0eda1e5c3b888c708164e74217825f055218c499f401d803a391c6bc819f1e71007607181dd0f8a1a8c3cb81391a8a3c847af8df31ec608d40218562800f041404d81e9021203ec071941300c201d4037940b0bce17843c6879125b64bec0e481dd000e32a409c80b71e4236147af8df31ec6351411a804309b611841ab8863260a3d4a003d2db0136179c2f0941300c21e343c881c903ba4beca2e863103a2077c0f5801d027237cc0038f4e83d7134c22484f283bf3ccca668e111eee0af45b6401d8136179c2f08791282601843c692db039218c40e881dd003907466b98d991b3e4e04975401d877e007470580071ee10076018878d07d209cc1df879108d207ac0038de91c2608d435589ab2165001e018879101361e343bb8043000e06ec0e88ad9159e2b6ca9d81df003a543c29587190e9a) (ReplayFast.packedGroup 6 0x5c075945d003202a4af580fb96d6311412b83ed15fe297a054c0eb28ba00640548c7116de312437e801518be0d6c07c401587da095c62494691856014461d8327058e1aa400a40a981521c0437d8c46815303ac00c80fb28ba03fc496866102122eb46208905064e14a46178f7d01510426a2e80ff0d0e095c330810918ba0c9c49b8c3900a230a2084c6611426296c49689f1130256bc45688d911a6060434a8fb681ff2db45b38b630df658d439b8b5f00a22d8207dc66128ba5604851835b06fa0fac23d96450ae645ac46986df063e042c5a740eb97de2fac5f68be301d61beca2e8b5b0d0e09e43fb40eb97de1beca2e8b5b0d0e19844bc897505f20bdc5f4861901d62f9cad7929113e6236c2c485870566227c9f6843510c61ab2075cfcd277e2f842678bde8153014460f4017803602a402a878d14c6006c05480550f1e1e449db8a590606298452e88f711e6292400b8727081228f407d86612b9e21bc07586fb112e0be417b850322b21da43d29367200102a63938409080e006c29b958102a202a42f386d302ba582c41340a982a202a207dc791276e005ca8d86530e4e102485484070f1e006c29b8c6b2bda318c5b58beb0df6026c02a85ed120a56040a887670a7a14ec613913d0f66179c2ba40eb8df61984a8d867f080e186435688af115a40d444887a529724a54a569367042a0e34909842a8177198405d401b80360e3448c920b0f221e3c3c6872707f614dc3ab80eb01f60624b14945d20ee4cb44db864900fe3eea07dc3fb0e4e006c1c6920b12321e3429b80eb28ba03ec0a289b727ea03fc865894281ff1e3429b83fb00360e3407587910f1e2464393920b28ba03ec9fa821507ae026c531812714c103ee8fc807f23ed03ae48c920b028e4744ac0814f24764ef483b93f51a56057c4db8649242208f41548942802f295400b8c36803703ec1fd918f01d6006c2f487910a6e1e3c83b864926da4904a0992fb0e224ff207dc0eb00361e443c6878f28ba41dc9fa864900c2512ca1983e902be482c48c80370b7903ae1fd801b0f1e07940f381c301d61c9c19882f081d7006c0e1879107f61e3c38886bf27ea42a41a880fe80370fec084801b0f2214dc3c780eb034e36c4a2e80fb04c61c9c198891920ee26dc324812b240a08f48fc958123ed04ae0d392fb1b62046c1548091242200bcb14839281d700643c8878d01d6026c00d878f14c6298448c8215024f29744f98a5e8213006c90581cf024d037623c847707a5006e3c780eb28724b7c1fd853728ba03ec00d809b030a54b451e80dd06de53d415b401b8f1e0fec7d786550c921e44a2e83310e4e14dc97d801b2c520e4c05a401b81464b7c96e8191277a024441394f5258a006a07dc0eb27ea1e341f440eb81d603ec084812b28ba0fec8c787910a6e1e3c4148313145204dc69483531ad104dea06937f26d617ac6b2891d082a4b3a095c0fb0222482a084c0eb0212049ea2e9439228104461958fec821303ec19583fb0a6e4f447f683fb0e221e443c78faf073219247dd40fb87f651744db943701f5039e40480e7145103ee80d8351123103aea2e832b01d6546c07d93f481d70fec07581d52152051408490cb260d042638887910f1e03fe1cc8fba81f71c9c1a882992d1503ae9fa87910f1a0fec3c78185276e037448e853704da17ac0e7918f262a0c4c0c4875724161c9ca8d8905028e1ef41a892410a5210540bb8c6b01d635a488d83cd24f642ba075c3130956339c53740e7862612ac6d740e387125312065c30d0bd502a6051913c811f1d6c27480ff2112037a044c0c3214501a63da8399073600f2021d06b14b900ee344871524e21ccc21888cb1136184c10a907503e20c0c52c40378236070c01b93308067026c00ccacf00862b6c00c8acb00d22b4c3ac808f00762b2401980890f322b5c0548acd0f1e125456e8ba722be1a0c55786cd07d60d6c194839d253a2b542aa8294815300cc3cc8ad700862b6c00c8acb159e02a48db8617099d02a600c8acb08fa2b240218adb0cce2b3c380874d155e094c50188db292e2b52044c08f006602a43cc8088815300cc0348ad30eb200641f094fe81132b5c55c803b15922b3c0218adb0e0200645658aaf12e6280c46d88072b7228a2019c06915a61d64567804315b61c0400c835b15a20a8c019872728ba1e44a2d8ad706264bb40bb85371e6100ee0478711159e010c56d870100322b2c485913f14522abc4f6968f11b62364403889b10d200ec56c808915720944adc828128922b5c0fc822f0cda1f6c9ad84a915aa107c30b85ed0d1a049ca4c89c71fb50226388806915a644fc01d8711159e010c56d870106b60ba49478088807728a400c8acf00862b6c3808aaf2d1e236c40389ed00d22b4c565803b019a2ae201dc2512b720a0401d8ad6811f01a456980a90e12023c06580cd85d249fa065c709158201a45698759159e010c1be8a2907c604a41068723294d023e5148ab90e12023c56e8ac100d22b4c567804315b61c0400c8acb22c204a407388db11b2234c4038869102e3f9447d8ac92b1e2b442a7841f21d22b5cadc8aaf0696375439181ec8153023c56e8ac100d22b4c567804315b61c0400c8acb15b200cc38a912d11b6236446988dd11223ecc3ef957901962ae434883a70ef603ac0c581371452))))) (q (q (q (ReplayFast.packedGroup 6 0x23a444d803b014e186c5d540a7802e1a0c38e877b00da005c341871d0ef623a444d86a5185d01b637f88e7112221a402a81291fde14ac2bf95d90a99015600b806d075e0154529406d8f2a29841ac80290032005c29b8fcd14b2295c2e695a711ce22449698fee80ab0d6401480190076005c3cb801500b24efca9e90e514b20f7c24d82e90b9a28f418984ab10e23c9a014c03b002e14dc00a8795013610ac0c4835914c2292418f8029075e294c02c83df2a7900a61ff8029279e01b451e8fc52b3100ee01d805514ad00ee02a8139014e00542f980170f2e14dc3ca80cf02960eac5308a5b149200ec51e841301fd00ee37e832914ba186450e803b292229620a5c05502721e5c29b80a7075617cc00b879506b60ffc9e7802914c2292452c814b00da4dea0a5ca3b0cca1a0c51e84ab2b3223a444f92c104122d32067c0a708060fac02a81390f2e14dc1d585f3002e033c07fca3b257e23a444f88070cca28f4255898d0c2e410496081f9077e03fc13d40cf876201563cb8537014e0eac2f98711002e1e543aa80550e5216941ad853d02962fb459b8c4718ba094c1e380cf02ba30a41f590071872125c271414b814e14dc1d580550eaa169429e801706b604e434185f30e2a053c5f18b2d18820f1c01c962f183e2d8c201814a829f029c3cb8537075601543aa85a50a7a005c1ad81390d0617cc0a78be71662094c1e3815d07d6100c3be8b67100222ac4c680bd0c2e583a0aec05506b60544194853702b9053e05387970a6e0eac02a87550b4a14f400b835b02a20ca42f9814f02bb44f409985e70bd207940f3924f073215d418d84671a0a13aa0a7c755014e14dc1d580550b4a14a409c85f30e22005c1f58403257e23a4472889f20c220940a78b25291e50c41df93a51651053e8ce8b5b04f2263209cc7970a6e029c1d580150be6005c3ca875518e62cec3328bf1027216941ad8c4b0a7a318453283c7019e30b40a583eb0806531cb2888ab287a31a20a5c151227a04cc2f385e903ca079c1cc857526d6119c26441398a6e029c1d5805506b1029e2a28015014e1e5463980170256315c09c8c611896052c03a84d51879052e00a80a70256315c3ca8c73189617cc59d8bf104a61c4429b80a90ce64b041df8a6526e62694af281f92b3504e62cf819282570d6c0c940a7803200542f980170a6e1a0c053854502561c5409c88e5104a078c1df814506b612c40a58be32a5e2f9a0a5c5a91fa22cc20a2cbe5165e3f4452c41398e2a4114ad3957507e2171c5f08be51f9a2f9a095c0a70a8a006438880170f2a2fb462985dd06b6311c62e85a904e20efc9d28c28814f151438e80170d0600642e6877b11ce1e540538bed02562f8a053c0190be6029c38e80170d0617343bd88e70be61e540958b3713522982095c89110d21c44af040a7965a26a452b40178f2e297c3cb801717d60054637879518d61c5429b80a700320fc40958bb5063e0f0c37f92c90b5218ec61b8c5b0a523f2a095c0a700321e5c00b8beb002a31bc2f98b35078e26a42d48c5106b6316a053c797002e2fac00a8c6f0f2a31ac38a8755013601542f985a506b62cd4622853d0a76316c1e3962f014e2dac0368c36802f1e5c2a280170f2e005400c8c6f0f2a31ac38a812b18b604e4348952f188904e63cb8145184e19e409c95190a8a1e545b582a10eda061a095c797028a309c33c8a5f074a00540b780190a8a2ed4637879518d61c543aa93bf0316123c628812b0ef647bc33f84ad054104ae33c88e70e1a04ac62241458f2e04e4a8c8b3514be0e9400a816f003231bc24f80ab26fe05141f98d90828b00543cb853718de1e5463583a502de051462d8b6b12d20ba463190a32252429c6288c3711ce10dc4398e4b18890516b4b87a711d61baa09cc53707664b0209bc2d901364d62095c1292b21049e04d952f0031017e02a9358801b00342658c9700be327a006cb0d001a2c62090d1f5022a02443778fff25b201e4004936a821700543cd410987e6150c24640ff84a2095c59240fb8dea0ccc090830a81f32ec4521873d0a6e005407d8bb90f2a03e207dc5c7002a2e8c2d491ed067a5a5c02c8ba881f325bc3cd404b80965442075c29d26fd02a600a8c2c80a337c492a89652bee06b4408401b8e52524a00bc09b14bd005600d85370f1a1e3c3ab8727002e006405480512bd631c45f78c5502ee005462f80f928ba1c4419480eb0b9630ec34d80ff0a2a49a488c93ba81d71e3402895eb0f1e31c40548c55189215fc0bb85371f4d005662486fd0e4e00545b784052622134461d4051a8ba03ec33080a9002e006400d805117ca2d9461f8a1314b1014602880fb0152005c00c801b0a6e1e3c085810917c603ac62341098216198400c810917da284c530410982ee0422085c17716c62db4084c57f1f4d014607d80170032006c3c7805117c6311c5b180eb8df603ac52b4051802e00642e085cb01f61d343c78051186631744cf899b0d36007c62c4051802e00642e58727003614dc0848b6116b64c447e5805107d62d7c44a819516360f845a74109802e00642e580fb0cc2006c0848be114262952084c0fb0a6e4f3c0548177002e1a6c07f851524d2112c9dd40ff8bd61b6c95940fb8f22006c5f580170032517407d40eb879621b47e440a98f1e1e3429b87910036) (ReplayFast.packedGroup 6 0x5c880410b802e042a0e8c01707c9073e00b8b38839b005c61541c9802e2dba0e3c017191d070e00b8a988377005c53141ad802e2a020d2c01714e5068600b8c66833b005c61d419b802e31520b1c01718e904c600b8c6c822f005c5dc40f9802e31da066c0171891006e073801b07661d64073801b0e821cec756853929d20ed40f6897d0e8e00641d080cd119203e400a801703de0fa41df816300de400cb5496b70202299451e87991bce16f44c789bf028903e636d926907a5039e00b83e30035027600b83e280db0a1c240402f867200ba00dc0170a6e0274073837d0e821d1c3a2806d00de006c52c933108220952036c0170e761d643a0915d0f3214dc073811706fa1d1c1e980f900da026c43c406d8a6e1d1c1d0839f00d903e629b875901f64a9a04ec799002a14dc39d87590e824574073874703364a9ca4985af048a1d641d0809d06d603e49ce88ef0816548c90782d509b903e600b93cf06fa026c0e38a5905fa095429095f4813b005c2d793cf026209141be8759013a026c0c181ef0716070c17e806d8a42085ca84969b00d90276122818f273a23bc471809d2a46483433b84dd2d5203e40658521042e58f20cdc6f503e60c2a07fd69b14ad039e29b819d048a1e643a08747031220341d0941927ea49fcac7819b0a7e0dac1b480e700de5aa4b5b94130db628a451e8a65089613d44c880fe81cf0bf429082172c7a447ca62927d01cd06763a0833124fe066c0c685410a7e0da401784b503ed066e93f8fc70a7e12d2046c46308ca02320cac9910ad62a0a0c3c0170791061600b8c7083030ccca5e417d880e00620bbc31f0e9a239c47288b90f4a18d20b7c01707d1058e21493d082bf005c5c083d116a1053e6e88193029e4f44214819b033a36a48fa8d3c829f48ec0a7415d8d721b0c9c3415986620fdc1c2414fa422369a0a6c01718bd052e7848006828b299c1a78a7c82730bf49e7823e824f0ecc93e41098e520de42bb4099892a026207fc0171e26000406440f985a20884027865c81e70b9c15540eb809e433c08940dda77a08ec0c840cf84ca09842d640c7830a09ba035c02d004a01aa055c32d28f5015e02b8a5c814f21c453240998b62150407940319ede00c46fc84df1ed901ee12888070946096a03ac52d0a662f1a036ca89069e307a034c1470031017e0f38535142201a202cd44d1e7d01561a78a5280a305b40ac40479fc65a5a00dc0fb003500ee2e685c7189900ce1a48fca80530ba44b485b0802f14dc9608051005200ec29b87950eda015400b8b3723b200cc5f6401780aa1db400b80510d06011c014803b0a6e1c5402c91d91662049c51d405980a21c5402a83bf002e1a0c023802900761e5c00a806d00b2017c00c80f92a5e16dc5f3405f8d06026c2158a4914b6294c383905d069e28f4135805e80db1bf438a8b1f16622c9418f852d0b521c1c00c8b1b00da190c599406d8b7e170c597826b1655015601d827307be1e5401d80550136298402880470052005c0a38a5b14b24b4c50e405580aa09cc3b8876d00a2011c014803b0f2e1e5400c806d0b8e01d45f691d3030e1e9c5b688eb2c8501d600c805100da005c34181fd008d01b600c805504e61dc43b6801700a21a0c014803b0f2e1e545f38c5d030e0a945b383cd257e094403688e880ab09cc01d95cc80a3011c014803b002e1e5c29b80150f2a19cc38692c100a230b402c805480db19941df8807113e0eb413d4055802a2eec29b8a6507be026c0948187062659440ed4051802a00ec014870d0a6e014459d91d9018d014629b80150076011c0148c6125820efc5dd8359015604a43ee4047805207345f18029007600540234033976e317453083c30b5200ca023cc4118960f6452b40298f2e14dc00a879500520064036849f00ea011c06a93cf092a3f2c37480510ce644d49fe941301b9014699c842f2a1201f40a0404780aa026403a803b002e00a400c806d00a201ec0238baf0252127c29b80a7029a39ba053c537002e01b4028807b2582569c474889f0d06198c24f91352a16185c35684ff01d6398a023c5cd2b4e011c473409980f601d400b80510d0601b402a8029003200ec29b82eb2b4e23a4403889b187e2eb44538be30d4a30bc7e586e905d247645b195bb165901ee03a801700a21a0c03680550052006401d85370f2a2edc62988a70e3a17345f6877b11d2239c403889f10d2205c62389b3135e198c382852b0252153c2a5841f08421604960896f226a542c1df8b370c2e07e4039834d0132435a03ac0290a6e01ea028c0290a6e01ec00a803b17761e54639806d093e015401480190a6e1d5462b80751f9614fc96c8c4b025215fc73585e70bc64c64a31805080eb005462b879518e601b40148019002e30f406a850108fa2154634406d8052005c00a879500da31cc61693bf00ea14ba036c0290032005403685cf0b9a029c9df807501a9029e6109609183901b6014853700da01ee39490a30a72027c386807a80db00a400c80170a6e00543ca806d18a63084ad3805900ea23946188825028a4b0400c90e505d20ecc0c684b916c901b600b8683005200ec3ca871d0ef6029c03a8ba9185201b460f40a7802e1a0c02a8029003200ec00a8795014e2edc6148c39114e01645f68b3702122db417490e4814f005c341871d0ef6)) (q (ReplayFast.packedGroup 6 0x4745f18bf10e0207dc1ce8711030e19841f595312cee1c7446d889f00e6185c1f38be4823b0bd459240db88060062050c0190806006429b81d9044e0fe40c381d11e4100e6157801905660abc08e81cf04a6199415783a502fa0fac00c8683056e053401c819d0906061c5ee4039856e053434180a1039a00e40dd40a1874a509c28881c903ee14dc0c382530cca036c40088ab04fe09ec4c680a103f2185c264864b0e161054a7f42b7874a026415ac35b00ad073e15781ce8567100c0ec42af82fa0064157840305661a0c1f586cd0cc20e940c3890716350ace20191ce855f006429b8403074a061c0e882271e41052e0a588f0855b05bca0c42a7a8321d6c3948539092a2e9c04141018d46133202dc10100b5035e06b805a82bb057402d41458d46051201fc03f00b503ce079805a80db01b402d42a58d4650ca047c08f00b5037e06f805a8547540c02d42a1ac36016a14fc48100b5068e35181a283db07b402d429b858a016a010c02100b5009e013805a85334f2402d4293857e016a148c48700b50a3eab9805a851b156c02d4289a0e6016a143d08d00b50a1679b805a850311d402d42798a62016a13bc51300b509d628d805a84e3496c02d426f9206016a136cff100b50306060805a84cf121402d4265a046016a130d60300b5097e1e7805a84b71e4402d425985ca016a12bcedf00b50956afc805a84a33ef402d424da782016a0cbc19700b5092e9e3805a8493430c02d4247a72a016a121c6a32409076635181d8848342e402d423f8f32016a11ec6c100b508ee35c805a84731adc02d42378d66016a119c69900b508c634b805a845f19c402d422d8cde016a115c66d00b508a635186a0844f1a8c1894225861e016a110c30700b5087e364805a843b145c02d41c58d96016a0d9d141137d052e0e2821d0392087c5b3814b0df61a0c29c8a3d0e522d7446d88d911a6237444d88911f661f7c91592bf00320d6c0d98b8922f22d5a0a5c21f0032173c5b38a3d16c212545b6872906b614e40a58088843f171c00c41c5838a087600a8b70838b00642e68b64805f0cdc017407580ea168a0d4c1c5035102c62a080b080d7069c03540278cfa009a002c5e10009004e04a80128437005462b4217802a30f2073c1b901cd014e1eb805283630f5c18841318eb24572014c1890051047600a8162809b1c8c026838282170eec247875b0cb9040e08e81ba80d70ac425c4027804e124202dcc450362005402d8c6f026254e462d405b8216314400a806b042e31bc09887010e3a297c081805b18c5040e00a810b00d6069c1d2810318de04c431986690ef62cd4472913f0f4a1ac210bcbeb002a31bc085806b02621c041f881b100ae0f2c8ee88e50f0618fc31988232c9906c6628810b94be04c4085821b00d606c41e89054836308745da410b8e5201ac10e8a5f18b62ed429c81290286052c08593bf034e0bbc0448585042e39bc27494c503623c1a10ec01518de01ac098835b18b654a438d8c6280d701ac10dc01518dd01ae52f8019013604c438087770116026462d852d043630dca9f85c30f4e465446e8c6b2d1e2cd403584f9117d086e52f80190eee022c098809504d62fac4708b6a843351c42f54217a5b238c202dc1310ebe41bc46983f11f66016a10ac11b268e0e02106c20d1b8902262ca8088841b36c41a180e4840327c447241ff85a649f20b4c16502d23bd20bbc70324c24a6438d8aa2810b3c4404283431bde3c2c15d8f16820b091cabe410182021102028c06f00a2041209cc7290af615dc2c9910a81af030c09c40c78eb65064929816e81571ca470a853d023604fc3fa89128133026c1ad808a812b051c045408383a21fd40b740538eb616944e2820500a501ae063872100d501ee343807a80af296400a8a490376299402b8a3d010647fc51d40839492005402b8a3d0826095c532871d0376154c04193590b92295452b87010a5654d44728177104a1e94521915f14a616cc9e7959f0155020e0dd808303760054532871d00ae28f4524905711ca1e940ff809914b644b43b195af14a60efc52f809501ad07fe367882e81af015c51e8a4903760054532871d20ae239441288fb1486239c439875314ae14ac45c831d01ae1c8c53083031c95035e3ac82112a2d02ae33e875921ca144437794090156002a04cc057147a29240dd801514ca1a4420988d714ad015e0dd801514ca015c52d953914ad015e3ac801514ca1c7402b8a5f01ae1a7c24a920f0376295c3808a65030e54c429b8099134d035e52f801514ca06ec5248a5520a623943d293671486035c51d956114ad035e52e946b1fb1015e3cc8759002a29940dd8a6100ae57e424a809501ae4f0451489a7061217348e24057802a29845328a550b92414c473887314ae15fc02b41fd802a299204cc4951f9a4f3cb0840958b66540c33786970132147c04a41f78d46042a06dc25707de1a443be408d8f96023406d8fa083e71c249fc406b8eb60f5c03541f183e23acca8f8eb683e307c47d3855d1f2907c6a8f91ac81cf06dc2bc401b8e4a48ec6fe400b8eb20d240054017873a039c0c4801a801b005c00641a3802e068a0f6c017056907a600b837c83cb005c10e41e3802e1b620f0c0170679022e00b808a8193005c06441df802e16320edc0171951076600b911a83ab) (q (ReplayFast.packedGroup 6 0x14c004944b28260184003804700f205b41c2880b0dde00b49de8fcb0896125404381408037007c15882631f8e00540298019001200fc1f9806b01aa006c0eb92db28964cc40188381175626dc781401b8012014c00a8037003e0ac48a0801904c63f1c01f806b01aa0fcc00281b3011e006c5d58fe9233e0a74781406b80320ac48a083bf137e067444c82830d220fcc4df8c3318724efc38a9451183900fe0298331003e0ac48a0803704c63f1c00a8019001200fc3948047187a03140a181f7000a08bc97d80b3052e053c3ad85390b62035c08e8653050207aa023c7292896001c0a48384807f005401f816280630ac48a08019018a3724a0985e9089a00c201fc009002a00dc029801f056245046398c57003230f4062871917761d3496c8c4b025246d42bf852b19be093a00fc01f007e0724023801f007e098c7e383bf00a60064004889905062d9c5b682870e2a052a023c0530032007c01f81c904c63f1c1df8b6116da173c20b403f84c63f1c1df801500a60064004804711320a0c01f806b11ea01c447880858b9e30ca035c899003207b417496771936236c46c88d3113622447d9806b0e2a569caba80d50f5e30d2035cc651872173c853403f80a61d6c01f8969174d00fe34f80530032011c14180091132098c7e383bf11ea00fc478803b0156316462e84ff014100fe02982630d3e1d6c9298019008e0a0c7e38293050a090401f8221000a02ac277925500763e242fe8e631845011e02980190eb601ac92980850b8e06840e68047214d021603581f704c60a1c0a6406b802a014c004806b010a07b40384085829a0ba40c28c9b0032045c0ce81a10dfe173c8df861911d2239c7ec889b11221e2c0cd406b80a6005400c859f00e2326c0d0871b2a5e033200fc01500d62dc400f816280e3098c0298fc70eb608bc1208233049a4e1c00280850321007e029801518c207541318fc7077e0064004875b11321d8c469908124de487c61e89c1137a31cc6348c570d3e007c14980aa80d700545b8800903ee07b201bc2631f8e0efc00a80530032002401b818d00d6024c51e81ed05d201c4532874f0b9a173c8728145054e1a7c62981c3120223fc00f8a9281270ac405380e1050e29940dd83dd14c101c652181ed14ca06ec341866102ed01ae00a8a6503ee090451e8053006e098c143818d003201ac52a403780a6098c82d80151f8e0024038944b282600dc04b86db0aa2494403280c702f610e40408005085e013a01bc05300e20184004944b04c64ef45218fc7077e005400c875b03ee0014532822f048228f410a880b137e064412f8037012501c61318053277a00540048a431f8e0efc00c875b00e207dc0028a65045e090451e8871137e023c08d92110322097c049c28d094229ec0d684c514cd023e6fe80e71d4101c6029826320b600547e3801900121d6c92a80970322046c0fb800514ca08bc04785eb12261ca4b11803b00e2194c04282712392398c0d28c2114da349c53840858ca608bc3ad805324aa098c88982cd05420aa42fe826080e3098c3ad8285049a4502029c01504c640bc1df80090136051c0c48053147a29940dd8a6114ba226452c818914b606ec131902f077e0fe4886837314a6095c12c40538012026c1db807100a62962038c009026d014e532869100a618dc0dd88992531014e348877b11ca418494f8a5a809f4b642c88a5680934f0c1258537040e1d6c117824b04c60a3c03882470bf617f402980930536010402790830322043c3ad83b90dee098c14791f5242249540049419242e0dec0248277267a0214074883e810b290c0428a3c809300641d2827303ea000407284fd013a08340248dc480a70a6c00482630eb64b7c7e3902f06da0304aa993bd02fa148a004c26307ae07dc075828f2c8e04844f2809104c60f5c80d87110eb64c8c029836d0246002402e412181d60f5c0fb8263051e591c117918b0a6e0454090830b23e903ae0fb822f07ae1d6c11d815d05360c94841826307ae406c3ad93bd01d504f61b5923b13c903d6122902881b72f6c9ba91cb01ea115486d40bb83c6015a057cff5089a01f499a408d811a23cc28690da813b027474b8ece81431a0430c80ba813b05940ad816902c233ec74180af1c6501ce0c381b50352028406d92db00e64dcc0c98cff013a0784a09800702da06bc99e813d11dd06be05b800f03d23f2c0d741e98dd21bd43778539223107660258446801f3d8c6c28f591ca237cc0078e9c836b17840c341afaa22111a0cfc1af033e38440da8eb6839f4cc408d85390615061e04e807319fe028400c81e1030e216492a8dc4830f028496c809d0a6e20220bec5fb22b9047e0c9962109d202c2052c8b72bee01dc0dc80a5102101de03b88b6823b038c25e95f281db05b400340db82f6001a050c0a104b629245218073014206ec1e28703047e0c7c00c8a6514c20fc41d440a180ae028429c93bf00aa14dc7e540a180e6292452181bb002a0f1430540738136015c039853902a214dc7e58139214501ce0f4809b00ae10ac52d8073002a165453281bb1492015c5309593147a22fc08f4073802a026c0dd81e91492015c5328073047e19844838a3d04d6068a039c09b14ca07a45248057085629840a89593244628f4a4d92dd01d900e600c817d0072028406d83f916b6) (ReplayFast.packedGroup 6 0x62c0058011266207dc01280550063439437785e90096005c9b681b10069007e0fb80470023002c0fb835b277e009400f94e28017002c00880890b0a139c7eb401183ee002c29c80110a6e16c2008c00b06b601cc00a80d70b2e06240c693bf000202fc00c8729028614e4012865b04ba010409c91a5002255f41018197010620240fe8a5303562952008c07302de05aa005c0150062002c00880252266034c03e807905fa08fc2ce400b808a009400880d305fa025c019939d26e601cc005873903ed012e2d9850a8067011429b8025002200a48a04011802a011400c8037002200c600a8030802300cc1ba836b27aa00441fb8073201e0d8410881de80234c6400a91f9004a0f4c019807902361d640089553298a23bc134838904520a22008d319018600541e9840b01a60de48fc83eb27aa00641d980f729ee04f40ca8011147900ce9ea8019004a1d6400a811b26320bf406180d3279e00cc01484b5009a01dc025404d81c608a411c404b803207f451e81b314a900ce00c805711de0292012c033004a07da019c25b008a00cc12a804b00f2453c11590368067095404b8537279e00ca025c25504de0874012853724a23f3495a85ea808b02640c482b500e500c604c818900ad00960228711004a4c0c2cd8495006202243ac804723f21c8ca7f8329073a497486f81310a7e0e1c0c085e30602284416e8222808f062405d4045804a055c02380250b361254018808900e606248fc8019031a4c0c3ac93cf1f960c043778017047e495402280d101fa55441f581db003603dc06484c31d1d011e2f1802580621e3c06182fd1f96005c37a925f008e009486590c50a41009601880c31f96005c92f86f50f1e0bf424a8519279e5a440448025030602d408f934126663f9c0f9840b0099009601884950112009405d939c804b009403f80470062030c7e5801724be1bbc37a878f092a0bf405885110a324f3c044818904120cbc9a081112afa4ccc0968384809307c410d40478062030c7e5801724be1bbc37a86e90f1e0bf42889509298a12549e7823f2d22022403992d9016a062400c804702fe00a40a98243009207bc28381db024e008406480fe80934d0405c40478a32148488b8104808b588c0a04031806201cc3c7835b00ae026402240318312011c2ca8157279e00c2023c4950bd2178400b93cf1f963f349be86ef24be14140ac86da808b4cc49dc871129c61d6439194ff24ba44e42f481310a7e0eccb1080310a0a1c2a01ac0730e4655ac0ac81db005900c62f2817b24a20c02013d40700b2307a00fc0ed00a9004693e80c91e25002600a801903ee099400e808518c1001e13e80a8800b08fc000c007003e00141fb83eb002a014c00c80090766004401880010b8e0212000c0350012014c00a800507ee007c00383b31c4e0fac00880310032000483f88eb0fc6009c06281c1037e04ec0eb80378a6e37c2013c1c907a20a0c5aa4001806a00240298015000a0fdc00f800707660fac008803102be479c4729061006a001c00a801f00a6002400283eb07ee0ecc008905b1c4e1d6c0fb8537006e009c0c892d9023613f4a25941300c200040cc804b00ea2f0a01bc22f20b60064131875b093a03cc908933d1be100d600283b30a6e3d9a018c1e518c2006429b801d1ecd004600c8a3d094229945218a6123d6239c44888e910ae004452a871523d623ac3f180c5038201149ba816723d6239483088e910ae296c47981bb090654a406d929f21b9004637f87150e6a295452d88f311ee0e441c780da800f0044029941303ae00141d983f7000e28f40fb822f003e005400c875b0a6e07f42f385e9279e000411d8225021650bc0e5842f2a2206541db8e6326ea299a008c00925b2001400f83f71c4e0ecc0048007148607dc0298019066214dc008823b043e0a6c02080cb00620832008c00507ee001c51e801503fa1a4429b818d0316007c71383b30012290c0fb822f07d6014c00c8263055601241258653047208dc4db90a3015e06544b588eb0fc6004401a80f50bd500d66ee80191e0a083409d8f2b011a06f2008c155023247e459e40078a6e4f3c008801f000a0fdc02980190662002471380b5000e4b6401880e480430fac07b8fe91be1001e29b8005003e0fdc71383b3002207dc1178053003200243ad800725b6000403c816d04760084a178035016e06dc6d440118a6e007c00283f700a6002401b8011282601842f380070bd24f3c0b683b300020764176803f83e213cc61840378a6e4f3c00f800507ee04941f580f725c6014c00c8331016a37c4018c37912b900b61528000803f098c016800507ee014c3ad81f7045e087429b801f006200dc03e80df043100de00a81f7043a007c17e823100a60014018817104f246a40244031800a014c00d853700a637c400c401f80a600140fb82630eb6092410e805b003e46a4147401f8012014c00281f704c61d6c14282490bce087402d9413002a124c148940b02e6007c39480dc803f14dc3ad823120120ecc00f82d9016d007e040804e80370ecc3ad925503fd001600d801f0562014c3ad80050e52028c018819103ee0a42018c01b04c600b60fb8286800b00b400d803704c63f1c00a80530eb607dc00282870522087497d81910bd60454b11826524aa0b64afb402d8036007c15880370662)))) (q (q (ReplayFast.packedGroup 5 0x4cc01e81d3021900a632c80ce8047005404581510e520254005809b0e22008c2bd86f3092d008e0078015012a074404580130b2607dc2cb82790bc608bc005809b06521c442b386510cae0714a43802b00460454293827525ad004e0078015012a07440fb808b0136004c2ea813f0e5205442bb853b06be019c117800b0e2201b432984c68027003c00a808b01360ca41a8949b136e53ea007c09b00261c44005801501160254394800f0bce17644048847092d003e04d8013227207dc00a808b02a215d404d832900260d8c807824507361c440cb82fd03ce003c23382668027026c388800b002a022c04a872902a2004c981813f00ce493c1e9823d04725452009c1f7002a022c0a8809b06521c440d3839d23b60f9c009949b29ba08140f780390701007e0058192802357dc0dc8810800706ec001800b002207f45308a591a4e296a001c003047d0046008800b14b50046008814703fa000c11f820f003e07f2008c1fd000608fc53087150022007e00c952914ad00460fe8003047e298438a8a4914ae45ec52a826b147a0804ab64003802a000c02b80330205000e5328011000606ec33081f70b2a0e7436983eb14ae1c048378a5c802300640dd866100060d6c0fe868314b6171c43f40038376004451e807300061d6c52187030052494c0fe802514a6296c8868321003e2962014c0150016068a008c0730022290c0fe81bb002a450c4698fb30052029c02140298312051c52d95a314b1000e0fb81bb148600a451e80112286236c44f88070e9a28ec0b784c3131a02f4001861703f201eca678a5280530ab4039401f8b8e01a2008c1bb00e607f406483bf1486249c4698fb314ba49ac835400f82f2113a005c5370022096c022800b0bd20044005800f047e08b487282a3281215049b68001031d003e012800b28264f3c008825b085e003c039939d06b6073c2238057267a4ee42a880190bce012400b83eb01aa398c5ef8c1f2d1a106407c400f80164ee499e9413279e10bc6a480250aa2004412d818d005e12d400f823f0bce0014a25816f0192009c1de969b0c3e307c0148e631ec607ec2e980ef19ce08d400785530a7204242c187b0801f0064223800f0329007e01293cf0016504c1ad8447266215442f3803e802f067c00c4011803e002c9dc8015006201cc008933103ee1d6429b80170e4653fc89c9307202e03ec1c385af03a20a2c16f840a8063002c00f9413006200940808033031a004499881f70a6e005c2f393cf005e111c0078035876655aa007d3b9267a4cc42a8900f09e607c405b81c717820f440074031803e062c0058011266200c40fb4033803e) (ReplayFast.packedGroup 4 0x112c217804903e200ec7318c20800b000400780290a6e006400281fb020e0fdc965819e800b4ee42f385e900024db400780610052005429b81f7001609b400283b3000e064404f8299016e002409e80ec8013179c0079413002a002c0fa87292a4d001e00793bd19fe0004091813f022603241098f21016e53bc0974005801e00a429b800b0662006400283bd1a56046c0cf40058bd200049b6800f282600a429b800b066233fc00c816f0e220014998811b0ae216940c88009246a46147bb8e63000d0016007801680030004007801f2832004c01680048027003c00f80012786002c00d80130a6e00640108023a42237c2009c00f003e00049e1801b003204f401b40018026000401440138046004c007801f07664cc41eb806f2ad500a6007801e8047003c01183d7003d008e0058073204e1c8c01181351fd205d401a402380e6409c009800f076600a40488097004500a6391819100ba046c40a9370804714dc00780770031004e391800f00321654009807300161a2c06e83b30122025c028853700ed004e00783d70255003e04d87110652003c00a808b012a1ca40a881d1002616541ce93972c2604fca4d94fb0a6e11b4031805f29d611ca009c023001e005404a81d10116004c2c981f70b2e09e42f185e7013600a414f83510416)) (q (ReplayFast.packedGroup 3 0x48d4932857109ea009c6a493ad03d6077410b8011003a003464982950be900467998d9d1f363e8c11a80ac8013003c9de800700c20014391801f0662506489c806f01da4b0a003c537000a1c8c000800f000e002404b9315228200940c88123022a020c4044007801e0014391801f00020fdca0c816f01064974174923b000d002600780191be2003c00f923b0016001a002c00f003200a40058537000a001c08a923b01e20642003c00f0032001c01180b31011001e000800f0032025c98a819101ee046c0084005805214dc0fb800f0016416c000801928264db42f485e7000a019404b95592d5603640ac82510e52) (q (ReplayFast.packedGroup 1 0x2c29b8001000e4db40079413000a1c8c00f8015066233fc395801920b600241df816f03be020c388839d24ba048c2f4823f240201949f985590322) (ReplayFast.packedGroup 0 0x180072772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33588 : (runProg 6 (evenMask 217) (s33588,get4 s33588 0) p33588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h114 h115 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s33588 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u50 50),Z4612,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1595,Z5534,Z1595,Z1595⟩,⟨(R u114 Z2605 114),Z7010,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u68 Z172 68),Z3735,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,(R Z4857 u78 78),Z1101,Z1101⟩,⟨(R u53 Z1883 53),(R Z5713 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2807 53),(R Z7198 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4015 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1208 u32 32),(R Z5024 u115 115),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2033,Z6384,Z2033,Z2033⟩,⟨(R u57 Z2952 57),(R Z7527 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z4421 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R u91 Z1388 91),Z5266,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2246,Z6842,Z2246,Z2246⟩,⟨(R Z3235 u64 64),(R Z7804 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3587,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z954 91),Z4726,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1723,(R (R Z5589 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2683,(R Z7049 u46 46),Z2683,Z2683⟩⟩,⟨⟨Z228,Z3801,Z228,Z228⟩,⟨Z1121,(R Z4882 u78 78),Z1121,Z1121⟩,⟨Z1925,(R Z5757 u106 106),Z1925,Z1925⟩,⟨(R Z2857 u115 115),(R Z7261 u46 46),(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z4086,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1244 57),Z5079,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2071 112),Z6561,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3028 121),(R Z7648 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),(R (R Z4440 u32 32) u96 96),(R (R Z675 u13 13) u46 46),(R (R Z675 u13 13) u46 46)⟩,⟨(R u91 Z1430 91),Z5311,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2316 u46 46),Z6884,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3321,Z7835,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨(R u68 Z1006 68),(R Z4781 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1792,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1792,Z1792⟩,⟨(R u53 Z2731 53),(R Z7115 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3854,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1143,(R (R Z4939 u32 32) u96 96),Z1143,Z1143⟩,⟨Z1968,(R Z5809 u115 115),Z1968,Z1968⟩,⟨(R u128 Z2899 128),Z7424,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4137 u32 32) u96 96),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1299,Z5157,Z1299,Z1299⟩,⟨(R u121 Z2128 121),Z6736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z3091 128),(R Z7719 u46 46),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z731 u13 13),(R (R Z4467 u32 32) u96 96),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1505,Z5364,Z1505,Z1505⟩,⟨Z2414,Z6933,Z2414,Z2414⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3694,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z7152,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z333,Z3880,Z333,Z333⟩,⟨Z1174,(R Z4992 u106 106),Z1174,Z1174⟩,⟨Z1998,Z6061,Z1998,Z1998⟩,⟨(R u57 Z2928 57),(R Z7457 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4258,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,(R (R Z5236 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2212,Z6784,Z2212,Z2212⟩,⟨(R Z3180 u64 64),(R Z7756 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4546,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1548 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u128 (R u112 Z2496 112) 128),(R Z6967 u46 46),(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3538,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u114 Z899 114),Z4620,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1599,(R Z5542 u106 106),Z1599,Z1599⟩,⟨(R u114 (R Z2609 u113 113) 114),(R Z7019 u111 111),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3741,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,(R (R Z4864 u78 78) u106 106),Z1105,Z1105⟩,⟨(R u53 Z1891 53),(R Z5720 u115 115),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),(R Z7212 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4058,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1215,Z5028,Z1215,Z1215⟩,⟨(R Z2052 u48 48),Z6453,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7576,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z4426 u32 32) u96 96),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u91 Z1392 91),(R (R Z5272 u106 106) u115 115),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2258,Z6846,Z2258,Z2258⟩,⟨(R u128 Z3246 128),(R (R Z7812 u46 46) u111 111),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u114 Z1741 114),(R (R Z5595 u32 32) u96 96),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R Z2692 u50 50),Z7071,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨Z243,Z3823,Z243,Z243⟩,⟨Z1125,(R Z4901 u78 78),Z1125,Z1125⟩,⟨(R Z1946 u46 46),(R Z5765 u106 106),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2875,Z7272,Z2875,Z2875⟩⟩,⟨⟨Z459,(R Z4102 u115 115),Z459,Z459⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5115 u32 32) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,Z6656,Z2083,Z2083⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7663 u46 46),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z710,(R (R Z4454 u32 32) u96 96),Z710,Z710⟩,⟨Z1469,(R (R Z5340 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2321 u13 13),(R Z6897 u46 46),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3341,(R Z7844 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3645,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1814 u115 115),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 Z2737 117),Z7128,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z303,Z3861,Z303,Z303⟩,⟨Z1156,(R (R Z4966 u32 32) u96 96),Z1156,Z1156⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨(R u128 Z2905 128),(R Z7431 u111 111),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u91 Z529 91),Z4143,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1311,(R Z5184 u115 115),Z1311,Z1311⟩,⟨(R Z2157 u46 46),Z6740,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3098,Z7733,Z3098,Z3098⟩⟩,⟨⟨Z736,Z4499,Z736,Z736⟩,⟨Z1509,(R Z5378 u106 106),Z1509,Z1509⟩,⟨Z2418,Z6937,Z2418,Z2418⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1064 117),(R (R Z4839 u78 78) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R (R (R Z5646 u32 32) u96 96) u115 115),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R Z7160 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,Z5004,Z1179,Z1179⟩,⟨Z2007,(R Z6153 u46 46),Z2007,Z2007⟩,⟨(R u121 Z2933 121),Z7466,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4266,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2219,Z6791,Z2219,Z2219⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7764 u46 46),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4554 u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5516 u32 32) u96 96) u115 115),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6978 u46 46),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z908 114),Z4646,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u65 Z1689 65),Z5556,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R (R Z7031 u46 46) u111 111),Z2634,Z2634⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3757,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1113,(R Z4868 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1907 117),Z5724,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),(R Z7234 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4072 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R Z5047 u115 115),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2058 112),Z6533,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7593 u46 46),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R (R Z4432 u32 32) u96 96) u106 106),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1410,Z5284,Z1410,Z1410⟩,⟨(R Z2268 u48 48),(R Z6853 u111 111),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7820 u111 111),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3603,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R Z4743 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1765,(R (R Z5599 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2717 u115 115),(R Z7078 u46 46),(R Z2717 u115 115),(R Z2717 u115 115)⟩⟩,⟨⟨Z251,Z3829,Z251,Z251⟩,⟨Z1129,Z4910,Z1129,Z1129⟩,⟨Z1951,(R Z5783 u106 106),Z1951,Z1951⟩,⟨(R Z2883 u64 64),(R Z7280 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),Z4110,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5119 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2093 57),(R (R Z6689 u46 46) u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3073 u64 64),(R Z7678 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z714,(R (R Z4458 u32 32) u96 96),Z714,Z714⟩,⟨(R Z1473 u13 13),(R (R Z5344 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R Z2342 u111 111),Z6906,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3671,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4823 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R (R Z5621 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R Z7133 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z317,Z3868,Z317,Z317⟩,⟨Z1162,(R (R Z4982 u32 32) u96 96),Z1162,Z1162⟩,⟨Z1976,Z5836,Z1976,Z1976⟩,⟨(R u57 Z2917 57),Z7444,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4186,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1325,Z5197,Z1325,Z1325⟩,⟨(R Z2162 u46 46),Z6754,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7742,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u77 Z743 77),Z4517,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1519,Z5386,Z1519,Z1519⟩,⟨(R Z2423 u48 48),(R Z6942 u46 46),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3718,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1070,(R Z4846 u78 78),Z1070,Z1070⟩,⟨(R u68 Z1859 68),(R (R Z5650 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2783 117),(R Z7168 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3974 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1183,Z5010,Z1183,Z1183⟩,⟨Z2022,Z6212,Z2022,Z2022⟩,⟨(R u121 Z2938 121),(R Z7475 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4278,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1376 91),(R (R Z5246 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2235,Z6824,Z2235,Z2235⟩,⟨(R u128 Z3199 128),(R Z7783 u46 46),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4586 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1569,(R (R Z5520 u32 32) u96 96),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6989 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u27 27),(R Z4706 u115 115),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1700 65),Z5582,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z7042,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z213 65),Z3787,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,(R Z4874 u78 78),Z1117,Z1117⟩,⟨(R u117 Z1914 117),Z5731,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2836 117),Z7250,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4078,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),Z5056,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2065 112),Z6549,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3002 57),Z7641,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z663,(R (R Z4436 u32 32) u96 96),Z663,Z663⟩,⟨(R u91 Z1422 91),Z5291,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2285 112),(R Z6874 u46 46),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u128 (R u112 Z3307 112) 128),Z7825,(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z4750 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1787,(R (R Z5605 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u53 Z2725 53),Z7098,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3837,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,(R (R Z4924 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1962,Z5792,Z1962,Z1962⟩,⟨(R u128 Z2894 128),(R Z7288 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4115,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z5125 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z6721,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z3084 128),(R Z7693 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z724,(R (R Z4462 u32 32) u96 96),Z724,Z724⟩,⟨(R u77 Z1485 77),(R (R Z5350 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u112 Z2388 112),Z6912,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3689,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1828 4),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2750 117),Z7139,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z328,Z3876,Z328,Z328⟩,⟨Z1167,(R (R Z4988 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1984,Z5914,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R Z7449 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4202 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1330,Z5207,Z1330,Z1330⟩,⟨Z2198,Z6762,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7750 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z759,Z4522,Z759,Z759⟩,⟨Z1533,(R Z5409 u115 115),Z1533,Z1533⟩,⟨(R u128 (R u112 Z2492 112) 128),Z6959,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3726,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1097,(R Z4850 u78 78),Z1097,Z1097⟩,⟨(R u68 Z1864 68),Z5676,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2787 117),Z7192,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1192,(R Z5017 u106 106),Z1192,Z1192⟩,⟨(R Z2027 u111 111),(R Z6336 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2946,(R Z7484 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4371 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1384 91),(R Z5258 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2240 u111 111),(R Z6835 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3230,(R Z7792 u46 46),Z3230,Z3230⟩⟩,⟨⟨Z864,(R Z4604 u115 115),Z864,Z864⟩,⟨(R u91 Z1591 91),Z5524,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u114 Z2600 114),Z7003,(R u114 Z2600 114),(R u114 Z2600 114)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z894 114),Z4614,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u91 Z1596 91),Z5538,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u114 Z2606 114),(R Z7013 u111 111),(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3737,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1102,(R Z4858 u78 78),Z1102,Z1102⟩,⟨(R u53 Z1885 53),(R Z5714 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R Z7199 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4035 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1209,Z5025,Z1209,Z1209⟩,⟨Z2036,Z6409,Z2036,Z2036⟩,⟨(R u57 Z2953 57),(R Z7536 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4422 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u91 Z1389 91),Z5267,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2250,Z6843,Z2250,Z2250⟩,⟨Z3237,(R Z7805 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u115 115),Z4730,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1734,(R (R Z5590 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2684,(R Z7050 u111 111),Z2684,Z2684⟩⟩,⟨⟨Z230,Z3803,Z230,Z230⟩,⟨Z1122,(R (R Z4895 u78 78) u115 115),Z1122,Z1122⟩,⟨Z1928,(R Z5758 u106 106),Z1928,Z1928⟩,⟨Z2859,(R Z7262 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4087,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1245 57),Z5084,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2073 112),Z6577,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7649 u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),(R (R (R Z4449 u32 32) u96 96) u115 115),(R (R Z676 u13 13) u46 46),(R (R Z676 u13 13) u46 46)⟩,⟨(R Z1446 u96 96),(R (R Z5327 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2318 u13 13) u46 46),Z6886,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3325,(R (R Z7837 u46 46) u111 111),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3641,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1796,(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),Z1796,Z1796⟩,⟨(R u53 Z2732 53),Z7118,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1146,Z4943,Z1146,Z1146⟩,⟨Z1969,Z5812,Z1969,Z1969⟩,⟨(R u128 Z2900 128),Z7425,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z523,(R (R Z4138 u32 32) u96 96),Z523,Z523⟩,⟨Z1300,Z5164,Z1300,Z1300⟩,⟨(R Z2131 u106 106),Z6737,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 Z3095 128),(R Z7723 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u77 Z732 77),(R (R Z4468 u32 32) u96 96),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1506,Z5365,Z1506,Z1506⟩,⟨Z2415,Z6934,Z2415,Z2415⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R Z7154 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨Z1176,Z4993,Z1176,Z1176⟩,⟨Z2001,Z6077,Z2001,Z2001⟩,⟨(R u57 Z2929 57),(R Z7458 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4261 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1339,Z1339⟩,⟨Z2213,Z6787,Z2213,Z2213⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7759 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z4548,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6972,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3540,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z901,(R Z4630 u115 115),Z901,Z901⟩,⟨(R Z1603 u96 96),(R Z5548 u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7023 u46 46),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u1 Z181 1),Z3750,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1107,(R (R Z4865 u78 78) u106 106),Z1107,Z1107⟩,⟨(R u117 Z1900 117),Z5721,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2818 53),(R Z7223 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4069 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1218,Z5032,Z1218,Z1218⟩,⟨Z2053,Z6476,Z2053,Z2053⟩,⟨(R u121 Z2976 121),(R Z7584 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4428 u32 32) u96 96),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u91 Z1393 91),(R Z5273 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2264 u48 48),Z6848,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3263 u111 111),(R Z7813 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z4740 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u114 Z1744 114),(R (R Z5596 u32 32) u96 96),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2703 114),Z7072,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z248,Z3826,Z248,Z248⟩,⟨Z1126,(R Z4902 u78 78),Z1126,Z1126⟩,⟨Z1947,(R Z5767 u106 106),Z1947,Z1947⟩,⟨Z2878,(R Z7274 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z461,(R Z4104 u115 115),Z461,Z461⟩,⟨(R u121 Z1268 121),(R (R Z5116 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z6664 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3052,Z7671,Z3052,Z3052⟩⟩,⟨⟨Z711,(R (R Z4455 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1470 u13 13),(R (R Z5341 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R u77 Z2328 77),(R Z6898 u111 111),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3351,(R (R Z7849 u46 46) u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3647,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4815 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1815 u115 115),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u117 Z2739 117),Z7129,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z304,Z3862,Z304,Z304⟩,⟨Z1157,(R (R Z4979 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1973,(R Z5828 u115 115),Z1973,Z1973⟩,⟨Z2908,Z7434,Z2908,Z2908⟩⟩,⟨⟨(R u91 Z531 91),Z4154,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1313,(R Z5185 u115 115),Z1313,Z1313⟩,⟨(R Z2159 u46 46),(R Z6744 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3102,Z7735,Z3102,Z3102⟩⟩,⟨⟨Z737,Z4510,Z737,Z737⟩,⟨Z1510,(R Z5379 u106 106),Z1510,Z1510⟩,⟨Z2419,Z6938,Z2419,Z2419⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1065 117),(R Z4840 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R (R Z5647 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z7163 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R Z5007 u115 115),Z1180,Z1180⟩,⟨Z2009,(R Z6156 u46 46),Z2009,Z2009⟩,⟨(R u121 Z2934 121),(R Z7470 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4270,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),(R (R Z5243 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2223,Z6808,Z2223,Z2223⟩,⟨(R u128 Z3196 128),(R Z7766 u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4556 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,(R (R Z5517 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z6979 u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3548,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,(R Z4695 u115 115),Z911,Z911⟩,⟨(R u65 Z1692 65),Z5558,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7032 u46 46),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3763,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R (R Z4871 u78 78) u115 115),Z1114,Z1114⟩,⟨(R u117 Z1909 117),(R Z5727 u115 115),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),(R Z7235 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4074,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),Z5052,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2059,Z6537,Z2059,Z2059⟩,⟨Z2999,(R Z7594 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z4433 u32 32) u96 96),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5287 u115 115),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u112 Z2273 112),(R Z6865 u46 46),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u128 Z3301 128),Z7821,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3611,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R Z4747 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1770,(R (R Z5600 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u53 Z2721 53),(R Z7079 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z254,Z3830,Z254,Z254⟩,⟨Z1130,Z4912,Z1130,Z1130⟩,⟨Z1954,(R Z5784 u106 106),Z1954,Z1954⟩,⟨(R u128 Z2890 128),(R Z7283 u46 46),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4112,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5122 u32 32) u96 96) u115 115),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),(R Z6693 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3074 u64 64),(R (R Z7682 u46 46) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z715,(R (R Z4459 u32 32) u96 96),Z715,Z715⟩,⟨(R u77 Z1476 77),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u112 Z2376 112),Z6907,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3675,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z7134 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z322,Z3873,Z322,Z322⟩,⟨Z1163,(R (R Z4983 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z7445,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z541,Z4187,Z541,Z541⟩,⟨Z1326,Z5199,Z1326,Z1326⟩,⟨Z2189,Z6755,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7744 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u77 Z745 77),Z4518,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1520,Z5393,Z1520,Z1520⟩,⟨(R Z2425 u48 48),(R Z6943 u111 111),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3719,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,(R Z4847 u78 78),Z1076,Z1076⟩,⟨(R u68 Z1860 68),(R (R Z5651 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7170 u111 111),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1185,Z5011,Z1185,Z1185⟩,⟨(R Z2024 u111 111),(R Z6220 u46 46),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2940 121),(R Z7476 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4310,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1377 91),Z5249,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2236 u111 111),(R Z6825 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u128 Z3200 128),(R Z7784 u111 111),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4590,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1573,Z5521,Z1573,Z1573⟩,⟨(R u114 Z2597 114),(R Z6997 u46 46),(R u114 Z2597 114),(R u114 Z2597 114)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3583,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u27 27),Z4718,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u65 Z1703 65),Z5585,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z7043,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z214 65),Z3789,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,(R Z4875 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1917 117),(R Z5746 u115 115),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),Z7252,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4080,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1234 u96 96),(R (R Z5060 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2066,(R Z6553 u46 46),Z2066,Z2066⟩,⟨(R u57 Z3010 57),Z7645,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z664,(R (R Z4437 u32 32) u96 96),Z664,Z664⟩,⟨(R u91 Z1423 91),(R Z5303 u115 115),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2287 112),(R Z6875 u111 111),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u128 (R Z3312 u96 96) 128),(R (R Z7827 u46 46) u111 111),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3633,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1788,(R (R Z5606 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u53 Z2726 53),(R Z7103 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3839,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1135,(R Z4932 u115 115),Z1135,Z1135⟩,⟨Z1963,Z5793,Z1963,Z1963⟩,⟨Z2895,(R Z7290 u111 111),Z2895,Z2895⟩⟩,⟨⟨Z493,Z4116,Z493,Z493⟩,⟨Z1288,(R (R Z5126 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 Z3085 128),(R Z7701 u46 46),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z725,(R (R Z4464 u32 32) u96 96),Z725,Z725⟩,⟨(R u77 Z1487 77),(R (R Z5351 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6913 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3690,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1831 4),(R (R Z5628 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7141 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z329,Z3877,Z329,Z329⟩,⟨Z1169,(R (R Z4989 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1986,Z5981,Z1986,Z1986⟩,⟨(R u57 Z2925 57),(R Z7450 u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4204 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,(R (R Z5222 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2200,Z6781,Z2200,Z2200⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7751 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z760,Z4524,Z760,Z760⟩,⟨Z1535,Z5413,Z1535,Z1535⟩,⟨(R u112 Z2493 112),Z6961,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3727,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R Z4851 u78 78),Z1098,Z1098⟩,⟨Z1871,Z5677,Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z7194,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4006 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1198,(R Z5018 u106 106),Z1198,Z1198⟩,⟨(R Z2028 u111 111),(R Z6340 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2947 57),(R Z7486 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4374,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1385 91),Z5259,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2241 u111 111),Z6839,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3232 u64 64),Z7797,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z875,Z4606,Z875,Z875⟩,⟨(R u91 Z1592 91),Z5529,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u114 Z2601 114),(R Z7005 u46 46),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3530,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z895,Z4616,Z895,Z895⟩,⟨(R u91 Z1597 91),Z5539,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7017,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3738,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,(R (R Z4859 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u53 Z1887 53),(R Z5715 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2809 53),Z7200,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4046 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1211,Z5026,Z1211,Z1211⟩,⟨Z2040,Z6425,Z2040,Z2040⟩,⟨(R u57 Z2956 57),Z7567,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u77 Z639 77),(R (R Z4424 u32 32) u96 96),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨(R u91 Z1390 91),(R Z5268 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2252,(R Z6844 u46 46),Z2252,Z2252⟩,⟨(R u128 Z3242 128),Z7806,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R Z4734 u78 78),Z970,Z970⟩,⟨(R Z1735 u50 50),(R (R (R Z5593 u32 32) u96 96) u115 115),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2689 u50 50),Z7051,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z237,Z3806,Z237,Z237⟩,⟨Z1123,(R (R Z4896 u78 78) u115 115),Z1123,Z1123⟩,⟨Z1937,(R Z5760 u106 106),Z1937,Z1937⟩,⟨Z2869,(R Z7268 u46 46),Z2869,Z2869⟩⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,⟨(R u57 Z1253 57),(R (R Z5102 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2076 112),Z6612,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z3037 121),(R Z7656 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R (R (R Z4450 u32 32) u96 96) u115 115),(R (R Z677 u13 13) u46 46),(R (R Z677 u13 13) u46 46)⟩,⟨Z1447,Z5329,Z1447,Z1447⟩,⟨(R (R Z2319 u13 13) u46 46),Z6888,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3331,(R Z7838 u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3642,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z4789 u78 78) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1802,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1802,Z1802⟩,⟨(R u53 Z2735 53),Z7123,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z301,Z3859,Z301,Z301⟩,⟨Z1152,Z4948,Z1152,Z1152⟩,⟨Z1970,Z5813,Z1970,Z1970⟩,⟨(R u128 Z2902 128),Z7428,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4140 u32 32) u96 96),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1302,Z5168,Z1302,Z1302⟩,⟨Z2150,Z6738,Z2150,Z2150⟩,⟨(R u128 Z3096 128),(R (R Z7727 u46 46) u111 111),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u77 Z733 77),Z4470,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1507,Z5369,Z1507,Z1507⟩,⟨Z2416,Z6935,Z2416,Z2416⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R (R (R Z5644 u32 32) u96 96) u115 115),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z7155 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,Z5000,Z1177,Z1177⟩,⟨Z2003,Z6129,Z2003,Z2003⟩,⟨(R u121 Z2930 121),Z7461,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4262 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1368 91),(R (R Z5238 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2215,(R Z6789 u46 46),Z2215,Z2215⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7760 u111 111),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u112 Z791 112),Z4550,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5512 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2498 112),Z6973,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z903 114),Z4638,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1659,Z5551,Z1659,Z1659⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7027 u46 46),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3754,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1108,(R (R Z4866 u78 78) u106 106),Z1108,Z1108⟩,⟨(R u117 Z1903 117),Z5722,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R Z7224 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z384,(R (R Z4070 u32 32) u96 96),Z384,Z384⟩,⟨Z1221,Z5034,Z1221,Z1221⟩,⟨(R Z2054 u48 48),Z6493,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7586,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u77 Z645 77),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1394,(R Z5276 u106 106),Z1394,Z1394⟩,⟨Z2266,Z6851,Z2266,Z2266⟩,⟨(R u128 (R u112 Z3293 112) 128),Z7818,(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R Z4741 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u114 Z1750 114),(R (R Z5597 u32 32) u96 96),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2704 114),Z7073,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨Z1127,(R Z4903 u78 78),Z1127,Z1127⟩,⟨(R Z1948 u46 46),(R (R Z5780 u106 106) u115 115),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2880 u64 64),(R Z7275 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z462,Z4106,Z462,Z462⟩,⟨(R u121 Z1270 121),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6673 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3062,Z7673,Z3062,Z3062⟩⟩,⟨⟨Z712,(R (R Z4456 u32 32) u96 96),Z712,Z712⟩,⟨(R Z1471 u13 13),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u77 Z2330 77),Z6904,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3649,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4817 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1816 u115 115),(R (R Z5617 u32 32) u96 96),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u117 Z2740 117),Z7131,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z306,Z3863,Z306,Z306⟩,⟨Z1158,(R (R Z4980 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1974,(R Z5829 u115 115),Z1974,Z1974⟩,⟨(R u57 Z2914 57),Z7439,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z532,(R Z4171 u115 115),Z532,Z532⟩,⟨Z1314,Z5188,Z1314,Z1314⟩,⟨Z2160,(R Z6745 u111 111),Z2160,Z2160⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7736,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z739,(R Z4514 u106 106),Z739,Z739⟩,⟨Z1517,(R Z5380 u106 106),Z1517,Z1517⟩,⟨Z2420,Z6940,Z2420,Z2420⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3715,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z4841 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R (R Z5648 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7164 u111 111),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3886,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,Z5008,Z1181,Z1181⟩,⟨Z2010,Z6193,Z2010,Z2010⟩,⟨(R u121 Z2935 121),(R Z7471 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4272,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1374 91),(R (R Z5244 u32 32) u96 96),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2224,Z6819,Z2224,Z2224⟩,⟨(R u128 Z3197 128),Z7776,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4558 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1567,(R (R Z5518 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6980,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4696 u115 115),Z917,Z917⟩,⟨(R u65 Z1694 65),Z5562,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R Z7034 u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3784,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R Z4872 u78 78),Z1115,Z1115⟩,⟨(R u117 Z1911 117),Z5729,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2834 117),(R Z7244 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4076,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1231,Z5053,Z1231,Z1231⟩,⟨(R u112 Z2061 112),Z6541,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3000 57),(R Z7601 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z4434 u32 32) u96 96),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨(R Z1418 u27 27),Z5288,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u112 Z2274 112),(R Z6870 u46 46),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u128 (R u112 Z3302 112) 128),(R Z7823 u46 46),(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z4748 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1771,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1771,Z1771⟩,⟨(R u53 Z2722 53),Z7080,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z264,Z3833,Z264,Z264⟩,⟨Z1131,Z4913,Z1131,Z1131⟩,⟨Z1957,(R Z5787 u106 106),Z1957,Z1957⟩,⟨Z2892,(R Z7284 u111 111),Z2892,Z2892⟩⟩,⟨⟨(R Z490 u106 106),Z4113,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5123 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2100 57),Z6716,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3075 u64 64),(R Z7683 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z722,(R (R Z4460 u32 32) u96 96),Z722,Z722⟩,⟨(R u77 Z1479 77),(R (R Z5348 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u112 Z2377 112),Z6909,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3683,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1036 53),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7135,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z323,Z3874,Z323,Z323⟩,⟨Z1164,(R (R (R Z4986 u32 32) u96 96) u115 115),Z1164,Z1164⟩,⟨Z1978,(R Z5866 u115 115),Z1978,Z1978⟩,⟨(R u57 Z2920 57),Z7447,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,Z4192,Z546,Z546⟩,⟨Z1328,Z5200,Z1328,Z1328⟩,⟨Z2194,(R Z6760 u46 46),Z2194,Z2194⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7745 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z756 u111 111),Z4519,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1521 u32 32),Z5394,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R Z2426 u48 48),Z6944,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3721,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1088,(R Z4848 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1862 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7190,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1186,(R Z5012 u106 106),Z1186,Z1186⟩,⟨(R Z2025 u111 111),(R Z6224 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2944 121),(R Z7480 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4369 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1379 91),Z5250,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2237 u111 111),(R Z6826 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3209,(R Z7787 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z849 65),Z4592,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5522 u106 106),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u114 Z2598 114),(R Z6998 u111 111),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z945 91),Z4719,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1706 u113 113),(R (R Z5587 u32 32) u96 96),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2673,Z7044,Z2673,Z2673⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3799,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1119,(R Z4880 u78 78),Z1119,Z1119⟩,⟨Z1919,Z5751,Z1919,Z1919⟩,⟨(R u117 Z2847 117),(R Z7253 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4082 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,Z5072,Z1235,Z1235⟩,⟨(R u112 Z2067 112),(R Z6556 u46 46),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3011 57),Z7646,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z666,(R (R Z4438 u32 32) u96 96),Z666,Z666⟩,⟨(R u91 Z1424 91),(R Z5304 u115 115),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2292 u106 106),(R (R Z6878 u46 46) u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3317,(R Z7833 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3635,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1789,(R (R Z5607 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z7108,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z277,Z3840,Z277,Z277⟩,⟨Z1137,Z4933,Z1137,Z1137⟩,⟨Z1965,Z5794,Z1965,Z1965⟩,⟨(R u128 Z2896 128),Z7413,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z514 u27 27),Z4118,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1290,Z5134,Z1290,Z1290⟩,⟨(R u121 Z2125 121),(R Z6727 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 Z3089 128),(R Z7702 u111 111),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z728 u13 13),(R (R Z4465 u32 32) u96 96),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1495,Z5359,Z1495,Z1495⟩,⟨Z2412,(R Z6914 u111 111),Z2412,Z2412⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3691,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),(R (R Z5629 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7142 u111 111),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z330,Z3878,Z330,Z330⟩,⟨Z1172,(R (R Z4990 u32 32) u96 96),Z1172,Z1172⟩,⟨Z1988,Z5989,Z1988,Z1988⟩,⟨(R u57 Z2926 57),Z7451,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4214 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,(R Z5225 u106 106),Z1336,Z1336⟩,⟨Z2207,Z6782,Z2207,Z2207⟩,⟨Z3158,Z7754,Z3158,Z3158⟩⟩,⟨⟨(R Z779 u32 32),Z4539,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1544,Z5416,Z1544,Z1544⟩,⟨(R u128 (R u112 Z2494 112) 128),Z6964,(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3451⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3729,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1099,(R Z4855 u78 78),Z1099,Z1099⟩,⟨(R u53 Z1874 53),(R Z5698 u115 115),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),Z7195,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4010 u78 78) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),(R Z5019 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2029 u111 111),Z6361,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2949 57),(R Z7508 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4380,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1386 91),Z5260,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2242,Z6840,Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z7800 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z885,Z4608,Z885,Z885⟩,⟨Z1593,(R Z5532 u106 106),Z1593,Z1593⟩,⟨(R u114 Z2602 114),(R Z7006 u111 111),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3531,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u114 Z897 114),Z4618,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u91 Z1598 91),Z5541,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7018 u46 46),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z175,Z3739,Z175,Z175⟩,⟨Z1104,(R (R (R Z4863 u78 78) u106 106) u115 115),Z1104,Z1104⟩,⟨(R u53 Z1888 53),Z5717,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),(R Z7211 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4050,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1212,Z5027,Z1212,Z1212⟩,⟨(R Z2051 u48 48),Z6432,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2973 121),(R Z7574 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4425 u32 32) u96 96),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R u91 Z1391 91),(R Z5269 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2256,(R Z6845 u111 111),Z2256,Z2256⟩,⟨(R u128 Z3244 128),Z7810,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z4737 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1736 u50 50),(R (R Z5594 u32 32) u96 96),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2690 u50 50),Z7070,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z242,Z3809,Z242,Z242⟩,⟨Z1124,(R Z4899 u78 78),Z1124,Z1124⟩,⟨(R Z1945 u46 46),(R Z5764 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2871,(R Z7269 u111 111),Z2871,Z2871⟩⟩,⟨⟨Z453,Z4092,Z453,Z453⟩,⟨(R u57 Z1254 57),Z5106,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,(R Z6620 u111 111),Z2079,Z2079⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7657 u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z705,(R (R Z4453 u32 32) u96 96),Z705,Z705⟩,⟨Z1458,Z5336,Z1458,Z1458⟩,⟨(R (R Z2320 u13 13) u46 46),Z6892,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3337,(R (R Z7843 u46 46) u111 111),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3644,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4795 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1813,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z7124 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z302,Z3860,Z302,Z302⟩,⟨Z1153,Z4950,Z1153,Z1153⟩,⟨Z1971,Z5815,Z1971,Z1971⟩,⟨(R u128 Z2903 128),(R Z7430 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z526,Z4142,Z526,Z526⟩,⟨Z1305,Z5171,Z1305,Z1305⟩,⟨Z2151,Z6739,Z2151,Z2151⟩,⟨(R u128 Z3097 128),(R Z7728 u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u77 Z734 77),Z4478,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1508,(R Z5373 u106 106),Z1508,Z1508⟩,⟨Z2417,Z6936,Z2417,Z2417⟩,Z3388⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3708,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),(R Z4838 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R Z7159 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,Z5003,Z1178,Z1178⟩,⟨Z2004,Z6145,Z2004,Z2004⟩,⟨(R u121 Z2931 121),(R Z7464 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4263 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),(R (R Z5239 u32 32) u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2217,(R Z6790 u111 111),Z2217,Z2217⟩,⟨(R Z3183 u46 46),(R (R Z7763 u46 46) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u112 Z793 112),Z4552,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1551 u78 78),(R (R Z5513 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6976,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z905 114),Z4642,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u1 Z1663 1),Z5555,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z7028 u111 111),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3756,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R (R Z4867 u78 78) u106 106),Z1110,Z1110⟩,⟨(R u117 Z1905 117),Z5723,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2820 53),Z7228,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z387,(R (R Z4071 u32 32) u96 96),Z387,Z387⟩,⟨Z1224,Z5035,Z1224,Z1224⟩,⟨(R Z2055 u48 48),Z6509,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2979 121),Z7591,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z4430 u32 32) u96 96) u106 106),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1409,Z5277,Z1409,Z1409⟩,⟨(R Z2267 u48 48),(R Z6852 u46 46),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u128 (R u112 Z3296 112) 128),(R Z7819 u46 46),(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R Z4742 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1760 u106 106),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u114 Z2706 114),Z7077,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z250,Z3828,Z250,Z250⟩,⟨Z1128,(R (R Z4908 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z1950 u46 46),(R (R Z5781 u106 106) u115 115),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2881 u64 64),(R Z7279 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z464,Z4108,Z464,Z464⟩,⟨(R u121 Z1271 121),(R (R Z5118 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6684,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3072,(R Z7674 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z713,(R (R Z4457 u32 32) u96 96),Z713,Z713⟩,⟨(R Z1472 u13 13),(R (R Z5343 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u77 Z2339 77),Z6905,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3651,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4822 u78 78),Z1023,Z1023⟩,⟨(R Z1817 u115 115),(R (R (R Z5620 u32 32) u96 96) u115 115),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u117 Z2741 117),Z7132,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z316,Z3866,Z316,Z316⟩,⟨Z1161,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1161,Z1161⟩,⟨Z1975,Z5834,Z1975,Z1975⟩,⟨(R u57 Z2916 57),(R Z7441 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4175,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1316,(R (R Z5195 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2161 u46 46),Z6746,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7737 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u77 Z742 77),(R Z4516 u106 106),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1518,(R Z5381 u106 106),Z1518,Z1518⟩,⟨Z2421,Z6941,Z2421,Z2421⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3716,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z4845 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R (R Z5649 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2782 117),(R (R Z7167 u46 46) u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3922 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5009,Z1182,Z1182⟩,⟨Z2016,Z6204,Z2016,Z2016⟩,⟨(R u121 Z2937 121),Z7472,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4274 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R (R Z5245 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2230,Z6823,Z2230,Z2230⟩,⟨(R u128 Z3198 128),(R Z7779 u111 111),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4578 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1568,(R (R Z5519 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6988 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u27 27),(R Z4698 u115 115),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),Z5565,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7038,Z2666,Z2666⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3786,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1116,(R Z4873 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1913 117),Z5730,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2835 117),(R Z7245 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4077,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),Z5054,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2064 112),Z6545,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3001 57),(R Z7639 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4435 u32 32) u96 96),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5289,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u112 Z2275 112),(R Z6871 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7824 u111 111),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R Z4749 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,(R (R Z5604 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u53 Z2724 53),Z7097,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨Z1132,Z4920,Z1132,Z1132⟩,⟨Z1961,(R Z5791 u115 115),Z1961,Z1961⟩,⟨(R u128 Z2893 128),(R (R Z7287 u46 46) u111 111),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4114,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R (R Z5124 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z3083 128),(R Z7685 u111 111),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z723,(R (R Z4461 u32 32) u96 96),Z723,Z723⟩,⟨(R u77 Z1481 77),(R (R Z5349 u32 32) u96 96),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2382,Z6910,Z2382,Z2382⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3684,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2749 117),Z7137,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z327,Z3875,Z327,Z327⟩,⟨Z1165,(R (R Z4987 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1982,Z5871,Z1982,Z1982⟩,⟨(R u57 Z2921 57),Z7448,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4201 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1329,(R Z5203 u115 115),Z1329,Z1329⟩,⟨Z2196,(R Z6761 u111 111),Z2196,Z2196⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7749,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4520,Z758,Z758⟩,⟨Z1531,(R Z5408 u115 115),Z1531,Z1531⟩,⟨(R u112 Z2491 112),(R Z6955 u46 46),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3725,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1090,(R (R Z4849 u78 78) u106 106),Z1090,Z1090⟩,⟨(R u68 Z1863 68),Z5661,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7191,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1189,(R (R Z5016 u106 106) u115 115),Z1189,Z1189⟩,⟨Z2026,Z6309,Z2026,Z2026⟩,⟨(R u121 (R Z2945 u113 113) 121),(R (R Z7483 u46 46) u111 111),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4370 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1381 91),Z5257,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2238 u111 111),Z6829,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3211,(R (R Z7791 u46 46) u111 111),Z3211,Z3211⟩⟩,⟨⟨(R Z859 u113 113),(R Z4602 u115 115),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u91 Z1590 91),Z5523,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u114 Z2599 114),Z7002,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z948 91),Z4720,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1712,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1712,Z1712⟩,⟨Z2674,Z7048,Z2674,Z2674⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3800,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1120,(R Z4881 u78 78),Z1120,Z1120⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u117 Z2848 117),(R Z7254 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4084 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R (R Z5075 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2070 112),(R Z6557 u111 111),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3013 57),Z7647,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z669,(R (R Z4439 u32 32) u96 96),Z669,Z669⟩,⟨(R u91 Z1429 91),(R Z5305 u115 115),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2295,(R Z6879 u46 46),Z2295,Z2295⟩,⟨Z3319,(R Z7834 u111 111),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3637,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4775 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1791,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1791,Z1791⟩,⟨(R u53 Z2729 53),(R Z7114 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3841,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1140,Z4934,Z1140,Z1140⟩,⟨Z1966,Z5795,Z1966,Z1966⟩,⟨Z2898,(R Z7419 u46 46),Z2898,Z2898⟩⟩,⟨⟨Z515,Z4120,Z515,Z515⟩,⟨Z1291,(R Z5153 u106 106),Z1291,Z1291⟩,⟨(R u121 Z2126 121),(R Z6728 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z3090 128),(R Z7708 u46 46),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z729 u13 13),(R (R Z4466 u32 32) u96 96),(R Z729 u13 13),(R Z729 u13 13)⟩,⟨Z1500,(R Z5363 u106 106),Z1500,Z1500⟩,⟨Z2413,Z6915,Z2413,Z2413⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3692,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R Z7149 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z332,Z3879,Z332,Z332⟩,⟨Z1173,Z4991,Z1173,Z1173⟩,⟨Z1995,Z6029,Z1995,Z1995⟩,⟨(R u57 Z2927 57),Z7453,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4220,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,(R (R Z5235 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2210,Z6783,Z2210,Z2210⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7755 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z780 u48 48),Z4540,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5509 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 Z2495 112),Z6965,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3733,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,(R Z4856 u78 78),Z1100,Z1100⟩,⟨(R u53 Z1879 53),(R Z5708 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2806,Z7197,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z367 68),(R Z4013 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),Z5021,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,Z6377,Z2030,Z2030⟩,⟨(R u57 Z2950 57),(R Z7518 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z595,(R Z4382 u106 106),Z595,Z595⟩,⟨(R u91 Z1387 91),(R Z5263 u115 115),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2245,Z6841,Z2245,Z2245⟩,⟨(R Z3234 u64 64),Z7803,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z887 u50 50),Z4610,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1594,Z5533,Z1594,Z1594⟩,⟨(R u114 Z2603 114),Z7009,(R u114 Z2603 114),(R u114 Z2603 114)⟩,Z3506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33588 ok33588)
