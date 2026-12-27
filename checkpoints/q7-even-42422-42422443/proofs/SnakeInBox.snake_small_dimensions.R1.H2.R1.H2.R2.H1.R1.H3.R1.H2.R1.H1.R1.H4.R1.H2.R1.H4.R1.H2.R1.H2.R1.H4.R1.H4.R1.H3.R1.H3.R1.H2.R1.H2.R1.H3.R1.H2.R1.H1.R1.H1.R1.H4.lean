import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 6936804525309719674918) (lf 90117)) (node (lf 122606218076303) (lf 1135026961925505114) (lf 122606218076303) (lf 122606218076303)) (node (lf 47834057990211) (lf 1026919679140855860) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500754985) (lf 1044959919931719728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1384593) (lf 3383707) (lf 1153035866433257532) (lf 1384593)) (node (lf 7046832169) (lf 7600896314765679738910) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 9298086856935755857978) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936145) (lf 7674584201973245181964) (lf 17248936145) (lf 17248936145))) (node (node (lf 11879456911) (lf 837765197128482862) (lf 11879456911) (lf 11879456911)) (node (lf 3959873587) (lf 119852807667756) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1135026961187274842) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 1044957168870948878) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805780631) (lf 138547525812278) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 7896044228741662457902) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020317460381850) (lf 1022418280549646358) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244303) (lf 1153009475872096282) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3375457) (lf 828759094633889840) (lf 1204359)) (node (lf 1335331) (lf 138547391594616) (lf 1335331) (lf 1335331)) (node (lf 8486466157489772093574) (lf 927853678659469366) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 1022424880169648188) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 86870478733342) (lf 1153040265150922822) (lf 13624254603)) (node (lf 3020251147) (lf 7896134291938117009438) (lf 3020251147) (lf 3020251147)) (node (lf 12322920481182758551622) (lf 9298194943326812946490) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1153051262549885104) (lf 5903624714399380570126) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14161191059) (lf 95665565057031) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 981896874993221676) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788998) (lf 1022418279878557708) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072701) (lf 140752387735572) (lf 2072701) (lf 2072701))) (node (node (lf 10671579283) (lf 1135009369000722439) (lf 10671579283) (lf 10671579283)) (node (lf 1040439) (lf 927837188803641390) (lf 1040439) (lf 1040439)) (node (lf 1144036915530088654) (lf 1022435873004388378) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162395) (lf 6789194540624220913696) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1220741) (lf 3211625) (lf 1153040263674527792) (lf 1220741)) (node (lf 88255274378863047984037892) (lf 1134993975837818910) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 1026938369496236086) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1022431477910601798) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 86870345056286) (lf 140753059430504) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 8486529181489698734110) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 981896877006602316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 6789122473134578204686) (lf 2023603) (lf 2023603))) (node (node (lf 12147957909) (lf 1026919677798285319) (lf 12147957909) (lf 12147957909)) (node (lf 3691405335) (lf 1144031961552699436) (lf 3691405335) (lf 3691405335)) (node (lf 122609976533143) (lf 1022418280012775438) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106334) (lf 1153009475603660822) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684894363) (lf 1144026464598868044) (lf 12684894363) (lf 12684894363)) (node (lf 466993) (lf 918833285130797108) (lf 466993) (lf 466993)) (node (lf 1892579) (lf 1044959918857977888) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 846764697050382368) (lf 3522861) (lf 3522861)))) (node (node (node (lf 335877) (lf 3408249) (lf 7969930289725995352120) (lf 335877)) (node (lf 96218610196643) (lf 8412526032412612132894) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698537163) (lf 1144040757645852726) (lf 14698537163) (lf 14698537163)) (node (lf 7449927727) (lf 15235530844) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600770206283894702214) (lf 113258623778860) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781442908838841073806) (lf 1135002771930857516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 9298185947122674466894) (lf 14027448465) (lf 14027448465)) (node (lf 2072821) (lf 828740402936217614) (lf 2072821) (lf 2072821))) (node (node (lf 7895918115861830975622) (lf 113254932594693) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416516248) (lf 8043591159733843034158) (lf 12416516248) (lf 12416516248)) (node (lf 14564384969) (lf 1022413882368851988) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 999907978994302998) (lf 3547567) (lf 3547567))) (node (node (lf 18144022454287) (lf 1144027564110495822) (lf 18144022454287) (lf 18144022454287)) (node (lf 1613893) (lf 8412634130898297126964) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1022418281623388198) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195205) (lf 6789194542823244169252) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3178841) (lf 8560118003799113007142) (lf 548871)) (node (lf 999887088878043278) (lf 1035953267681312868) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 98531217785703672605851654) (lf 1135006070466347060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757367775272) (lf 1022424879901212728) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1646761) (lf 3506559) (lf 122058407903292) (lf 1646761)) (node (lf 12416524455) (lf 8486340030305348829214) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 8486466146488078221370) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919761) (lf 7674674273965792755724) (lf 17248919761) (lf 17248919761))) (node (node (lf 14026940557) (lf 918829990555516974) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 138546787041324) (lf 12550824099) (lf 12550824099)) (node (lf 16443449493) (lf 1135032458745413732) (lf 16443449493) (lf 16443449493)) (node (lf 13872496543863466164280) (lf 6789077440436839301140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 918836587625283642) (lf 12416393365) (lf 12416393365)) (node (lf 8389107757) (lf 837765196256067630) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605901) (lf 1022431474689376278) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178773) (lf 1153022670011826202) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3490145) (lf 7674692308155511570480) (lf 1335435)) (node (lf 11476967587) (lf 1144052852743716988) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 1035940071326974006) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 124807186972732) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 927828393583034398) (lf 140752388145222) (lf 11476885643)) (node (lf 12550791339) (lf 927828392710619166) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945547) (lf 9372080998813587701818) (lf 122609573945547) (lf 122609573945547)) (node (lf 974947) (lf 6493929531958414721038) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1144009971924451374) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 1144026463994478636) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 1022431474018287628) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088513050675216444) (lf 7969687076654419230742) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550627475) (lf 927853678659469317) (lf 12550627475) (lf 12550627475)) (node (lf 3959873583) (lf 8486466139891008454702) (lf 3959873583) (lf 3959873583)) (node (lf 1144036915261587614) (lf 140752723329050) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3195173) (lf 792721501521838112) (lf 3195173) (lf 3195173)))) (node (node (node (lf 122887) (lf 3359083) (lf 1153049059767681072) (lf 122887)) (node (lf 1026913085091496068) (lf 6862972508620426952734) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14564335817) (lf 1144031961552699446) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 1044959921408114758) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 1134993976442454046) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 1035914783767707678) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 9298185946023162839116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 720654011879129102) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 98964099989511) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 1144034160575987756) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1022431474152505358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1148555360443678942) (lf 1153012774138593302) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805747853) (lf 981897977390645326) (lf 10805747853) (lf 10805747853)) (node (lf 4094107681) (lf 1026919677798301748) (lf 4094107681) (lf 4094107681)) (node (lf 57731139018789) (lf 1022413883442593828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 891800693324169248) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598041) (lf 3506553) (lf 972878680756518968) (lf 598041)) (node (lf 1035920284480454790) (lf 9371756724247253647390) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8043708269824413548682) (lf 7600977394952135344186) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958119) (lf 17181728990) (lf 1958119) (lf 1958119))) (node (node (lf 1140973581) (lf 125353386082348) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 918833285130780716) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 9298140915524447191126) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 999902480899211278) (lf 2007221) (lf 2007221))) (node (node (lf 1253401) (lf 117656670355510) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 837765192095285294) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 1022425976996937748) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227913) (lf 1153035863883120662) (lf 3227913) (lf 3227913))) (node (node (lf 2214846479) (lf 1026938371845161046) (lf 2214846479) (lf 2214846479)) (node (lf 11953940559313576148996) (lf 7896134304032744914996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022431475763118118) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162439) (lf 7674674287159932289060) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 999913477626265638) (lf 286739)) (node (lf 2214846489) (lf 1135032459483644004) (lf 2214846489) (lf 2214846489)) (node (lf 127008023060679) (lf 927843783054671926) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257833) (lf 124806918537272) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812045835) (lf 86870344433694) (lf 1153049060572987452) (lf 1812045835)) (node (lf 15637749925) (lf 7600977379558972555294) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 8486484160886587736122) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248886961) (lf 846753701934104588) (lf 17248886961) (lf 17248886961))) (node (node (lf 1204243) (lf 981880385338818606) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 963872580610506796) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154915823764) (lf 1022395190134030348) (lf 134154915823764) (lf 134154915823764)) (node (lf 1024123) (lf 6789122476433113088020) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 963872580610506759) (lf 14564139161) (lf 14564139161)) (node (lf 16980091061) (lf 8043699246124900122670) (lf 16980091061) (lf 16980091061)) (node (lf 122610245099679) (lf 1044959918186889238) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293461) (lf 999917874867535898) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597603) (lf 3391845) (lf 1153029268558086192) (lf 1597603)) (node (lf 12013887651) (lf 837756396002181150) (lf 12013887651) (lf 12013887651)) (node (lf 5973286981) (lf 963883575726948406) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 140754334220348) (lf 1958115) (lf 1958115))) (node (node (lf 42334217674763) (lf 981871589111578654) (lf 140751447752784) (lf 42334217674763)) (node (lf 837765199679471754) (lf 8412679154799943008286) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609573945487) (lf 9298086866831360507980) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 7969669057857863204878) (lf 679987) (lf 679987))) (node (node (lf 1243006692703223812) (lf 918833288956182580) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857885867424759972) (lf 113257751363628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1044959917515800588) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153060609606975676) (lf 6493974572352735019030) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 981896878013235276) (lf 14698373275) (lf 14698373275)) (node (lf 8523309087) (lf 981880384332185646) (lf 8523309087) (lf 8523309087)) (node (lf 5973352481) (lf 1022418281220735008) (lf 5973352481) (lf 5973352481)) (node (lf 3162407) (lf 7305739403486046912544) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3359091) (lf 1153024871048380472) (lf 1171591)) (node (lf 1368103) (lf 783713204634501150) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1135026961187029046) (lf 5302231115) (lf 5302231115)) (node (lf 2072813) (lf 1044959922079203408) (lf 2072813) (lf 2072813))) (node (node (lf 81605370723245044522893318) (lf 95666437472300) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524510375) (lf 9372080983420424912926) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436465225) (lf 9372081008709192351820) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157))) (node (node (lf 84022336846697872777953286) (lf 1144013270325116980) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 66524279136297) (lf 1144039658134208556) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 1044959917650018318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 828744800982728726) (lf 3195139) (lf 3195139))) (node (node (lf 846764701211852940) (lf 1035941173053407310) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1597507) (lf 7600896326860307644468) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 1022425978070679588) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 999913477223612448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253511) (lf 3375485) (lf 122058139467832) (lf 1253511)) (node (lf 2751782949) (lf 963857187447685150) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140421) (lf 918836586618650682) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 7674485122781442850828) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 138547391594540) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 1026919677798285356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761491) (lf 9298194958719975735382) (lf 1761491) (lf 1761491)) (node (lf 8121147479) (lf 1153030365788028942) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972893719) (lf 125353251864630) (lf 5972893719) (lf 5972893719)) (node (lf 1126003273486385306) (lf 981880382318624814) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584816600607743361050) (lf 1044959918052671508) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 122055857766422) (lf 3178765) (lf 3178765))) (node (node (lf 2080563215) (lf 1135024762902249558) (lf 2080563215) (lf 2080563215)) (node (lf 15369543875) (lf 8043744285419708792884) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 1044959919260631078) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 7674692301558441803812) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 140752387883046) (lf 1204357)) (node (lf 270353) (lf 1144039658738401380) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 1035930175722176566) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 1044959920468590648) (lf 909421) (lf 909421))) (node (node (lf 2885902347) (lf 810734803405406238) (lf 140750642446404) (lf 2885902347)) (node (lf 1400875) (lf 8486421095098641645598) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8486529196882861523002) (lf 1695823) (lf 1695823)) (node (lf 1153052362330144944) (lf 1153035863212032012) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1812127763) (lf 1026916381612605486) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 102262634922028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1022405085738827788) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 1153024868632461332) (lf 2072827) (lf 2072827))) (node (node (lf 10404224882845061103626) (lf 1026922978548154426) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 483359) (lf 7896134300734210031662) (lf 483359) (lf 483359)) (node (lf 140202699579599) (lf 1022420479841370138) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227927) (lf 1153049058291286042) (lf 3227927) (lf 3227927)))) (node (node (node (lf 172037) (lf 3359079) (lf 936845485690978352) (lf 172037)) (node (lf 29140078370853) (lf 981871586225520670) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159881) (lf 113257751363638) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 124807723843652) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 1026907583170199559) (lf 140751984623704) (lf 9887797121270329483268)) (node (lf 33538393350157) (lf 9371909846634584522782) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609439662223) (lf 963882478497087564) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007251) (lf 1153003977508569102) (lf 2007251) (lf 2007251))) (node (node (lf 10268876947) (lf 963869285364187188) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 1026938369496236076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1022405085873045518) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953199) (lf 7969714098252183502870) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 120409073868947) (lf 112159246712908) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523210783) (lf 9298194936729743179822) (lf 8523210783) (lf 8523210783)) (node (lf 193519952724000) (lf 1022431475360464928) (lf 193519952724000) (lf 193519952724000)) (node (lf 3309863) (lf 999900283083882528) (lf 3309863) (lf 3309863)))) (node (node (node (lf 139271) (lf 3506547) (lf 7969885253729721565240) (lf 139271)) (node (lf 88858040197222780681601030) (lf 6862999530218191224862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 1135032458745249846) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 1044959922616074328) (lf 16980484301) (lf 16980484301))) (node (node (lf 113810124955787) (lf 8925921324) (lf 113810124955787) (lf 113810124955787)) (node (lf 96218744414351) (lf 963865983540641836) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 9371909873022863589454) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 7674638246268285353998) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546408279781031942) (lf 102258474139655) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716906541208) (lf 810743594062610478) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401625) (lf 1022401787740766228) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 999902481436082198) (lf 3416479) (lf 3416479))) (node (node (lf 103364428988556) (lf 1135020364721520718) (lf 103364428988556) (lf 103364428988556)) (node (lf 13624713411) (lf 9297996781644673400884) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 124809469263908) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3350935) (lf 122056528855072) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3473789) (lf 999907981544439868) (lf 1253509)) (node (lf 3288670245) (lf 86869472100382) (lf 3288670245) (lf 3288670245)) (node (lf 59929625468941) (lf 8043708259921224646714) (lf 59929625468941) (lf 59929625468941)) (node (lf 17114718383) (lf 1153006176397639692) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 810743599498428462) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 102258474139692) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1026940569861783642) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 999917874062229518) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825475609) (lf 8926462006) (lf 3825475609) (lf 3825475609)) (node (lf 4094124085) (lf 1135002771930923054) (lf 4094124085) (lf 4094124085)) (node (lf 120410684874907) (lf 1022405086409916438) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7674566195271317061658) (lf 3293453) (lf 3293453))) (node (node (lf 88521357582479) (lf 1035947769988956250) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 981883682867068980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 1022431476434206768) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457359) (lf 140748494962724) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 7674674288259443916838) (lf 155653)) (node (lf 122606218043535) (lf 1144034161046044762) (lf 122606218043535) (lf 122606218043535)) (node (lf 56630151012419) (lf 9371972909123995729972) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500738601) (lf 140752723509296) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1646737) (lf 3408255) (lf 972880879779774524) (lf 1646737)) (node (lf 7046897705) (lf 7896044219945569435678) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 9371873833230728282170) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040730801) (lf 1153011673955860492) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940559) (lf 837765192095219719) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 125351036895276) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 1144034160576233562) (lf 14564352197) (lf 14564352197)) (node (lf 16577781975) (lf 140752387686414) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 139646903238710) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 8043618181331607306286) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956382669815962) (lf 1022420479572934678) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 1153018271965249562) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3408225) (lf 999900284157624368) (lf 1335431)) (node (lf 2617548835) (lf 138547525812344) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 963882476215304246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1022425979681292348) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 837756401035460638) (lf 122059078991942) (lf 10403045515)) (node (lf 3154468899) (lf 8043708244528061857822) (lf 3154468899) (lf 3154468899)) (node (lf 12322785372643846045710) (lf 9371981919621785370682) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 974965) (lf 1153002877996924942) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 1135002772535476270) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 1026932871938015276) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788950) (lf 1022420478901846028) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727329366109) (lf 5903651740395191353366) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671579275) (lf 1135009369739460666) (lf 10671579275) (lf 10671579275)) (node (lf 385055) (lf 9298086850338686091310) (lf 385055) (lf 385055)) (node (lf 1004422578034032798) (lf 124804905271322) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195163) (lf 6936768493214165762080) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1351813) (lf 3260777) (lf 122057602596912) (lf 1351813)) (node (lf 88255274414891845003001860) (lf 1144001175226777630) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 1035945568885194806) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 1022435875957178438) (lf 8389501029) (lf 8389501029))) (node (node (lf 43432789811215) (lf 86869471903751) (lf 43432789811215) (lf 43432789811215)) (node (lf 90673421238057828838834188) (lf 1026907584512950302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 9298140910026889052236) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 6936696425724523053070) (lf 2056419) (lf 2056419))) (node (node (lf 1253525) (lf 1035926879268028468) (lf 1253525) (lf 1253525)) (node (lf 3691307031) (lf 1026940568519524396) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068439) (lf 1022420479036063758) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153061709118619886) (lf 6936723451720333836310) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10403094669) (lf 963883578881130574) (lf 10403094669) (lf 10403094669)) (node (lf 466977) (lf 927840484519755828) (lf 466977) (lf 466977)) (node (lf 1859779) (lf 140752723378208) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 999902482107170848) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3424633) (lf 936849883737489464) (lf 204817)) (node (lf 127005338427555) (lf 8486313008707584557086) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 138546787582006) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 127558583386204) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600842263877932630150) (lf 117656804573228) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071953480082866318) (lf 1144009971319816236) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14027432137) (lf 9298194954321929224270) (lf 14027432137) (lf 14027432137)) (node (lf 16980549813) (lf 999900281875922958) (lf 16980549813) (lf 16980549813))) (node (node (lf 963853893275631750) (lf 113258623778870) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 810743598491795502) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564384921) (lf 1022418280415428628) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 1153030366324899862) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 981902375437156438) (lf 2214846491) (lf 2214846491)) (node (lf 55530505150531) (lf 918833288083767348) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273252903) (lf 1022420480646676518) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227973) (lf 1153018272636338212) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3211609) (lf 1153022670817132582) (lf 155659)) (node (lf 999887088878010510) (lf 125353252028516) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 98531217821732469624815622) (lf 1144013269855305780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757233557544) (lf 1022425979412856888) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7379454317793767374980) (lf 126452897726469) (lf 1044938474623041596) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 837756400163045406) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 963872582892437562) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248919729) (lf 7969822179145682452492) (lf 17248919729) (lf 17248919729))) (node (node (lf 11879587985) (lf 927837185984806919) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 139646432886828) (lf 12550824083) (lf 12550824083)) (node (lf 16443285653) (lf 9372081021903331885156) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466033208) (lf 7674521155976508391444) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563877013) (lf 927843786880041018) (lf 14563877013) (lf 14563877013)) (node (lf 68723570810925) (lf 9297996778346138517550) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389369933) (lf 1022435872735952918) (lf 8389369933) (lf 8389369933)) (node (lf 3195157) (lf 1153024869035114522) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3514795) (lf 846773493143404592) (lf 1597579)) (node (lf 12013838499) (lf 1144052852877934716) (lf 12013838499) (lf 12013838499)) (node (lf 5973286983) (lf 112158239719478) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 124809469460540) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 927828393717252126) (lf 999917878491414608) (lf 13624369291)) (node (lf 11745452171) (lf 9298086841542593069086) (lf 11745452171) (lf 11745452171)) (node (lf 114912858300559) (lf 7896134317226884448332) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 6789077437138304417806) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 98964972421172) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 981897974504865836) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 1022435872064864268) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050138345532) (lf 693636812161368086) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14698111123) (lf 927853678659469319) (lf 14698111123) (lf 14698111123)) (node (lf 3959873567) (lf 963865985822670894) (lf 3959873567) (lf 3959873567)) (node (lf 6241853521) (lf 1022407286104293408) (lf 6241853521) (lf 6241853521)) (node (lf 3227941) (lf 999895885037305888) (lf 3227941) (lf 3227941)))) (node (node (node (lf 188423) (lf 3457387) (lf 7674692312553558081592) (lf 188423)) (node (lf 8412526037914533249156) (lf 7527055295275178770462) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1026940568519524406) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 1022435876628267088) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 1134993976576671774) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719375) (lf 9298194927933650157598) (lf 3288719375) (lf 3288719375)) (node (lf 1712209) (lf 9371972922318135263308) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 999887087736193038) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 98965107179572) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136309) (lf 1035953265466703916) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571222) (lf 1022435872199081998) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067261) (lf 1153018271696814102) (lf 17249067261) (lf 17249067261))) (node (node (lf 12684894357) (lf 981897977524863054) (lf 12684894357) (lf 12684894357)) (node (lf 4094042145) (lf 98964100005940) (lf 4094042145) (lf 4094042145)) (node (lf 107598678076773038304280644) (lf 1022418281489170468) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 999907979665391648) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3539321) (lf 999917876880801848) (lf 79791760605869320014184452)) (node (lf 1035923583082487942) (lf 837756396002263070) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 7896125300132025040954) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 17181925598) (lf 2089199) (lf 2089199))) (node (node (lf 2214731791) (lf 126452763508780) (lf 2214731791) (lf 2214731791)) (node (lf 3288719405) (lf 927840484519739436) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 8486529212276024311894) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 1153024868229808142) (lf 2023543) (lf 2023543))) (node (node (lf 1677910037) (lf 117656804573238) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648939) (lf 918829986595913774) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 1022431474555158548) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260681) (lf 972859989058846742) (lf 3260681) (lf 3260681))) (node (node (lf 17044242358287) (lf 1035945571099918422) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953940561512800755716) (lf 8043708256622689763380) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108608413863) (lf 1022435873809694758) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 7969822192339821985828) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 1153035864956862502) (lf 548899)) (node (lf 2214846481) (lf 1144039658134208517) (lf 2214846481) (lf 2214846481)) (node (lf 118211393151171) (lf 963872580610506806) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638241481) (lf 101163324899384) (lf 15638241481) (lf 15638241481))) (node (node (lf 2885787659) (lf 86870478651422) (lf 891820484533469252) (lf 2885787659)) (node (lf 12416589993) (lf 7896125284738862252062) (lf 12416589993) (lf 12416589993)) (node (lf 1062963875027697804) (lf 981886981401952314) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15638077617) (lf 1153024868095590412) (lf 15638077617) (lf 15638077617))) (node (node (lf 1543675923) (lf 1026916379263352837) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 981886979388424236) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070428668052) (lf 1022398488668962828) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1040507) (lf 1153009475469443092) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 963872583899070522) (lf 1269787) (lf 1269787)) (node (lf 138551150198964) (lf 918829989548884014) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699612367) (lf 140752723296278) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326229) (lf 1153040262198132762) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3424613) (lf 999907980739133488) (lf 7158066364012550996100)) (node (lf 1351717) (lf 918821190502809630) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 981897974504865846) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 1022425980218163268) (lf 1958091) (lf 1958091))) (node (node (lf 9887652990688889487364) (lf 981871589245796382) (lf 1044957173300133968) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 8486466131094915432478) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439695047) (lf 9371873843126332932172) (lf 122609439695047) (lf 122609439695047)) (node (lf 111830139851395718072385586) (lf 675618015605342222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 918833289090400308) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759956) (lf 1135020364117164076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 140752723214348) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548161054703804) (lf 6789122477532624715798) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 102815008776339) (lf 1026932874287022156) (lf 102815008776339) (lf 102815008776339)) (node (lf 3691372575) (lf 9298140893534214635566) (lf 3691372575) (lf 3691372575)) (node (lf 193520221225040) (lf 1022420480244023328) (lf 193520221225040) (lf 193520221225040)) (node (lf 3211559) (lf 7674674284960909033504) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3391859) (lf 7674728341350577111096) (lf 1237127)) (node (lf 56628540153895) (lf 9297942726354516951070) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107537483) (lf 1144034160575987766) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 140752723771472) (lf 1941709) (lf 1941709))) (node (node (lf 113810124972175) (lf 95666571690028) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318524510351) (lf 810743593928343596) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465169) (lf 8412679181188222074958) (lf 5436465169) (lf 5436465169)) (node (lf 8389599349) (lf 7305658328797149446158) (lf 8389599349) (lf 8389599349))) (node (node (lf 84023517438318590189256710) (lf 1144013270459334708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639541) (lf 1135033558256893996) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 140752723230734) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 999900282412793878) (lf 3227907) (lf 3227907))) (node (node (lf 87971266199692) (lf 113258624122958) (lf 87971266199692) (lf 87971266199692)) (node (lf 4765294659) (lf 7896044232040197341236) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1022431475628900388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 1153035864554209312) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384583) (lf 3391869) (lf 140749837140024) (lf 1384583)) (node (lf 3288670247) (lf 981871586225602590) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 9298077849736501100602) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 1152999579327774732) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 139646903238700) (lf 3288473613) (lf 3288473613)) (node (lf 11879702697) (lf 98964099989548) (lf 11879702697) (lf 11879702697)) (node (lf 1794259) (lf 1135024762164019286) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 936826793993306126) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 125353386082358) (lf 2214797333) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 1026916379263418414) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388194831515674) (lf 140752723279892) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 140747555438614) (lf 3195149) (lf 3195149))) (node (node (lf 88521357615255) (lf 1144031962157006934) (lf 88521357615255) (lf 88521357615255)) (node (lf 13758963909) (lf 963869284357554228) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 1022418282294476848) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 999902482375606308) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 6936804530807277813808) (lf 1335429)) (node (lf 10805829785) (lf 126452897874022) (lf 10805829785) (lf 10805829785)) (node (lf 7896134315035445444742) (lf 102262634922038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 140749837197368) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 86865042718725) (lf 140752388128836) (lf 9597722763)) (node (lf 3154485291) (lf 918821193455861790) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 9298185936127558189114) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986469257216176) (lf 140746884349964) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10134659219) (lf 1035923580733145134) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1135009369000722476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48934106488855) (lf 1022407284762116108) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 1153035863748902932) (lf 2089211) (lf 2089211))) (node (node (lf 10404368998033136959498) (lf 1026922978682372154) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1040443) (lf 8043708253324154880046) (lf 1040443) (lf 1040443)) (node (lf 122609976598687) (lf 1022424877887946778) (lf 122609976598687) (lf 122609976598687)) (node (lf 3277079) (lf 6789140497428692369440) (lf 3277079) (lf 3277079)))) (node (node (node (lf 303109) (lf 3408231) (lf 999913478297354288) (lf 303109)) (node (lf 55528894308389) (lf 1026907583170314270) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 1135020364117164086) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 124809469526084) (lf 2056363) (lf 2056363))) (node (node (lf 13758472331) (lf 1026907585519583262) (lf 140752388292696) (lf 13758472331)) (node (lf 33538124849165) (lf 8412697169198452523038) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 9298122895628379537484) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007219) (lf 5903651735997144842254) (lf 2007219) (lf 2007219))) (node (node (lf 12147925139) (lf 981883683739484212) (lf 12147925139) (lf 12147925139)) (node (lf 3825655847) (lf 1035945568885194796) (lf 3825655847) (lf 3825655847)) (node (lf 122609976631447) (lf 1022407284896333838) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304358953183) (lf 720658409925640214) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8043618172539877081226) (lf 1135019265209892940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499769) (lf 1135002771931463726) (lf 499769) (lf 499769)) (node (lf 827491) (lf 1022435873407041568) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 1153022670414479392) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204807) (lf 3539315) (lf 891813887463702584) (lf 204807)) (node (lf 88859811084653856798556166) (lf 7600869293167915466782) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 1144039658134208566) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 140751984681048) (lf 1957999) (lf 1957999))) (node (node (lf 113811198697611) (lf 9060139052) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403384938639) (lf 981880382318559276) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 8412697195586731589710) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 999895883829346318) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171548823) (lf 102263641554998) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416614568) (lf 6862999539014284247086) (lf 12416614568) (lf 12416614568)) (node (lf 8120901705) (lf 1022405086275698708) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 1153024868766679062) (lf 3449251) (lf 3449251))) (node (node (lf 103364831641740) (lf 1135020364855738446) (lf 103364831641740) (lf 103364831641740)) (node (lf 13624729795) (lf 9371783757939645825076) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1044959919126413348) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522881) (lf 140748226527264) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384581) (lf 3506557) (lf 1153030368875036732) (lf 1384581)) (node (lf 3825541157) (lf 1134993975837900830) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 8412643141396086767674) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040714415) (lf 6789122472035066576908) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 95666437537838) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 112155286749228) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 9298185953719744233562) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 1153040261392826382) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959257) (lf 8053506055) (lf 5972959257) (lf 5972959257)) (node (lf 4094124077) (lf 1144009971319881774) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331868874) (lf 1022407285433204758) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326221) (lf 7969714100451206758426) (lf 3326221) (lf 3326221))) (node (node (lf 122606352326807) (lf 1035947770123173978) (lf 122606352326807) (lf 122606352326807)) (node (lf 1630279) (lf 9298140896832749518900) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1022435874480783408) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 6789194543922755797030) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90119) (lf 3473751) (lf 7969822193439333613606) (lf 90119)) (node (lf 720663361889681550) (lf 1144034161180262490) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 56630687948871) (lf 1035926878395613236) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 140754334122032) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1384601) (lf 3441023) (lf 999917877149237308) (lf 1384601)) (node (lf 11342766245) (lf 8043618172535514284062) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 8043744288718243676218) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919785) (lf 1153018271025725452) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805715085) (lf 837765197262700590) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 126450682740780) (lf 12148170915) (lf 12148170915)) (node (lf 16443449541) (lf 9372081016405773746266) (lf 16443449541) (lf 16443449541)) (node (lf 66527500640313) (lf 1153049057485979662) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563877015) (lf 139647037456438) (lf 14563877015) (lf 14563877015)) (node (lf 4094074925) (lf 8412553062806469427246) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 1022424877619511318) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 6936804518712649908250) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3440993) (lf 8560118009296671146032) (lf 1597575)) (node (lf 2886000675) (lf 139646903238776) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 981896874993221686) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1022431477239513148) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 837756401169678366) (lf 140750776664134) (lf 11476787339)) (node (lf 3959808043) (lf 8412643126002923978782) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551566) (lf 1135009369001230394) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958563) (lf 5682272792713718054926) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 1135002772669693998) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 112158239719468) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713690646) (lf 1022424876948422668) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 14020088513050675347548) (lf 6789095455934860443670) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550660251) (lf 1144016568389681159) (lf 12550660251) (lf 12550660251)) (node (lf 1040431) (lf 8043744282121173909550) (lf 1040431) (lf 1040431)) (node (lf 1144036915530088606) (lf 124809469181978) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244315) (lf 7674638256163890004000) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1613957) (lf 3309929) (lf 140749300269104) (lf 1613957)) (node (lf 125906229436579) (lf 6641611579735509680158) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 117655797940278) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 124807858061382) (lf 7315693645) (lf 7315693645))) (node (node (lf 43432789794827) (lf 86870479274014) (lf 43432789794827) (lf 43432789794827)) (node (lf 1433647) (lf 9298185920734395400222) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297806) (lf 9371927886321861476428) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 7674566188674247294990) (lf 2056403) (lf 2056403))) (node (node (lf 12147957909) (lf 1035926879402246196) (lf 12147957909) (lf 12147957909)) (node (lf 93696104703966975552176150) (lf 119854821228588) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1022424877082640398) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619870) (lf 7674593214670058078230) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 12684845205) (lf 963883575726948359) (lf 12684845205) (lf 12684845205)) (node (lf 401441) (lf 963869282075590708) (lf 401441) (lf 401441)) (node (lf 1859747) (lf 140754333990944) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 1153024869437767712) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335889) (lf 3449251) (lf 999913478834225208) (lf 335889)) (node (lf 783718705347707014) (lf 810734802398773278) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504387) (lf 139646433427510) (lf 14698504387) (lf 14698504387)) (node (lf 8523735087) (lf 17181728860) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600842271574581174406) (lf 119855693643820) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1071953480082833550) (lf 98959670804524) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027432081) (lf 1135020364117508174) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 1153022669206519822) (lf 2007269) (lf 2007269))) (node (node (lf 963857191877664902) (lf 113254932594695) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1531963) (lf 9297969756748374245422) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 1022420479438716948) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 936831192039817238) (lf 3178761) (lf 3178761))) (node (node (lf 18144022421519) (lf 981902375571374166) (lf 18144022421519) (lf 18144022421519)) (node (lf 11953832472922519257092) (lf 9298077846437966217268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65427854647335) (lf 1022424878693253158) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260741) (lf 6936804524210208047140) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286731) (lf 3227993) (lf 1153024869840420902) (lf 286731)) (node (lf 999886538786652302) (lf 125352379449351) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821735768226848774) (lf 9372080995515052818484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257893) (lf 1022431476971077688) (lf 15638257893) (lf 15638257893))) (node (node (lf 1138699) (lf 9060679685) (lf 140750105575484) (lf 1138699)) (node (lf 11879653541) (lf 9297996769550045495326) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697860) (lf 9298122885732774887482) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906513073) (lf 828739303424589836) (lf 15906513073) (lf 15906513073))) (node (node (lf 14027071633) (lf 927837189810274350) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 918836583665713196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134154915823812) (lf 1135033558257041510) (lf 134154915823812) (lf 134154915823812)) (node (lf 13872496543862660726840) (lf 1153003977911222292) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416458905) (lf 963872580610506757) (lf 12416458905) (lf 12416458905)) (node (lf 12685107381) (lf 9371783754641110941742) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099727) (lf 124804636835862) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227925) (lf 1153029267081691162) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335443) (lf 3539297) (lf 999902483180912688) (lf 1335443)) (node (lf 11476983971) (lf 810734797835304990) (lf 11476983971) (lf 11476983971)) (node (lf 7047028807) (lf 1135019264605519926) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1044959920737026108) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 963857190602063902) (lf 1153040265822011472) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 9371873817837565493278) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945543) (lf 8043708269816829296716) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 6936651389728249266190) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 98965106638900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 1026933971449659436) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 124803965747212) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 999883789738131478) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627467) (lf 927853682484691020) (lf 12550627467) (lf 12550627467)) (node (lf 8523309111) (lf 9298122879135705120814) (lf 8523309111) (lf 8523309111)) (node (lf 6241853473) (lf 1022408385615937568) (lf 6241853473) (lf 6241853473)) (node (lf 3260709) (lf 1153018272367902752) (lf 3260709) (lf 3260709)))) (node (node (node (lf 319495) (lf 3285391) (lf 846777891189915704) (lf 319495)) (node (lf 1026919682161262724) (lf 7895990176750040891422) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143177) (lf 1035947767908483126) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 124808529150032) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 1144001175697211422) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3154468879) (lf 1134993975838441502) (lf 3154468879) (lf 3154468879)) (node (lf 44535523156041) (lf 9298194953222417596492) (lf 44535523156041) (lf 44535523156041)) (node (lf 1728691) (lf 8560009904213916385294) (lf 1728691) (lf 1728691))) (node (node (lf 30238650327059) (lf 1135006071070359604) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655849) (lf 125352379449388) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 124804099964942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249059068) (lf 6936804516513626652694) (lf 17249059068) (lf 17249059068))) (node (node (lf 12684894349) (lf 1026933973664432206) (lf 12684894349) (lf 12684894349)) (node (lf 3825606689) (lf 1135006070465806388) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280612) (lf 1022420480512458788) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 1153030366995988512) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1106053) (lf 3187075) (lf 8560262128882793775160) (lf 1106053)) (node (lf 1035923583015338118) (lf 918821190502891550) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 8043699252721969889338) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 140753059471464) (lf 1958095) (lf 1958095))) (node (node (lf 3288473615) (lf 8926461996) (lf 3288473615) (lf 3288473615)) (node (lf 3288703017) (lf 963869282075574316) (lf 3288703017) (lf 3288703017)) (node (lf 6107586627) (lf 9298185951520720978006) (lf 6107586627) (lf 6107586627)) (node (lf 8523817079) (lf 882783598464761870) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214797335) (lf 119855693643830) (lf 2214797335) (lf 2214797335)) (node (lf 1126003273486450858) (lf 927837185984872494) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12765696388745191374874) (lf 124804502618132) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293449) (lf 999917874599100438) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 117656804851798) (lf 2080595991) (lf 2080595991)) (node (lf 13490495683) (lf 927840487338524724) (lf 13490495683) (lf 13490495683)) (node (lf 131407143297191) (lf 124805710577702) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 828752497564123172) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 972868785151868966) (lf 77978150488493595035746308)) (node (lf 270367) (lf 1144039658604183652) (lf 270367) (lf 270367)) (node (lf 127007486173379) (lf 981886979388424246) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638241449) (lf 122058139525176) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033271307) (lf 783713205641134110) (lf 936856480807256132) (lf 5033271307)) (node (lf 15637815465) (lf 8043699237328807100446) (lf 15637815465) (lf 15637815465)) (node (lf 1062962225558880396) (lf 9298140900131284402234) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248690353) (lf 7674728317161321299980) (lf 17248690353) (lf 17248690353))) (node (node (lf 1812111379) (lf 1026916381478387758) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 1026922976333217836) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154513055892) (lf 1022399588180606988) (lf 134154513055892) (lf 134154513055892)) (node (lf 1007707) (lf 1153018271562596372) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 981886982274367546) (lf 50031738740763) (lf 50031738740763)) (node (lf 483383) (lf 9298077843139431333934) (lf 483383) (lf 483383)) (node (lf 122610245034143) (lf 1022405086678351898) (lf 122610245034143) (lf 122610245034143)) (node (lf 3162391) (lf 140747823874074) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3457381) (lf 1153030368069730352) (lf 1089541)) (node (lf 29140078338083) (lf 927828389891768350) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 1026933971449659446) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1022431477776384068) (lf 1958059) (lf 1958059))) (node (node (lf 9887797105876965343236) (lf 1026907583170199557) (lf 140752388227152) (lf 9887797105876965343236)) (node (lf 33538393350181) (lf 963857189729648670) (lf 33538393350181) (lf 33538393350181)) (node (lf 113813078204559) (lf 8043744298613848326220) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023669) (lf 999881590177972238) (lf 2023669) (lf 2023669))) (node (node (lf 1243022085866012676) (lf 927840488210939956) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002839869819446395028) (lf 1144027563506122796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1022398488803180558) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 6936696430122569564182) (lf 2089087) (lf 2089087))) (node (node (lf 102815008776331) (lf 1035940073541779532) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523276335) (lf 1026916380605972526) (lf 8523276335) (lf 8523276335)) (node (lf 193520221224992) (lf 1022424878290599968) (lf 193520221224992) (lf 193520221224992)) (node (lf 3227943) (lf 7969822190140798730272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3424627) (lf 882806688208945208) (lf 1368199)) (node (lf 56628540137507) (lf 9371729702649489375262) (lf 56628540137507) (lf 56628540137507)) (node (lf 6107553867) (lf 1035953265466703926) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 124809066020952) (lf 16980484325) (lf 16980484325))) (node (node (lf 113811198713999) (lf 98964972404780) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524477583) (lf 95661135872044) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448841) (lf 963883578008715342) (lf 5436448841) (lf 5436448841)) (node (lf 8121131109) (lf 999890386271125518) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517546404981246148614) (lf 102258474139653) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279119913) (lf 138546787581996) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973401673) (lf 140754333843470) (lf 5973401673) (lf 5973401673)) (node (lf 3260675) (lf 1153022669743390742) (lf 3260675) (lf 3260675))) (node (node (lf 103364831690900) (lf 113257751363591) (lf 103364831690900) (lf 103364831690900)) (node (lf 5570601027) (lf 8486340042399976734772) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229124) (lf 1022435873675477028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 999917875270189088) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646727) (lf 3416479) (lf 140752388030520) (lf 1646727)) (node (lf 3825541159) (lf 1026907583170396190) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 9371864826031473524794) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 1153002877862707212) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 139647037456428) (lf 5435957261) (lf 5435957261)) (node (lf 11879702673) (lf 1135006070465789996) (lf 11879702673) (lf 11879702673)) (node (lf 1728707) (lf 1144031961552978006) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 999913476015652878) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410069) (lf 126452763508790) (lf 3825410069) (lf 3825410069)) (node (lf 1126002723126591642) (lf 1035923578652377134) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 140754333892628) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 140752387751958) (lf 3244301) (lf 3244301))) (node (node (lf 88521357615247) (lf 1026940570734198874) (lf 88521357615247) (lf 88521357615247)) (node (lf 15369576645) (lf 9298122882434240004148) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 1022420481317765168) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359055) (lf 1153024869706203172) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 7674674293757002055728) (lf 1597573)) (node (lf 10805829777) (lf 1135033558995271782) (lf 10805829777) (lf 10805829777)) (node (lf 8486430125394151096454) (lf 1135009369000722486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 140752723574840) (lf 909387) (lf 909387))) (node (node (lf 10403029131) (lf 86870344515614) (lf 999913479773749318) (lf 10403029131)) (node (lf 3020251171) (lf 9298077834343338311710) (lf 3020251171) (lf 3020251171)) (node (lf 43435743043599) (lf 9371972912422530613306) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153052362329948336) (lf 140752387670028) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 10403094675) (lf 1035923580867362862) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1144016568389681196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 1022408384273760268) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056411) (lf 1153040261795479572) (lf 2056411) (lf 2056411))) (node (node (lf 10404369013426501148690) (lf 1035930177937129530) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 450607) (lf 8412643134799017001006) (lf 450607) (lf 450607)) (node (lf 140202699579551) (lf 1022425977399590938) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293463) (lf 738678305993293856) (lf 3293463) (lf 3293463)))) (node (node (node (lf 565253) (lf 3457383) (lf 1153035865627951152) (lf 565253)) (node (lf 55528894341157) (lf 1035914782559272990) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 1144027563506122806) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 1044959921273897028) (lf 1663147) (lf 1663147))) (node (node (lf 13758505101) (lf 1035914784774340638) (lf 17181687900) (lf 13758505101)) (node (lf 59926403915789) (lf 981871588239163422) (lf 59926403915789) (lf 59926403915789)) (node (lf 131406606491791) (lf 9371909871923351961676) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023651) (lf 1153006176531857422) (lf 2023651) (lf 2023651))) (node (node (lf 1220755) (lf 981883683873701940) (lf 1220755) (lf 1220755)) (node (lf 3825655831) (lf 117655797940268) (lf 3825655831) (lf 3825655831)) (node (lf 118211661586583) (lf 1022408384407977998) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887647) (lf 999887088273063958) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797013) (lf 1135019265344110668) (lf 10805797013) (lf 10805797013)) (node (lf 499761) (lf 9372080992216517935150) (lf 499761) (lf 499761)) (node (lf 843875) (lf 124805307924512) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 7674692299359418548256) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335879) (lf 3252619) (lf 999907981276004408) (lf 335879)) (node (lf 88859811120682653817520134) (lf 7896017198347805163550) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 126451891093558) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 140752723837016) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198828687) (lf 102263641554988) (lf 113811198828687) (lf 113811198828687)) (node (lf 792729753094504590) (lf 1026916379263352876) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912858316945) (lf 9298140911126400680014) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564533) (lf 1153018271159943182) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 112159112134710) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416614552) (lf 7600869301964008489006) (lf 12416614552) (lf 12416614552)) (node (lf 8120901657) (lf 1022407285298987028) (lf 8120901657) (lf 8120901657)) (node (lf 3482023) (lf 1153029266813255702) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1144027563976278094) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 7896125296833490157620) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 140752723410980) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 140752387833888) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3539325) (lf 7969930291925018607676) (lf 1646725)) (node (lf 7046766629) (lf 1144001175226859550) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 8486430117691059191866) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17248936169) (lf 7674566187574735667212) (lf 17248936169) (lf 17248936169))) (node (node (lf 9731956877) (lf 95666571755566) (lf 9731956877) (lf 9731956877)) (node (lf 3959857203) (lf 113254932594732) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 9371972930014716657754) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 122055320895502) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 9060679734) (lf 5973155865) (lf 5973155865)) (node (lf 8389107771) (lf 7527109347266800336942) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967331868826) (lf 1022408384944848918) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162383) (lf 720660608948895770) (lf 3162383) (lf 3162383))) (node (node (lf 122606352326799) (lf 119855693889626) (lf 122606352326799) (lf 122606352326799)) (node (lf 47834058006599) (lf 9371927873127721943092) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755045) (lf 124806381666352) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244369) (lf 8560081975002093977638) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 828753597075750950) (lf 155655)) (node (lf 999887088878043286) (lf 1035953267547095140) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 98530627489893313900199942) (lf 9371981916323250487348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 1022420481854636088) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1646745) (lf 3473791) (lf 1153040264479834172) (lf 1646745)) (node (lf 11879653543) (lf 8412553054010376405022) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 8412679170193105797178) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709681) (lf 7231952416195958210572) (lf 15906709681) (lf 15906709681))) (node (node (lf 11879456909) (lf 918829990421299246) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 8053506092) (lf 12148170899) (lf 12148170899)) (node (lf 14564237461) (lf 9298194966416557129828) (lf 14564237461) (lf 14564237461)) (node (lf 13872496543863466164312) (lf 5903633724897170210836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805780629) (lf 918836587491065914) (lf 10805780629) (lf 10805780629)) (node (lf 8389107765) (lf 8486340039101441851438) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 1022425977131155478) (lf 8389369947) (lf 8389369947)) (node (lf 3326223) (lf 828747000005984282) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3473761) (lf 1153022671488221232) (lf 1204363)) (node (lf 11208532131) (lf 139647037456504) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 1026932871938015286) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022435875286089788) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 918821194462494750) (lf 1044957172629045318) (lf 13624270987)) (node (lf 11745452195) (lf 8486430102297896402974) (lf 11745452195) (lf 11745452195)) (node (lf 12322920480632667160590) (lf 1144016568390189114) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958547) (lf 5903633721598635327502) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 1144009971790233646) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 1135019264605519916) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419007622332438) (lf 1022425976460066828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020088513050675347516) (lf 7674539171474529533974) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14698143899) (lf 1144016568994218042) (lf 14698143899) (lf 14698143899)) (node (lf 1040415) (lf 8412679163596036030510) (lf 1040415) (lf 1040415)) (node (lf 1144036915530023070) (lf 1044959918455324698) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277083) (lf 7969786161343779700768) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3342697) (lf 140752387964976) (lf 1105927)) (node (lf 810740302977712260) (lf 783713200205316126) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012101) (lf 1135024762163740726) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 124809469542470) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863667727) (lf 1134993975837704197) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719399) (lf 9371972897029367824414) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125265038) (lf 1026932873280389196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 7969714093854136991758) (lf 2056371) (lf 2056371))) (node (node (lf 1482901) (lf 98964972961844) (lf 1482901) (lf 1482901)) (node (lf 1515577) (lf 1135026961187029036) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1022425976594284558) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061709118554334) (lf 747680007689912342) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 12684845197) (lf 963883579015348302) (lf 12684845197) (lf 12684845197)) (node (lf 4094107697) (lf 981883680853508148) (lf 4094107697) (lf 4094107697)) (node (lf 1876069) (lf 1022408385884373028) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 7969885240535582031904) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598033) (lf 3473785) (lf 1153035866164822072) (lf 598033)) (node (lf 8486285992611741450374) (lf 9297969747952281223198) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 1144052852273938486) (lf 14698504331) (lf 14698504331)) (node (lf 7449731119) (lf 127558584352872) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 125353251864620) (lf 1187857) (lf 1187857)) (node (lf 1071952929991475342) (lf 837768490630152236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 941365585509941392) (lf 981902374564741206) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 846754801445732366) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 113258757996598) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094124059) (lf 9371756733043346669614) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 1022424877485293588) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 999913476552523798) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1026938371710943318) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 9371864822732938641460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 1022425978204897318) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342661) (lf 7305739405685070168100) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 1153030367398641702) (lf 548875)) (node (lf 1318945) (lf 1135032459349426276) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 918836583665713206) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 101161714286648) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 138547525812229) (lf 140752388063292) (lf 1006739467)) (node (lf 12416524453) (lf 9371783745845017919518) (lf 12416524453) (lf 12416524453)) (node (lf 936861435992506508) (lf 9371909862027747311674) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248886993) (lf 1153022669072302092) (lf 17248886993) (lf 17248886993))) (node (node (lf 14027202705) (lf 963865986829303854) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 927843783054671916) (lf 1482805) (lf 1482805)) (node (lf 118761350267028) (lf 1144052852273938552) (lf 118761350267028) (lf 118761350267028)) (node (lf 13872496542763149099064) (lf 1153006176934510612) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563942553) (lf 963872583764852794) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 7896125293534955274286) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612375) (lf 124809469149206) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277077) (lf 1153035864151556122) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597587) (lf 3375461) (lf 1153024870511509552) (lf 1597587)) (node (lf 12013854883) (lf 86865042833438) (lf 12013854883) (lf 12013854883)) (node (lf 5436416069) (lf 1144026463994478646) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 140752723607612) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 963857190736281630) (lf 122059750080592) (lf 1155085)) (node (lf 12550758539) (lf 8043744273325080887326) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 927853681478058060) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 7305586271203111387150) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 837768495797583924) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1035941170838618156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 124809469067276) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153060609606975724) (lf 1153006177068728342) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 981896877879017548) (lf 14698111115) (lf 14698111115)) (node (lf 8523309103) (lf 9371909855430677545006) (lf 8523309103) (lf 8523309103)) (node (lf 6241787937) (lf 1022413883174158368) (lf 6241787937) (lf 6241787937)) (node (lf 3309861) (lf 6936804522011184791584) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3482023) (lf 999902483717783608) (lf 581639)) (node (lf 1026919682362613892) (lf 8043564129339985739806) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663051) (lf 119854821228598) (lf 1663051) (lf 1663051)) (node (lf 1941733) (lf 124809469624400) (lf 1941733) (lf 1941733))) (node (node (lf 81605370723245044590043142) (lf 1144001175831429150) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3154436111) (lf 1144001175227400222) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 1135019264605880396) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056518695862450) (lf 1153009475066789902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47832447049751) (lf 1135006071204577332) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 1135032458745249836) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 124809469083662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162371) (lf 7674674279463350894614) (lf 3162371) (lf 3162371))) (node (node (lf 12684796045) (lf 1026933973798649934) (lf 12684796045) (lf 12684796045)) (node (lf 1441184869865881632) (lf 1144013269854765108) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 107598678076771388835266596) (lf 1022424878559035428) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 936836689597956128) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1187975) (lf 3219847) (lf 1153040264211398712) (lf 1187975)) (node (lf 1384489) (lf 927828389891850270) (lf 1384489) (lf 1384489)) (node (lf 51132458688525) (lf 8486421110491804434490) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958063) (lf 5903597691702104670220) (lf 1958063) (lf 1958063))) (node (node (lf 5435957263) (lf 8053424135) (lf 5435957263) (lf 5435957263)) (node (lf 3288702993) (lf 981883680853491756) (lf 3288702993) (lf 3288702993)) (node (lf 6107586579) (lf 9371972927815693402198) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 1153029266276384782) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410071) (lf 119855827861558) (lf 3825410071) (lf 3825410071)) (node (lf 1126003273486450842) (lf 963865983540707374) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12765696388745191309338) (lf 124809469132820) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326217) (lf 1153040261929697302) (lf 3326217) (lf 3326217))) (node (node (lf 2080595983) (lf 1135024762768031830) (lf 2080595983) (lf 2080595983)) (node (lf 13758931139) (lf 9298086853637220974644) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 124809469280294) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 1153022670682914852) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 140748629180454) (lf 1138821)) (node (lf 270361) (lf 1144039658134208519) (lf 270361) (lf 270361)) (node (lf 127008023044291) (lf 1026922976333217846) (lf 127008023044291) (lf 127008023044291)) (node (lf 1049465172316979368) (lf 124809469427768) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1812062219) (lf 810734803271188510) (lf 1153035866970128452) (lf 1812062219)) (node (lf 15637881001) (lf 8412634118803669221406) (lf 15637881001) (lf 15637881001)) (node (lf 1062963875027648652) (lf 9371927876426256826426) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153052362330144976) (lf 1153029266142167052) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 5570207763) (lf 1026916379263352839) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 1035930175722176556) (lf 33538661720085) (lf 33538661720085)) (node (lf 134154915709076) (lf 1022401787203895308) (lf 134154915709076) (lf 134154915709076)) (node (lf 1007675) (lf 1153022669609173012) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707979) (lf 981886982408585274) (lf 50031738707979) (lf 50031738707979)) (node (lf 483375) (lf 9371864819434403758126) (lf 483375) (lf 483375)) (node (lf 140202699612319) (lf 1022407285701640218) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211543) (lf 140752387784730) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3539301) (lf 7969930285327948841008) (lf 106501)) (node (lf 55528894275619) (lf 963857187447603230) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047094345) (lf 1035941170838618166) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 1022435875822960708) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270128132100) (lf 1026907585385365534) (lf 122060286951512) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 9298122870339612098590) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439694991) (lf 8412679180088710447180) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007267) (lf 8559964868217642598414) (lf 2007267) (lf 2007267))) (node (node (lf 1243022086067363844) (lf 927840488345157684) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 9002857884217955877012) (lf 981902372551442476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884832141422) (lf 7674566193072293806102) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 120409073901723) (lf 112159112495180) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523276319) (lf 9298185929530488422446) (lf 8523276319) (lf 8523276319)) (node (lf 193520221159456) (lf 1022425977802244128) (lf 193520221159456) (lf 193520221159456)) (node (lf 3260711) (lf 828750298540867616) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3473779) (lf 1153029269094957112) (lf 1630343)) (node (lf 56628540203047) (lf 810734797969588254) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 125352379449398) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 124809469689944) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938911371) (lf 98965106622508) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 837765192095219756) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 9298122896727891165262) (lf 5436448785) (lf 5436448785)) (node (lf 8121131061) (lf 1153012773601722382) (lf 8121131061) (lf 8121131061))) (node (node (lf 84023517546408279848181766) (lf 102263507337270) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 66524279119897) (lf 1144052852273938476) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901719) (lf 1022399588717477908) (lf 8120901719) (lf 8120901719)) (node (lf 3293443) (lf 846759199492243478) (lf 3293443) (lf 3293443))) (node (node (lf 103364831690892) (lf 113258758340686) (lf 103364831690892) (lf 103364831690892)) (node (lf 13356277955) (lf 837768494790950964) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 124805576359972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 1153040262600785952) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1187973) (lf 3441021) (lf 1153029269363392572) (lf 1187973)) (node (lf 7046766631) (lf 1035914782559354910) (lf 7046766631) (lf 7046766631)) (node (lf 51132458639373) (lf 7896134307331279798330) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 1153003977374351372) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288604689) (lf 810743599364210734) (lf 3288604689) (lf 3288604689)) (node (lf 97318457376912) (lf 1144013269854748716) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728659) (lf 8486529214475047567450) (lf 1728659) (lf 1728659)) (node (lf 8523800663) (lf 1153035863346249742) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893717) (lf 126452897726518) (lf 5972893717) (lf 5972893717)) (node (lf 1548349) (lf 95665565122606) (lf 1548349) (lf 1548349)) (node (lf 122610245001371) (lf 1022401787874983958) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 6789122479731647971354) (lf 3260685) (lf 3260685))) (node (node (lf 122606352326811) (lf 1026940570868416602) (lf 122606352326811) (lf 122606352326811)) (node (lf 15369609413) (lf 9371909858729212428340) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 1022424879364341808) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440975) (lf 7674728330355460833316) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7969822198936891752496) (lf 1138823)) (node (lf 88521290481808) (lf 1144040758250029158) (lf 88521290481808) (lf 88521290481808)) (node (lf 8486466154191170060422) (lf 1144016568389681206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 140749837393976) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 86865042718727) (lf 999917877820325958) (lf 11476770955)) (node (lf 3959791659) (lf 9371864810638310735902) (lf 3959791659) (lf 3959791659)) (node (lf 61028197523471) (lf 1035930176930496570) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153052362061512880) (lf 5534689832924518449166) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 12013707411) (lf 95666438078510) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 963882476215304236) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1022413881831981068) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056379) (lf 140747421220884) (lf 2056379) (lf 2056379))) (node (node (lf 10404369013426501148682) (lf 102263642062906) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 450591) (lf 8486430111093989425198) (lf 450591) (lf 450591)) (node (lf 140202699514015) (lf 1022431474957811738) (lf 140202699514015) (lf 140202699514015)) (node (lf 3326231) (lf 1153012774809681952) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1155205) (lf 3506535) (lf 972874282710007856) (lf 1155205)) (node (lf 88253503491431971867082756) (lf 86869472018462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 981902372551442486) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 140752723673156) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 918813498284261508) (lf 86869471903749) (lf 140753058463836) (lf 918813498284261508)) (node (lf 90673421238059478307651620) (lf 9298140884738121613342) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8781650092566125297862) (lf 8412697194487219961932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 6493974567954688507918) (lf 2023635) (lf 2023635))) (node (node (lf 12147925139) (lf 1026919680013271092) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 1135024762163740716) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1022413881966198798) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310388959) (lf 8560009908611962896406) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805797005) (lf 1144026464464650316) (lf 10805797005) (lf 10805797005)) (node (lf 499745) (lf 837768490630168628) (lf 499745) (lf 499745)) (node (lf 1876195) (lf 124809469231136) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 7969840204539308245024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598023) (lf 3375481) (lf 1153030368606601272) (lf 598023)) (node (lf 88859811120685952419553286) (lf 8043591150937750011934) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198019) (lf 1135033558256894006) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 140754334449752) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 112159112134700) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071953480082866342) (lf 95665565057068) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14027448521) (lf 1026933972792016974) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 6936804512115580141582) (lf 16980549861) (lf 16980549861))) (node (node (lf 711652314142883974) (lf 112159246352438) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716906541208) (lf 7896017207143898185774) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691900403601495359512) (lf 1022408384810631188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3514795) (lf 7674737329858134196246) (lf 3514795) (lf 3514795))) (node (node (lf 18144022454295) (lf 1144027563506122759) (lf 18144022454295) (lf 18144022454295)) (node (lf 8338874188302428700867) (lf 8043699249423435006004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1022413883576811558) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 6789149506826970382372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 3359103) (lf 936852082760745020) (lf 1253521)) (node (lf 3825606697) (lf 7527109338470707314718) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939107644646129676) (lf 927843785873408058) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040927441) (lf 720652912367501324) (lf 16040927441) (lf 16040927441))) (node (node (lf 10805715087) (lf 837765192095219717) (lf 10805715087) (lf 10805715087)) (node (lf 3557187603) (lf 117653515976748) (lf 3557187603) (lf 3557187603)) (node (lf 14698569923) (lf 9298194960918998990938) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 140747018567694) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 138547391594550) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 7600896323561772761134) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126021967331803290) (lf 1022413882503069718) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 999887088541499418) (lf 3211535) (lf 3211535))) (node (node (lf 122606218076311) (lf 119855828107354) (lf 122606218076311) (lf 122606218076311)) (node (lf 56630151028807) (lf 8486529193584326639668) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498665) (lf 124809469362224) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359063) (lf 1153018272770555942) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p34665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c1758b6305c60b7c06e832f17da478487f82b71fe11d8e81484cf17da167c816475b8b0e1614604865917c51cf686c8bca86e318bc316873d0a9e30245fc85870c5e153c5fc876317da1154316873d18121c448a2864123c20dc43ad856e86e318b4317873d18121c442a78bf90c8218ac0c9837106ee1cac4388873110221d440988230ad616dc2758bf30b3a464a3b1d1450b3e46423adc81311021d6a39ec6510e791d7641085b68e7b0e3c8a38c0b228a1c7c8cb873d0c7e1b2c1b6454f8a9e30248a2894b128e1d742bb838f23851d762a791cb1811189643a88228a9f1c7c8ee91db231a18b4312854f21951d664398759104646623adc871229518968a38c0b228a164c5f691e10c82189c388858f17e6194c3278af317c6300422885bb0db21c94438887710f21d8c3ad875d0fea212441987f30942430c312847d07f6301415986ff0b9a17ec2f851e1899e477e3298be2a3b7451c60591450b1e2fcc2c98bed0e3e252c2e085c30d963014211840506ea153c722518da3ba451c60591450b262fb42cb8a650e3e252c4a3915f16c6031c8c6866b0c7d46363889145228e302c2c98bed1296251c227918d0aee116c8e18be306ee1924267872b23b612928afc71f0cf2457a8eed145228e302c2c98bed0e3e252c4a386190c3a196c333865f16c630142e086ff0e8647748afc63f0aee119c232915f06e947762e087110ca61a143458af317c617c417183890b16133c1fd80c10e56128c8edc87111021fd28a1c5bd228547661d38a648deb1bd432e8736a3af0404070515f8612457a8eac6370d9216028e9c4050bcd47461f78032a39f0aa48e6c71f06e1472e1c7871f036243328e4c29306c5471e26d84c2a38b111c04551c38e3e43241b990cd06120c2c8b247db871e1f6a8e0c3f7237f136c24647db8e3e1f6a3d0c86d0f4144ce899806aa1931c7c31e82ad055e43228dec4eb0a4546ee38f8746a373194c34b51b78d820db28dac66f0d39212e42586248e8319ac3a0517788c245da8d9c66f05bd46c63808740a2c71c7c36683090616458c2c151af8e3e15f43668374a35b1d6443951538e2a114c3249152a3571d8c4388726a3530aa431f51a78e3e0aa433c87490d820dd28d2c4572347037426251a187ee12328cfc6bb0d9a14428cec8811025466e41185b6a33308542db5197871e1c7c398c6e10e611cce1c7871f0dc2194439951958cd61d1a8c9c21514c945168a2919194ca20a61cf8bca8ebf1d7c414454f8b0e153a8c7c7350e9946362c3858b17f2116c5f1518b8246059a8c3c6f90e6d45168a281a5230e46268a38c0aa30f1c7c1ba86c122f62f2c33c839d16c546163708510a307302c1da8bcaa3030724249517f874a2d8a8a2c2a9228945f627a84f7006545ee38f8748a2f30a5417b514ba2961caa2a7c1b117f115262a786bf0a9145de336863ea2eb118c22f80328bd316f42f451738b8219cc20c87030bf145c63a58742a2df0a2c14285d6a2db17042e28266a2d71d8c4248624a2d3189443888811091206e3af881aa2cf19242c490eb8e264404392887f90e21d8c409887f21d5440622a86630e261a8c3538737220215aa40ac87510294596233916388ca00ca8b0c45d08b200ca880d1011029457e1858032a2bb170c2e28032a2ab196432b8c0922aa30028adc6f70e6d456642787f2a2af06cc0da8032a2ab1b64393515391061d6440a887f0ec621c42c487250d4e15aa8a8c5bf0dbe19542eb513b8e3e44ea8a7c0dd229b0aa41715137a26e21fa8a5c38915e545261c18af2a28f0e845e5514596c60e745e55143880a17a28a0c1951efd44fe41e884f10091cde3898736a27b1b84397513b834a0dd289cc813226f2204438513584ca19d41345133909a1daa242c3d708390ce602280a1090a02fa197c043050a089c125419f865e1aec19c419d89f215f2090c19f0016067208fc121023e1b3a030c06500c20244059513186060db2897c6c10d9a151a896c5290a621b3a895c0410312022a894c5eb08824452893c227049144963748332a247015c1ed8457083544866db84291b7112ce25983db0835447688e911f0842107c25683d70919447e21d843d0919447625990c4a22b015488a511b80aa0a2404551198aee18fa88bc45b0c7d44561348031083d444e2e0871b0dfe1b3a888c1c9039a0cda3d4c86f0f51442e02a910aa21b0a14886510f831a087a886c055044e09a2885c2690036022a3f4c86d0fd14426225808aa20f19ec264510591021f4a881c881104144063ac8882a1ff133c228847ca18f431c2c150fd899e16da86fc5bb0dba191c86f50fb86060cda87cc7190e6517562df85d4a1ef1e6442e8780a1eb08cc17482bea1e70ba416050f189e643be38e845b0b0143b60a381d4a1d71c4c33184550e6e1aac2b547db8cb2433a3b0c7610fb543a68698820a1cf1c7427c858d08c215ea872c71d09f216342308582a1c716fc1fb85dca1c31b6c325838b0e4d1f5643a87d4a1bf08f42e750dd899e16ca1aec713102620543b1875910e2220c39286190e6d0d6e1ae808506b5436e36986490e4d43661808368a1af155c37890d58dae0d4c38550d3910221fa868c64b07121caa867c6e10e6543362c086cd06e5432e2798580a1931604863c4ff0a0200ca862c3db0845430e22884050941) (ReplayFast.packedGroup 6 0x21123e1c81f0f851ee640f87b88f5f207c3d7475190de1d423f0c86f0fc11e8e43787a28e9f21b43a747b190da1ec2359c85b0d65214642c86b28edf215c359476d90a21aca035c76f00d51d9e3b6806a8ecb1d9c03547558eca01aa00ac75500291d5e3ab80148ea71d4c00a47518ea200521b4c71706d11c9638887248e5b1c44396472b8e221caa86dc71121b515be38a856e8ae71c542b9456b8e2a15aa2b6c7150ad915c638a85708b9b16ec2e645cf8b76173a90ec051243946260299188a3c71c6c8f151d780a2475a8f0c5c123c1482626d920890e7194c439451780ae145a8cac71b23293fc62c98ff0a37719e48dd51b18e3646c289ac05522691cc638c8730a2df16fc8b7448580ae12128a7c67b229d462e029918aa467198c8ad419d8e3a0672898c71f226112ce02b84b2a24f0a148935129851644a2132c05504c9099e02a826684d30154134426d80aa09b220fc057083d108e02b8422883b015c20e441b80ae106a210c0570841431602b90c48e8b1c6c3a247438e361d0a3a3c71b0e8d1d2638d874884d701541354249808609222bfc71d0afd15f638e857c86eb1c7c1ba45838e3a160a2bdc71d0af5160638e85808c831c7432043df8b860f7a071c05101c517e62e085f882c3014c0b0416380a6058a0b3c05302cd0596029816481cb014407240df80a2037a070c05101c102fe01f80be82bf014c0af45d78b7e175a2edc5bf0bb517de2e085f68beb17042fa45f38b8217ca2f8c5c10be1091e0218246849f010c127424b8086092a126c04304990fe602283f886db1c7c1b6436f8e3e0dba1b9c71f06e5438638890e08bb316fc2ec45dd8b7e1772397c7190e5d487e028921ea4331c4490c52078086481a8eac71d23a945b602a916c9d070ae415a8e82a463155c383474f8e9e0052917c0f701f63eca916c0df014a48ae053863ea453107c2e183dd0d9d489e367812d2441489631c82af055a1b3c27dc4fb09fa00ca911cfc5210216c484352218c7218dc056915ca3e73f1482883cd205d3f9e0ed81d5013a02fa7efc34923e608f47f385e31fbd487e08184ab243b029c070521b80a2015417052198e2a1c5c64a52178c8e08f415f521580ae1522909c5bb0b7a341a908c451099e1292907d075079a3f728aac02b08c64552906c4f10a25482e23180d90159482633684570989481e0398023049548167be8f3b03d63b22439c66d09b61a723e9c7110fa518963128872a4071b6432187278e221c9a900c7cb0f7f213c3df51ff9fea3c6418a9050a3fb0d1c0cf51fb8f420662394c7110e5147e633486988ff3213c3fc51ab874a0e6c48047d3a3561f4a295c52b0d9d47ce11e91f2a3ef0bf418c51f586060e3419b51f38c8e16ec36e838505f60d242e691f1863220d641a884f0f951ef641988650f7947be31a869ca3db1b3428951eb847a37328f4c2711be1479e1698374a32301ac8c880b8a3cb01dc03d82f6a3c719ac3a151e18cd217ca82bcfef0b92415a3a0c59d0e81477e27985149027204c44088210b6547762d391db842a3f728e5c84f10691da642e876900d51ff63fe806aa36f0fec26151999066219443b51978306022a3cac86d0f29464e3158818a28b06348a2485390ea214c35950eb8b0e43aa4cec99d070225123b5c76b00d51e2e437878aa3231dcc3b3518d8226054a8c4c18502bd455620f84c88fa321943e8485590ca215435947c790ea1f1a406c85d10191df6436877ca2970e6c1d08c1ca27f1bec290913f0bcd1dce4378772a293063c8a2c10b011527de086808a93eb27dc4fa808a8ed71dac098884d0f1d1ff63b4885d0ff944f602882e68f5721743d55103942a286404550d98206022a867c191011540b638c90ce8a2f13e41ee841a8a1f143c35c85169fe31c7433b84610e921afc2bd4c058e3a15fc2be8633180930061ee83d70a192126185830922c1200e38d86790e851fd638d86ff0ce21d0a3adc5b70a9f440c40943ab8e3a44f21b8c719227906561b8819517ae0eac8cb8c088757153c5fc8715032a2f5c8a38c0b228a1fd41bb865307562f8c43888730b16114c44088751026208c3ad880314c920f6085821e9007153c5fc8715032a2f5c8a38c0b228a15ac2758bf30b322fb48f091988feb0dc43298be315e6162c1c4908c8eb346dc3a1473d90ca200a2a7c19517ae18bc2a74195832a1944604464189e615ea0cac19515e518ae427883c87571904329864f17c6300436c858b0e5906560ca888110e20e0c38b86410fea45542c58be2832b0e0c3e9819517f2462414f83ab14ca165c7f88bca87570eac5e541958fa60a7c1c187170c5629940ca873c8c57204c38b83710c56189c3ac8c0b0e8e1d6e2ce859f17e62fb42c384550fe51d661d68bca86e346241b8874b18110dc63ad8bf906e22f5c38b86410c5a18ac3ac858b17c613cc579858107060a7c0c9915510e222043e9873c8eb31d6c5fc902d0b262fb48f0837117ae212453287590fe940b63ad902d17f1432e41185b4a05b13cc316862b0af521262cb88489fe31c5c316862b0c4e43640c98583180b1afc3a448498c5a18ac0d3857e8eb71d6c8ef47f58e2e19048a4872a8fe713ac2b547638e2e06542b7475b8eb61d2c604837117ae1c5c320862f0c4e0df4344868b0c9e1cac579839310f2213c3f9839914ca)) (q (ReplayFast.packedGroup 6 0x54c3cc87a4a71f1dcc05a538d8f421dc29c5c09b01fa03829c4c28d04954e1e3748147270b0ccc19b828f04914e0e17d834906314e06085910ea6ff07940b6936b02321e043cc8152a38b01148e2537d8e3e2b9c38f871926fa2bd65ec837b15e94df638f871926f70e141bc8b1aa6f3026c05f535d900e21a29add35b26b94dd63789374a6a30df49a8537787122c429bac5570a414dce37986f1188d4dc63b6885ea6df03b40758fa4a6db06241948362a6d7025c065536981f203bc75f53678f3205429b2c189066d4d8e040807f06c54d8637786d30e12219c430862b235a179c30c8726a6bf4d6c5aa935d86fa2c629adc38906f632929acc12d00654d5e0438360a18f10ec8635355906622129a9c223047d4d461bd8b3e95cf0e241be838715cd4d3e8d683870e514d36325872aa69706040b2534982664d1e3c58796a68b1f2418d534385524c729a0c27d22654cfe15488030d820dd299ec6d30e514cee1b791cd0d8218d43a153398eee1e3a99bc2a906e94cd6899880f0abd4cce324872aa663048c0b0532f87c2154c982532d8c6a0dd2995c6e90d9d4ca63398703083217c2993c23d0dba1732992c6ef10a94c8e07880b8a64308f418c531f8cf21d2298ec38d22614c6e1c69306a6330c0c9129130a62f051c8925315869e1c2a989d1750c7d4c469128372a5df1d143a386c125dd1b9e37385d48c4318842b553098db6192c984530f813600ca986c64b0e494c2e38185f2a6130e2c396530786060dba868c66721a14c1637481470a254c0e15791cca603059c8c5812506dd4bfe3b68870a5fb1da43c052fb818e199c90852f98da6494a97bc14f0dfa46f297ac18502c91ace3e686b2a5e7115c2d152f1851209aa977c63506d91d6633c82a90eb14bb60e08fb8a5d7020c10f52e98dd2051c28852e78a22143c972c6e507f14b8e2788510a5c344e42b752df831a0d8296ec75f10d14b6e1818332a5b33db40f28ef8a5af06040af52c78cc6133c9639210a5ab186c39252d38362470a968c1b121dd4b3e33d863ea59b1444965c515031e11142b252c9899e11ea963c1e90b6d4b1618186cea58718942da52c1886e0a0c3fec7fd09b14afe1a9831aa57b1bb4369835ca50b050c94252bb8c861b6439252b9855a4ade157917ca56b0fec2a352b388b61902956d2ad0b694ac62c290bc8c3b192c1c4872686bb0d742b5861b0c3a1c9489b8736a55f155c2da52ad904620848d690d325571c9430c8736a553434c2b5861d0e6d4a9e2a98706a54b13cc28652a3a26e1c9a950c6750be14a7e1eb841aa28b13cc935914507ee11342b2818b0a294a762c59253099e48e691c887aa3a3051c18291d10a294a6e43d875f23214a664038850a52f13c4286529585160992949c8150ad54a461f287d900d54a3e36a85ca905720ac42f528d9fae3f3428d8f40a5170aa4173528990362142932c65524c94a1e05180dea50b046c0af5283a35a2182940c28f06c149fe0c88564a4fb1b542fe8708a4f720cc40b5279871a0dca93bc2e305ca0a9c13452758a4249ce39e8816a4df0aa41b6520fa4de15ba8a2c657228943369079046a183433486052718fc20f92937d1390e5949b62308640a4d713cc1fb850ca4d31e543aa52678dca1752932c6df0ba9468632b91a0a4c7028c8eb52618146038292fc45b0af549762c284530fe5496e2c390bca4b319e48d852578b0a48d292ac6790e8d494e2c592518c921c928aac65722a9493e32c8370a49b1d8c925d1390e51215e2678856a4931b4c923c6490b1248dc922d1390e49490e08180e4a4831fe440c523f8cee46c291ec557217548ee2978564a4731d7c2d9523789d6162491ac4530ad548b636f86550e5d479e76781e71d71474e8ce8821232308542da518d88aa15aa8b8c12302bd457e229856ea2ab1b948a2c3f70ba944fe321872c8fef1fdc39e8520a23b040407250d18536211a260c6330981433683a87052175401680285e320b1431e1eb841ea18717f4383474f8e9e1d52440c037232121d6154915e90df0144916486d803e4552432c5bd227d218e38e90c690bb1bec8e947598e361d6242dc0572239216638f90cc90af197c861484f8e3e479a426c04b23191d0638d874090970a4c8a247f38e2a1fca421c71121a120e638d91708b9716ec2e545e78b7a179a120c03b0481090e01d8242847f00ec11f43e7807a0f9a1f2c03d07c90fa601e83e8816f00dc05b40b3806e02ca05ac037016902e601b80b882ab012c0aa41538096054a0acc04b02b1055e025815682a3012c0a84133807204ca064c0490191033602480cc8197012406540d180920342067c049019d096e026825a84bb013412e4259809a096209bc039026d0fae01e83ea84bf013412f4135807204d2098c0390261102602784088817013c2054407809e101a206c04f081920c643a88308edb22043b6482b910220e23ffc8810ffd1f3e44087ce802b213400a47e5909a1f923dbc84d0f6d1eb642687ac8eef21343bb47ef909a210a3c1c84d0f051fb642687ee8ea721743a947e390ba1f8a3dac85d0f691e6642e87988f1b21743c647dd90ba1fb23e6c7dd0f991f063ee87c0900f20ac4034847909e212a419c86510c51f2643287c88fcf219441947d98fb21f9a422c7d9108d20463ec88108fe31f643f8481f903e) (q (ReplayFast.packedGroup 6 0x51de1ca821514f951d61cd83a1042a29aaa39c053024645740d1815e9acb35946e58e07062e358aa38c0eb1a9151be0b59467822605428f4d46723d2376aa36c78f026151ae07e809b01bd4e262df85c5271151a60fe82e69acb51a46b283111ab951a618983151b994d961ad936506c1519e13e82771b8d519601e803b1b9d518e24c87eea8bf517c3b2546181e203e4694545f8f1604da195c32b0c0d517604d80e2a8b7516c70082731be1516e14082771bbd25ee21f897a8faf211c3eb8368a8b3021c0448362a8af03a489946078b7e171430354558b9236d2a29c16d02a551463f2879aa89f013c0258d86a22b1af436485c10b8615342a584ad08393c167368e5d0e0a3872777c0d30989395e1a98be09c97392c2d885af1ca9392e72685ad1c9535562df85c50522092a506c4b1271515b6275856c92f717042e1852f083d252622183f88a13010428449419bb635c418a8e1891df01ac3ec83ea901f36f470883cd1bf91fbe08484e68c0f0a3c12545ef8dba172418c45ed9b6236ac18a8d5a8a8b370c70e83cd1c0514f67238e570a36363a284c11d013a4572281c74b0e890cbe36f90f880bf06bc0d5803280b7012c02d8eb880bb189c31782e280b7354c6aa804d1dae013c778853d0bde140c3f8805b274e3bea02dc32f0b8e15140268ed727a23b946a98d55009e3bc429e85ef0a061fc42f58f050bbe017c02e87050c0e1fbc407805b0bda058a197c545009a3b5c9e88ee5009e3bc429e85eb1e0a0cbc76885091df61c144a48a0d047a23ba285c22f061914260268ed71aa635540278ef10a7a17bc28187f1274d140e0278ef1009a3b5c29e85eb1e0a17bc2a28d551aa61aec37293d1065e3b94768850b1df6140c2848eef12823a8a29ec04d1dae013c7788d551aa625ec134802d045e513c29e911502c5513e0278ef1009a3b5c4bd8269005a4e9c77d910d1da2151437293d11dca142c78284410c2d142e372944f0e0a3bbc4a4850b062a3a8a9d3c185274d25ee0278ef1011202144bd8efb0a6e107c017816292f7013476b82891dca0a2c78285450e0a25241a4897a8a8b013c77885450a823c0a2a2c5ed28a21ba40268ed7009e3bc46aa8d530a8917b60c081851d9e17b477d405b809e3bc402d805f0a3214dc2af8efaa8a3051c0278ef1087e10ec04386e90a2613c427b8162a89f1c142e48a0ca7431f944074941862a17244a0454582c600bc3f885ef083d14f629e85450d9d4456043808522293bde14482688bdb013476b804f1de235546a985b11dee3c0c21e84ad274215042598421005e00c42f585ed02c6021403f826509ce194c34c82d12885089e1138246a6eb13ac9ba436d86120ab41b6544d8bf24a542f8544b8bba0a442ea54498ca6511e27281050925511607f9286a8871a34341863ea883014c028820ca87f06dc8b1943e8c13182440f8790a87f06dc4318374a2c71b348b148638c7a0ab415788628ae713ac2b953efa7de217a8d8c74b236150f62e08703265550ee3c187a6a65713c499554378dee13ac1ae52a3a5461cda359c23d0d651a86275943686bb161c1ae469f8d42189c34f485d8b7a2172761c1f11d8550e6366857521920dd289cd1390ae150de2c394358e4a44e48c654338cee167c8bd54318de2161c2ab8725285f4a0c383542d85f61bf43b6542b88324ca4a0e85510bf24624145802d04c950a62c78748a84f3e941e08fb2a84b10f4210542383060592a10d2830e15458e2c1846722c5507e27c8546a83b10643818546a83746b439351c38aea470aa0cc4510941505e44288330e0d438e37290e2a7f3191c1a9823d27f120ae14682f68bcf1c1c41585e6a3ef0d4c8fb54158e0617c28d8c66b23611dbe423876ea8270d4c17e885310c21c22359d38305f61acaa08c291049d503e17d876ca81b111c1fc540b880a48cc44387f9094150262c3918d280f206c43d872aa80b101443254038bf64552a00c22704c94ffe14b8360a56f1b349ec92b706e54ff622d846507f14fee1f783dea7f317344188708a7ef13c42b24831906221829fac18f27e7043410f53f189e64ba29f7d0d30e6d4fb636d83810e4d4fae0d890f0a7d3178c85f53e787ee14529f2c1b127c713e487753198e3e4c629f0c1eb271d4f7e1678258a7bb0c5411f53db82c61fc609381250d9d1e1e3f88786892f4f3c3aa448f892e18b424753d986120ab41b953d7884e0f4c09893b507c94f562f1825aa7a7001405a53d183060a241af53cf8f2a1ec40a8825903ba0b1406f53cd81e200dc02581130ed54f2e317863d09254f260c680ff2389174622386530ba14f1e3278616898f1fc43cf44c18982131a3e1c6710e910bc63b387c305e14f161d28397073a307a3bdc3e50fb21dea9e1c08926ad4f0603f8564a77f02240428564802305440088258a77b4ed409853bb89e6069c2be53b98d6a1afc28853b7830e14429dac7d90f254ece0c78564a76305dc9d153af83220d82371c1232311141637190f88a07140c28286ce8ba317441fc537981fa4de29d6c1290d9d4eae0898130a75314dc2b253a78a6e058a3bcc7af0ef14e9699c8130a747045409853a1895a150420d539f909a4e763cb939b8f1604c29c7c08f271d4e663b9877ea72f04cc9a38152a72b01fc2735393811e03329c7c0cb271e1dfa9c8c1190336) (ReplayFast.packedGroup 6 0x1fc1b05163a2c630241a48c62a2c70d3cabe486390c6458c1b9559186ea18d431e87490d7e160aac7c29306c156363b0886aab173b9c7e081e51ead56262fd82330bad561eac38c0b0692319280fc057082e00ca7d3c6330b05384e16f82dd0cf64982707d01f07820f0c7d3476d9c26383c3b6501fa03e0f147da558786a60d3c5e751afa35e18f42bf51d785be475c1735585a2de09a2ac1c02b01c156060d291ccaaff55fc1ce839f14a555fe53d83a316f155f61a98bcc90a30d8419a45e990c6458c1ba45278dfa16f420285e910a20d0c4038526aaf70374104544b8bba512c12351a38cf6468a949d15b09d64a4c4415579855244c2069c0d3098155de08d81608a2f145c25985808b9b190c36c85cca2cb1b3418391650b0515f6aba805f0afa15fc2808467006555d627f84650af5558e3799562a5c3114c2c492e1257555ce9b283308faf1c5c3eb5571870a0bac14d9216aadf110420d520f88a61624907556d8f8221f2a56c34b0de61c222f4c5bd0bd14c4638f9310847f09ec11f480b82ee202aa3bc42729591de6138877884bb09dc12e5475a8ea51da9fcc6dd27f1489638f9224a453015c91453a188564e82aa4c4392a9153c60f594f0a9f303bca7c55118dda5442a7dc0ef29f5527e04b949ea7c303a49f053cd82da4f32a05c66328154d6e390935aa28b1b948a255658ce25592aacc1712ab127de02989f6a9fb03bca7e54a181de5282a4dc4332935522e0b8948aa8fb0404a3e556b82e604c29c7c0e9271d4f2614b93c8a7ab09dc9ea53dd84f64f7293ec6ef24f953be14894eeaaaf12c4aab450587221412a52c447294912ee23084baa91f1c04a4754858402521242ec65f10b94e4e0749392a8030a34124536f81de4dba9b4c0fb26d149ae372926a909b05ac42647418e021d0241cc66b10710a16142940080b7012402d545d81fa51723e1c6ff0f8555a632c902ca53f10ec94f448588761212893c043224d559e33d80dd05cd559637f944caa6f0c1ca9b5563869e1c228fbc6d723ed558610e821b0115557e22d857ea19f0a4c867555d87f200ac05f53a182e20f4c28d83e92742157a2edc6e50bb521063f08840aab710f42568420a9df111ca7755598a3604640aa45f78e0617daaabc2032485555602581710ed11b9e12386e70491554e13b85c90446090216dc2ab05b648aaaa8c1030962553e1009260aa9b18b4262554b8cf6130aaa4c2832a8f05f43b44009807a1f8c3b4800907c955160809286aa8718d431e84c8aa830784a3d553f804a0fe2a9ec10301c5442614a9108aa7702ac054863eaa731b94a835537860a00caa9ac031049154ce08784e6aa6312c408184e6aa5f19b422b952d8ca618fa0dcc1b9006554ae32484530b1211ea4fbc18113ed54a638091e2a58b1c7c9625527870e0d4c901928324f95496182830722e9548e0d681a922b9548616b951f820221baa8ec45108f5546e2e185c10d921af42a39519887a1072a78d49d023253c29e0c77d0f2a032c005815085cb020c9e042dd85ca18d416e432f8caa0cbaa8bc57f0b0213e42d441278302049c0b085010af5545607f9260824f0604093948d0b01544e27c858f0af5544636992a2a13f3be4855849b213d543e33485f0aa1b16040fb857aaa1710142fe8864a73b044c9ce550982d64eaaa83c64f0bad4eb60428081043d4e6e9cd87ea825704ac9d6550588ea540e0479502a1c7195c871550381d202d2a80c22304b153fe1e9842707c9006601080190316112404554fd812e5282a7dc47527c153e60f794a0941b080c50654f7887a12bc20d54f5897207f49c554f38962040c070477b88e61deca6f53a9830a4ea2a78d0f702a1202e2af939b101553be2e98616a9db0644a5d54eb832253a62268564a9cb063ca7254e7822605ac28c939ea9cb03fca71c1fd043d538624484e6a9bf03d423980b4a9bb024405a54db8e021664a4954d9852e022aa6bc4f30b0153560c794d381fe087aa33c18f043d4e760b5939d28cd53460f99330a99f063ca5c54cd83ee087aa65c08f01d2032aa64c18f021a531e0ee821ea98b193c34c54c3830a1592a60c191223552fe279857c919b233c466808aa97b19dc3a354bb852e0d8aa5cc4490ac952de00c8021011552d600b801f011552660ff9498a96711dc05a54b188920434273483b87b20fe22f4c853107617a2a57c449095a14bc20d54ad809e0f4c94854ab852e185aa54c6730be5529e0b993a28143027c050863ea93314cca4c54a58ba60fe2a51c2cf0191089e1428226a943126c065549f83d60b24064549d83d64daa3b5c0390ed5526e1e985e3081152660c29330a92f13c42a85495884e0f4c20383e50fc21faaa49c6770e9152463698726a91f166498f523f8b3248fa25dc5950af512d625a84bb0c7d0b5e16982d70c7d52360ff9330a917146c0a953538212120c05080be8ef302dc3bc9352a91306142998160847f088c3dc87af047e0bac12c425d809a10b42f187670f7209729a0c03b02e2012c21c9340824f14ec0938160a90f12e420d52eb831e4bac9d9424384e2088c121548589724982a41c4e72903194c24a547f887612e494f5109821e4422a3ec2d504ce00a4071547b812e0322703d47b1bea0f34703547b87920f2c6f95479814645729bfc0eb26fd51dea3b8215151d)))) (q (q (ReplayFast.packedGroup 6 0x159c32d84570ca6136cb7490c709195ba625f84c301ba1692b72d6e518215b9e34d869f0ca21d32168c287045a0b4413256e5a652304a008c7990f6a0042b71c08f0191547e080951f0cda0392b70c445008a014408090ceab131b5c3e4883327065624a5656df8b0e41cab6ec1a5266d5b1e32996c68d670e143595603842a132c2dc51bf88ae46fa944c71524ba13ac9444859ac062162b6dc0150f4e0662ac0c2a92b015b6632993370d962124b0856d78dd20cdab32d309071608f4b328876adab0e340a392db8dd24b6ab69c4db0cda46e2967c2a9259d5b46275918cad9f583443856cd8b9a466495d552b886210d4a9550f3815e43cab65c50f09ea0fe2b64c1130ed55b1e3a68698ad8b154cb61c4f125d15b062298846ad7f155c98a55e38aae578ab5ec3912c395aee0a386e90a22154c98a56b9a506480ab50c3910e6158e63239638ac4f0e3cb13560d8e2a5832b08c71f2c21445e38e9116a9f3025ca7c549f81da527ab00c64f2c0157e632995f8ab6b1654ada53278c8e4c9a9e4c051279121661c781b106e61aecb508858892f013424b51d18d764742b5bc65106e111f6229858508f947c63239327047a47c2b5ac6530d315ace09e830cad6318348aa56af8c8e17f4993883124f95ab60b9876a97732eb45dc840517455aae05383d8ad53112427355ed8dfe57b2b53c4db097d599eb338860ad4b20543f955df8caa577a2ecc60d0bb1441e06e9106ad47133ca8e56a18c5a43e2b4fc8230b655a4604b9690a25f1c6c38086cf0aa244bc0c287f102bd5a76ad58246a72f044c9cb56778e0659dab0ec6e12c395a6e316902cad334664392569787ae0fe2b4ac55325d15a4e83990670b5e3eeab48c1eb27215a3e33684c2ad1b1124b45c2e509cd55ee2cd957aad131a9c92b5419899e5062b00c6692c0156962c3858b16414a9e372915507ee17ec953850ca62719b4989424380765694121567b8dd2143428883f32cf55a1e32984e307e61a6c226850ead0b0fe428a56838c661252a56c6d729595a062a9850cacff111428a567d957e053c674567b828a022a19cc2e5067109061118240acf310e43b447af8a961c0c24242418f721ebc12d927d048159de20c8550aceb18b431986988ceb1c0c33a85f28beb19a42fa567387f61282b38c1a301ae0822b37c0bb0346075ab36c0bb08ba124ab35c17f02c5505633a9414acd319a4381860d0be1599e2dd8852accb1f2418c5663a03e17e2b30d1cd0c6a57fab2fc1ff26014bfe2dd92ff25754d16022803f092921569a288768c4321dc4388855233a1882293c65f0a4d59763f88166acb7494489b9232acb30b741459276acaf4e2caa884928307060c0b156558896139ab21c1a72c8559460d39650a83f163ca0f5653871e5602b28c703083250743718550ac9f0d2c839564d8b2e50fa15ec2b3057a211a3dec7bd242d468e06e867b2346592e31e82e2ac9350a43199512ac8f199c228916aac8b19bc38e86532b6d571622a95c4ac871654abd564181ba082ab1fc6652a21175632785d4ac7b06bc2338582ac77198c39b55af8b7a56bab1cc5fd264d4fb617e92ff27d958de9928876a8fb0a1ca3e563581fe03820cec1a7033958ce84390910e0a4142b18c1b7033958be38086ce8aff11842bf562d8ca21d2c397457f8b2a15fa0cec5910339571e10f95c6ac5719ac3a4562989f2163c2c1562783620dccb12c63d0b01588e0218041066d588633c94298e0250a2abbc17f2aed513620c87030ce65132b0fc3750d821d22b0ec65121f1586e3069328ac33037416e56178cda136c34d4501a3aa14042c056158176074ab09c4e52235584633791a8ac1f0a1c17b560d8b7a1154ad7560b8e3619e48d4560983624c6ab03c45b2a255816380858f0e89580e0d890c8ab23165c0db9590ac03183434d55ff8e0216748bd55fd8b2e069caaf55b788b643bc8ea850189fe1404adb863eabf7194c26d959ea34b19ac2cf84db234957e626d8457092157de9419314a06f16bc81b55bd822605acade55f58b3e524aac6d58d079d57ce10781d2abe34c5442f940f8de6503aaf7c71706021bcc9b89314abdb19c42f855eb89961302af4c7010cf25782af3c6df0caa1772af2c59f0f85578e4199314abc316743a455df808a010c2ee55dd8e02151a98ac6f32629576e1a78bbeabb3116c24955d783620aa493c55a98c961874175829b2b5221e2aeac5bd0cbe115442353258b7a4c9287ac64f0d3643d42eb55d38d8a1b24a97474f88061d3aae8c1832391573e0d2931aa2cb4594ae6c6370d9d45961829164ab9754dc36755c988c215fa810d5b32041571e01f804103a549e61819278ab8b199c42355c386920c6a3dbc05500ae17e212cc2590f6e1e6aae0c7a3033156fe86384bea83f1c04a0f55bda6920542addc115026556e65bf8b8126522e1aadbc2ab054e00caadac461234556ce1e18fa8ab6316f432f8846ab5f197c8b551f7853e0de415f920123ed56b61bc91f6ab5719642824e879d1211c474355a98f7e0b02ad3c703191d56963d78756ab4719c437f85f2ab434e2c0eb559f88ae124a095c12b03755676546837b1481566e13195989d1b418c2398e8ca22f194c88b55998e064782acbc08500fe0bdaacac107017d564e14982f687b30f642344ee99eb20794774557d8102) (ReplayFast.packedGroup 6 0x1a9c9285417864a262c03880750b1a1592a05c21f240b085490251fd864a262c03880750dc258b44d385650b360e9c45251c78cda015c0288457238d266e228940a864b266c038805100ea154c4cf8565064a48b44d186d3253a26248aa85fb23fa1c1c430885f10d22054869875f2c76269c2c7859d132e229422a85870ade3bfc0f085b4a3fb1bb437789a70ce22a22192c99f064a1b4c36b89a32d7a24ba192c07100ea15944cf899b0aa60c944d1929d131245542fd91fd134e1bb4a0b963aa3fb17ec4cf86710b1e16745448997114a1bbc2c3870721874b748c84325864a1d2c4d34325933616fc03880750aca1b9438c912d0caa267c01180730aa61bb4b1d888510661c1c2fd9151205a0c94123499b933601c403a85532e8e268c36c899f0aca47f443b88711066434cb1d89a70ce22a2437790c2ac77198c8d851fd93361b6401180732576480c2c38377132e163c4d388dd04921bb4b1d90e1110a24bc419814723fa1c2aba3d745134e1d2c338849900e601d430b924f0ca219aca9957458742256aba1c0712e8301d42b246718ce21bfc3db4fc983ca3f2424d8fceab23014c02b8550a6c317f49b04fa7836e564436086cd1f4d11e616b886e88df11e42378846ae7f146c7ba573d8316046c2998162a87b05c49c84323864650f29a2c63d0c5e4d12b28c45709120f5c261519389f259428a1c4550fe6464c8a155c58e2a502435795c4ae774674357918ca4a31624928573989d6149ab14c6770991573621e841ea2871bec8a155cb8dd21c7431b84672b95160e38e95cd0b054596374871d09f2163c38091652c510ce619c81d288c7118c06c84c8ae6f02ec24a51698b76190c8b492028fa71f4c1b457358b8216fc30b5733a3964c9ab98c6450db21624396572f85220922b96c309055a0dd2b95c62f20590cce374833706660a3c96f57299eb6079477557279dbe07947a6572587e214528a1c65f22855c8e22a856eae4302740194eef8dd2010c020833489bb1374777571f834a49e2428c6e900f6010c020807910a15c7642f83fb0ffe4dd2b8dc3fb26e93b1e76381f11e71542e32f950aad4f115cb535719842a29c28dcc66b23713066321858b18313e9e7d38748ae2f17f442e45e78de2101432f85e6a4631bc491857038b765c0ab8ac22905615c4e10a85b8aa671a5ca998698a0af0d3c82b5711a06217247f1551583ea5452b87c5fb07f657b2b86cc95075a31422f3c5fd0bcd5c2e33684beae130b0c07982beae0f5c1c2db80f701e20b02b83c0fb01ea0b02b82c37d18f14aa68ce92a8ae07191c8685701882612fab12c1b12c4a49e28bcd6d32bf621cc0839178adf7165c98f56f581065bbe043821ea693044c0b59348a85719cca1551fba3f61e22b76c6532c215ba6acb883cad0303fc06f4161810e0582b20c1e91dfd57ae33b84beaa77085487e51b78cda46da60cc4cf18315366b4085b2a48b19242c286ab0d46491492b4c198db21c9458bc6250b6d04aea9d812a95132c5c544839f183146f60e5851099474ce4a844ca18aae42e264fc6e52b11324624d8f689913112ca6c4c7d9e0607947ba4c6f86a61b5c3844bd588c2441a58bcbd518fa2c5c2cf96ec970f16cc1fd95ea962f2f5463e8c91162e32246508ca3193e1bc42ab8bd518fa31bc92e84530b0a205c8ce92930e7a208433291bd0b6a2e1c0a4820f2c81328665095dd8ca21d2c1b84c91ade632425eacc6f162e32242678bd5192249742c2919d10425bbc2d94bd599422c5c64493bb0b2e328c37b9233110a20cc27981a70b0218b42828bd5193e56d62ab90d498df57748698c6f19422c5c64486e12c5a328c64f86f724661cdc1d28c7d2dd22e1c26d95b4abbb2c5c64495dd2ddf155c64f55dd99421b84aee962d194557766508c6f10be2c5c64486f7193e4354ad58bd499433284b778c6f2bba21c497c8c9eabbb5bbc63795dd19462c5c644919d21a649749198c9118fa5bce27984baaddf3284b7795dd19462c5c64496eb192250dc88086d92df631f2b77c58b0b0e31bc64896eb834e43c2adad5b5192157766508c19193e1b4c58b8c890aae577498a8861235a1c9464f86d3162e32242ab931510c22054aee861b0c9231bcafe87f3192157762c5858718de57f464851b18dda1cda58bd5dd194246c458b8ca2a36316748d84b17993e577465096eb2dde14640ee86ed0e6e22143e48833033a324427886e12de631bcab483772b562c5c5ea86d706a64a9c3858c990aa608f4288812f063d5bce37687371106205422a88890ebe221c3fc8585099e484492b90dd0ade128427684ef0ab6025c20595c10fd5577664f96ff19465bbc3768737110646b444288330da6577463784f12de61644648858725765bd2b79c6d32de6190cb7a56ff8b3a59ce380962aabbb5bacb778451099e5bfc651859d193e1b4c97c8c1910f221dc1a786f30ff220cc385855309e259ccaee56ffadd6459c0ce8c90adfb1b942eb56eb98fa5baca6d8ca2adf732648e0c64f08ae4702b7cc58725755bde118830cadeb4a9c64c56f38e4a161c9598c90ade31a9c39256efadde2e1c33286671946536c63e56efabd25bb665196eb87423062b74c65d0cc631f43328b870dda1cd42ab96e918de49742c29249102e4674650883310424abc1e1870b0dae5af45ea56e98a32)) (q (ReplayFast.packedGroup 6 0x51c71d85a312f638cc31886370b7e1714a46824b1b9e519411197cf0aca38d4261844d013638f469280f504b95f4ebe38d670b821714bd5818b04d2523604485649c6f5f1c6b380412ed105fe71d97c71ace010431b86391c6e014c0bf811b03f65234101915d1b6a02b40e783bf1c4138de6c296231c6e366ab11d7c71ace010408e97b9034645746a280552f6a3794b1197d1868623f271bce3b2f8e359c02086c90c721b2c35b81931c6e07240e581fd1c420dcc1b3813d0a1a01b4910530f80a24c3a71bcdb51c725f1c6b385af0b5a38d471b97cf831652e2be6d7c71ace077c0f28d9b2f723512be5c11b22b95ee602897b8ab9b17042e195cc9bef0aec15c8df72eca373ab90c5c50b8600fcb90516d850e0b548b657c9812203cc05957c7825e5dfabe2c31702655f0e14992de80274f542f1801308155f060fc821eaf7f013413b8764af7b014c08d97bd1c395ede0de811b2f6d5ef60fc883caf7718dc314848d26f15ede0299220aeeb068c8ae576787422da2b11c5c10b8a0b14167826d1bc944ee36e86db169d38be07580f71a7d387602097749bbb0104bb34a558516588a12bd7bb03be078469b41b584ae377470e8e2f14aa44ec1cf97a5036a29a2bdac6310c72455e028805505cd44ee31886390b8244349c482de9c5f377489d8257072a2f6c1a48e2ea27718e4365913a9c3b0e746ee42579bba0e7412b915714a9095e31886390b82095c8868e1c84af095c36586b7066a3bbc6ee86310c725edc02a97ad05c65ee41ba97b4af6f095c36586b7066a3bbc6ee86310c720b7c17380512f72213cbdac13b22ba035cbd2c39f072a2a3a717cb1d0b7e327412b85c5049a5e945ed41b58c721b2c1ba8ddd04ae0e7c71797a911ea290c47981b49c5f16fc50a913d158d3876bb282de9bbb3774bdb874c9bbb5edc63386310c725ed4bd697c116f60b9c4c285bf18b6095c36586b716165d941c48e1d1bba38bc1e1823d1b862f3cbc483352f720dd2bdbd7b52f7a1a44bdb57bdaf7e5ed4bb28b0b0b7e316c12b8e191bb60eec11e97bd1c595efe2e08c610b7e5efc62d57b58b8231842df8c5b04ae5ed4bdf8e1907823802bdac6310c725ed416f8b7b2f83260c4c286390d964f141d18375036a29f2bdfc5fd18c95ef61c88bceaf5b17042e2828704d144f6bd680550c6218e489e97ad8d965eb2bddcd7903d634e2bdcc0410b8a170c051811d00655ede31486b70e5d5ed62e085c5051609a2bd9cd7d1b22178c6c357a986925e9611e8dcaaf2b36fc6b78d2f279a363a12bc2572f2a021c044979906b15e561ad97a904ae16fc2e195ab07f15b1ebda8e40a6af5ecc6db4257a6ae18c431482570e9a1a5a12bc5bf0b865ea4bca844507f2095c02293570c62139486796c6af2b5ea49ab97952f4a0d8272cc42d08563962bdace510bc637a2bd9cdad0bc6370212bd7a92f621af431886c90c7216fc2e085c300ea01cc029805100ae287c1fc93af0a9a471c4f989e1080a379c1738256af5f0a3c9d757a9af525ebabd8c5c10b8a3bdabd7d3570c6218a4bd897af0d325e94ac757b183224d5c31886292f5e563c34c57af8c521adc87c874caf5b06d499b57ab8d921adc2864257930a287c12b8928af531b2435b851506530ca41ad4e3f9cda38fc2e48ddcaf4f51546e041b5836606d48ae57778c721b2cbbb4a5596f60e7c52a51578c721b2c2e285c3124e2dec4948395171a455c1ba57a58d921adc0c48510a6af170414b85bf26ae185abcdc4452f355e8622697a08a8b18c431486990d3a1514bd1c2972c455e8614a9734af3f374c68d84731b9d5e7669284751c695e6e31b85bf0c52170c24983f8af331b2c2df85c507224e1abcbcdaf056a36cabcac6310b7e170c04482932d8e0fe2bc9c5bf0b820a5c2238616af2334646d782b71b55549e3779526af1f0a2c133578d889a5cd2bc5c28722d95e2636586b70726072c19a578795ce0dee5ab837b195137d604180812e69348e6e68df5056e348abc2cdfd1bae0adc696578384f609fc6e4578189120fe2bbfc6c90d6e1452bbece450b5e3902bbdc3892b515de62e085c30a6e107abbbd52306e55156a2a8daaaeeb07240de9220aee716146824cc58b0e162c66257378c6e18a4b9b57698b8a170cbb45699ad32172abb8c0fd01155dbe17e838106315db631486b7039a43e2701cddd1c060adc699576b851645b2bb4c05f23a95d9e0e2813d039e4882bb2c5bf0b8a5002bb1c2fd0dba0a7c11e921724020c62bb0cdd70b9238e2bafc6c90d6e5d762228510aeb705cc078876922661dd43c780b32eb3002cab55479824651e21aac3550ec9588e2259734980f302c60185fd180d4c6631786350d314366374962326313ea622490d89cff3e747d482b71cfd5d5e3259490aeab3f6c85c85b121615d4e82283c51fb55536313954ca15b16bc2d690acaea313c48c2574f90aa1cb2ba6c37d0e554af627592bca14742bc77e849b21455d2685a90a909363c0aba2d7492e8a269aba4c06d2cc55a7e38084f92b2158a62309628acc701c403a91fd0ac9505e2678324a3fb1c042789590864b161cba3969e80db0c944c5866d064a262c8fe89a3282e265c8e3898900aa008400f806d0046454cba48871233a48dc4c985990a62598c4d3974b8dea2a22ba4d2f9133d5d1e40a91ad24ae) (q (ReplayFast.packedGroup 6 0x2a241c18b2e8ff73384596838318f5136601c843701de01242ff84d90ffa1fec0b581770efa361c721936b03ba38e47234bef8c6218dc36485c10d6e1214262897b0a212e7e06086310c6e1b242e086b71c8227de24284c512f6033c28840cd82fe2fbc0668cac819f072470e40cd819e033431b83fb0c62030426186390b8204d4bd696c71bd20b9c1678b9e826b18c4314869a819b1b242df85c30d6e110c08683f908d603349c781dd026a519c2884135819a16fc2e1844307f211ac9c781dd021a061c10f40cd9c6a0124698842d026a347c0768281019a27dc0c081f327e527de71a8d15037a344c3c2c16b2d91033607684431c6a011468b80cd1a2a07aca4e87810f1a1e646ef40cd9a2e025c14080ed085a043402480c100a627dc0c092210222046c689876b02ea348488d828f1a3a346c1648223019a4f543dc8784826b38d422180c1008a04d468b809703de47ac03180cb0f021e343cc8ddf1a2a014c910884b023634840ba8d12a3d738d48f582c52f160b3c68e41359c6a04d40fb8d2ea3d738d406080451a2e07bc04b80d10f021e343cc8ddf1a2a014c9108111023604c46894135821a5192067c3fb019e03a407691eb1c6a1a4c68f40cf8b7e170c22383f908d60fec09a87750f02540c8f5810d1c6a1a4c68f937f019a033c04b81dd1a2e519636486b7043e06f4a31c18f0a214dfe16282c92ed634728f5c0c126fd04d62df85c3088e0fe423583fb018218c431b813503ba4e3c8f58e35270b1a3c6994ddfaa120464689948b270904d63c685bf07f603042e28ddf0016023c04b937f1c6a345c0de81c11a265e8c09a972f1ac9377e06083fb1bbe16fc2e1844707f211ac2e080cd0efe1dcc05a937f021a087c0428616a70b141c695537f8c6218dc8f5c4c31a5218e436585bf0b8a1adc0df976d039a0724b978373066e38946b58bd11ba5377e2df85c3088e0fe4162976b1bbe37a41648df9052a37ce31b86290926041417b4ddf858a5dac71a86931bbe00dc68e82c91a3d377e6f9810d058a5dac0248ddf1caa378413f8e3d28ce37aa72ac10d221d37ce086804905921a4c72a910f1be5395613a8e3d28ce37ea71ec42b2a8d32b62df85c31b72110c71a83f91a3211ac01b808f01d202d49c787750ee207743be80cd058a32b4bb58dad05921a4c6d74cad8f1a1f740248dc1085a32b46dd85071ab654246bc8e3d1b6205d414187689c7b5ec46e0842d07f64d5c2068519284532b621680490d921adc2a995490a2236c41958dab04fa55549428d7897df32b45f78dbc995b2fbc656817e9b33395428d8d8c9b2f0e0c3964cad8c6e0fec31880c10996130c6568e1c9ab309a48f44d4581823872656c6390d9616fc2e286b7037e5db40e681c906e638a46b693850b7e17141268bd11bad2fbe31b83fb0c62030426584c302fe18e436585bf0b8a32b46a28e1d037e5db40e681c906e636646ac9387049a365c5e8c31717a22fbc1c18aea9c771b242df85c30d6e5d741fc4e1d8c6e16fc31485c309260fe403a975f1bab04f470e4d459b2a351426586370b7e18a42e1849307f211142d58dba9a8b18dc31880c10996130c02286290d6e36d40e38d7921f235144ed9721034207c45554d458c6e18c406084cb098617142e18dd500be161c6a24dd58c6e18c406084c30b7e170403a807300aa274430b93569a8b071c6d989cb2a465c12656c63707f618c406084cb0986011436486290b8a170c0c980970b0216ac6ea858b0b0e32b44e584932cda00cc0888e3d039a38ec6a294a09c7b2cac2df8cdb0c721b2c2e28373270e31e45f5824d070647aa6eac5ab0d9218dc0c9858107f618c406084cb098616fc31485c50d6e38f466d8cdd2f3243e45958beb049a08f46d58dd5039a5e6a71ec42901de161426c87fb0efa53e271dc1dd04ae36ec6df8e398a66168a71bc7430b4138d62df85c308865e02719ce4f0936391a6fbc6d90c865a626f2c18129a136d602981232e41366e36486b70a2136169cc80b29a8b50ec0cd4d25887e5de20bfc17f2f55222e35e86c904bb014c02b854c82ff05fc28c8e3b0b8225ec2998e33289e361412e805100aa35146f28d251b6a05b4be680eb1bee38f421685e304ee222c45e87552c461e546cd8e218232054a6fbc25d1acf01cc03a97349a4b097402a8de500e601d471d8e3912f638ccbe38d670c6e1b2431485c10d6e06f40e5858121f2373c2f197351c7909760bf8e3b1c725f1c6b380410c521adc71b813d0ac24574b9b825d1b6a07240e58e1d1a4a388487c95311bee5e74704d5a5164d0976be38d67008204f48ae808d02fe38ec2998d851c6e38e428c816d2f9a09746cd81192722054c3cb87731c1234940788585016938260bf8e3b0a6636140b685192f9a38dcbe38d67008204f48ae825d1b3604640a9879b0f065cdc2b0897b1c66026c6a294fd26fe518c71a425d9c725f1c6b386290d6e07140e181a31c4243e46928df71482161c51c417faf8e359cbd5818b2f8e359c0bf95771b0a010412e976923aa07140e181bd1c4234946da8df72f9a224a12ed74104b9373e4fd85871439097671d817f12f638ccbe98de52f8e359cabb8d851c7201042e08147027a4574b9b825d29da38f42f18343189a1614614425d9c125f1c6b3817f2aee3614be98de5067e05bc020813d22ba) (ReplayFast.packedGroup 6 0x9f436486b70c0e03ec6d7916d1b5a088c3d682c5101a351409987890f624f541968db69a8b0c3cae885ec901b36ac8b68dad0446044404d80fd1ab61b243658d79025a0d0c0e393cf1b661e24be247ad80a2170c2e28045013600cc07e86c90d96517406f87ad034204b23d6c6310c6e1704101815d2b7d181e6e0817d1b5609f46dc84370c0e01442e185c5008a026c01981110ed6356a303c6c90d6e013c0258db71af20cb621d97790a2105f66e0817d2eca04d20bec051008a1b242df85c30886040c1fc817d051e181c04581912cf505f62e08bd11b6e10b471a8d19006e16fc2e28db102fa5d9412691271b5e0c3c6d680f3057236cc1968d5b02ea04dc3c597be82fb36c414185c117a236dc216804f0b7e170c22183f908d638d468c80b70a0e356cbb281751b5e03cc44040b78b7e170c22183f908d638d468c86c90b821adc6dd8511087205f438297b91b2a43c404880b70eea20342af85191b7e431c2588db70b46146c1018d78819b01b40668dc28173141c6ad85bf0b860fe42358d19008a35143c787770f5a02e405b80f3001a36bc9ee96e11b6135166ad80512a1235e4a3c81d29a430a5c8954ce39c6a110c3498ce31a3236bc07985bf0b860fe423585072f46356c6d8817501721dd43c68137061e35542f64ce38b7e1714b97979094ab0fe431b8629288d0ebe2e285c300a2026c1d740cd82fe033452a810d031e533c10f8d530d7a1b242e081fd03f215445e8c4af0909295622285071c76011431b862914aa124a1d7c3af0065295608286310c6e1b2436585c50b864ecc6a98051013600cc1d780e1037e04b4bbc8533097d0ebe36486cb03f207d409640cd82fe03345e88ce1075e4f246a943af8b8616fc22383f90d921adc2888187021a01142e0861714aa136c03984851baa087c1d781f92a3614f46c78c311c2e0cfc6f74ce1888e32b25e8c17f17a2354c73481fd01fe5bbc656c6370d9216fc31485c30d6e0fe48c0851097a305fc06684430d921adc28881870b7e170c1fc810d008a18c431485c109b61a642428d5300a213644258f05075e5ef429e8cd4819b03345e88d530886043424c85bf0b860fe436486b70a22061c2e08485008a01441d78e6897a303342e08499090a063c08694cf09b2354a597c5c100a201546a38d511a9a34f42f18dce89b31af4364821f03fa07e42a840cd8932011431b86c90d9618a42e285c3019a141c71d84931aa601449c5809b03f207d49ac40cd9aa603fc36486b7276e087c0fe8e6880db05fc066806d09b10ebe35e86310d92087c63d81fb21de153471b406d82fe030403680cf0d921adc28885c1093212141d78e3291c7394424d8e48875f1b2431485bf0b8611141fc8637092606fc3658581165e04b4082818f008a1714b36803300e601541d7821f031e16742b243af8c6218e42df85c10b4e51a430b8df32dcd01b60bf88e30d921adc2888bd1021a063c71a86bd0c6232b410f81dd00da07640fb81a51b1e35bc3a49745273a0eb40da406d80e616fc2e282490d921adc288818f00e60d8436586b7066a04340c781c1043e030431c820d06ea0ebc036491982d64e5a1d7d7b50d6e5e24b1681b5075e16fc469891911f25ea447e4cad8d921adc288818f0182011435e86cb0d86489c63dc1a1043d2f46221810d031e38d45e881f3043d2f46029818f0182011491093b302ba087a597c1fb1c71238e0bf8e3501820114bdb817f0a0e16fc2e1844307f211ac71a85c10932121406086bd0c6e1b2435b854d11c61dd4a818d271a563454696851b1a5e06f42c08d170b42025c0f5943d2c5a161c4f88dd491c705fc28385c109321214597853d0d921af42a680c10b7e17146ea814700e627a4125893911c608f46ec4b2f8f321e3428385c1090a1b2435e854d030e16fc2e1844307f211ac71a80c1008a18c431b81bd0b0216842d187431baa072c0a3868f00e607741b18b2f1a2e349c6ef8d14965f012401b808f01d2540c3b887a117a22cbc70595491c912f466c58da103d604640cc83671c4d2cbe0748037030e043402480c10c6218e42158b2f2aaa38f46c0832b223635ec6be822317a21a4c14b82e11afe022c15b82c911a52f466be87b51b224f54164958f1afd2cbe0c3810d0b7e1714137808b00aa2cbc8f4814704952cbe137973489b3170424c84851b6e126c6dc8dbf0b7e170c22183f908d638d468c95030eea1e3436486b709b2356c28881d32a1252646bc44d99c6a34640748037088601142df85c50a0e051c6dd842b09b235e4aaa826f049636acb9a827d1b81136609e81430182014ca399220819b05fc2e080cd09b236dc2428b2f173f12b46df4b2f8b82121406086310c6e36e4262897b1b761ff62d58dbc89b305fc2df85c309b2110c71a83f908d61ff4693938f03ba04345978d870302087a597d5030eea1e349f095091b3a06f46b447fd888638d408680c1008a1ff44fbc0570d7a1b2436586c30d6e488409e85112ef2489a3fec05728ca06860d0977489b303040bf86310c6e1b242e086b713ee05fc26c80c10c6e18c426185bf0c721b2c2e286b7019e38746b4972f037e0734bb68dd12222388c1b98bd089b303040678b9f018218c431b86c90c721b2c2df85c117de130c7248d691a8a38ec23581bf039a5db42c08d9d1c460dcc3fd84d919c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e424986951cd11e163d6817f019e111431485071c7618dc05c84930d26043c036804512f652643c28d111aa2351c69b842d279a0a0c13b8d41298234f23c2c7ad02fe033c31485071c7618dc05c84930d2611ac03680eb0f0a540c3ba878d2a121a546c94785a89e34c46938d15085a1e1413b87fdaf5a34723d6c62902fe033c2838e3b0c6e02e424986951ae502e60bf80cf0a0e01b471a80b90f5904fe2d78d6a817302e40e3817f1c6a033c036813f0ffa16bc6a68da31cc2529c4bd87892efa1df409a47fd80da05fc71a813f019a05cc05c81c70b8a16fca0080cf1ba635246cf80491c9e394c4bd86912efa394413e842d047d04fe03681730172071c083817f1c6a033c2228507008a1b243658051013645b48ae8111025a0614bbc808b027e5df4137829513ee1dac214842d1ca102e608385c50b7e50040bf8e35019e111402287fd01725b8486786370c62015c2618055008e014c03680cd02e605fc06785070d6e1b2c19b85c12efa20346e98e251a92362418b81e5272e25142028936901b01b42d784291bae36346f682710f0902e603687fd02e605fc06785070b8a16fca0080b91aca04dc3c789f7101a16bc6eb8e111cc209ec4bd8e45009e10a4899480d80da05fc71a880c94ab10b489949f7843201b2406ce0d079238923fec06d02fe033c2838e350f5b35ac2d78d6c8f2316fc2e2945b280247a2303c5bf0b8a09246e44497a1ee51ba1d7c1012a9d09e6bac80b4847f04543b54189850209e413f8ddb065638620bec28304fa38341958dd28287014cbe5413583c253f2067c06d02fe033c71a8e4a819f033c2e1817f0b7e111c1fc806d0c6e18a42498693026a37ec2d68dfc826b033c0bf84470c5216fc2e183f90c6e124c36486b70a2204f40a1804502fa05fc02280cf088e16fc2e183f90d921adc288814325d23554314863709260ebc09a806d0d2617b423585c1222a0624863823f0d1e39721d7c6932f0609e41398dcb2c26371a11fc23f056e16b46eb423fa89e220421585ad1c8904d61d7806c819f05fc02286c90d6e04d471a8511028604f4067817d8b861714029803328e6057c0b1922101b2080ca8d40cf826a1b2497485bf0b8a05f4126806d0b8205fc2219115218e08fc0c4944f1c6a0ebc0bf8e35019e01b407585bf0b86110c1fc846b0b821714a8187750ed209bc6ac417d826a1b2435b8511027a050c036817f1c6a110c2e09115218e08fc1d7817d00da03c401b85c102fe110c88a90c7289e16fc2e183f908d638d402285c500a2040c019808b011a09bc24b45ed81ee03c468f449783121d943b980b5075f34ac2d68d2c847f396472184391c9106260bd816d1b1505f66a585ad1a9904fe027804d1bcd04e66cc8e44826b392c03640cf807600dc68d40cd81f251c205cc0390076357205bc3cd1c1901b60bf80cd016e02e403680cf039618a435b90f9008a01440e59777030e03fc35e8631043e051c0fe8749036a38ac573914a819f366c07f818f019e087a07ecd91085a361a067c18f00a2011407f8445011609bc2838e3b0c6e18a42e081f903fa0ebc2498bd1289e1a547238d8f1cce35bc6978dff085a03cc3c2408383fa1d22036c0b9016e01b40bf80cf027203f40418045026a015c21d8bef18f638d44fb41398d921adca314135810634d410f81dd026a01cc0298055165e34dc69e9799273a0cfc1ac8d40826b020c10f80450d7a1b2436586c30d6e31ec09c81cd026a489a09cce3b008a1b2436581d901764574096813583f6353a07ec083008a18dc36485c50b864754a86805f00e2087a041c5bf0b86020c52a40cf808a18a435b80cf039606f48ea81c9088643e46ea89f7165d02e605b80cd02fe02e407e868f019d03f60bf806d019a02e46cd84470d2234fcbc98d410b7e18c431c86cb0b821adc2838d350c2e53bc1458d3b066a0b8418a8d3d1a820b1c19d8b58817305fc22385bf0b860fe405b80450c6e18a407f80b901fa04d40c78493075e087a09ac17f016e02e467040fd888e141c65640b98d1e033205bc0cd00da05fc36486b71a7202dc05c86912f2603f4671851081fb05fc066806d1a7202e405b84472e6a36c46d7827f1b7203ec6ad81750072170c2df844707f2014402286370c52171414582911b5a36ac2f6804d01fa36ec249809b00660444099878f0f2244cc11f9121067e5de46bc40fd8aa6366a05cc5bf0b8602dc22383f900a2011431b86290b8a141c6dd80b91b72124c21a80fd013600cc088811b027204fc6bc91c51aaa05c4137829705160a546d58db11b5a36bc01d833f044603ec24b40b98d1e02de09a8695088638d40be8dab0d921adcbc880b70172144205bce351a3236bc079817d2f2237042e08bd11b6e10b402785bf0b86110c1fc846b020636ac13e80450a0e5ee46dd80b71b2a36c40488189110202d488d81710eea36b49ab8d790f6a088c12d82c52aae36fa09ac1350a0e36ec3fe8db8865b0e6c54441359b8236e421b8d5b065a346407a81350c0e05d40bb8db12dc236ea303c17d1b5645b46d68223009a370413e803b008a1d943c5860727463652303d16d1b5a040402885c50b86028ca3c80331af204441a18496865b356c196816902d605dc6bc8dbb088a15942998dbe865b01442e185c5008a026c01981111ab636e46e0817d1b56) (ReplayFast.packedGroup 6 0xcfc4bb8c5512ea17248a4828d1a7504d605c80f3003236bc34a8dc2819f01b41f097aa817302e4693806d07c21b2435b850d12f634ba05cc0b9019b01b41f0977e8173345405c85190a3634bc69580cd1a2203bcbe78d28817302e46948d2f01de3444066c0191a32061c07394e28173006468c806d07a634540318067017234440768d1f0d2634c40de8d17023207bc0a9879b0fda102c2f187fc8173006468c806d07a6345407397b91a2e046405c80cf093201b41f086370d9218a435b84952962143205cc187298d006603380e700da03c407580b900325184688869322da34c468e81111a4e0f4c2f180cd1a2a04d468b811903be050c20584c728a5050e0888d2700da0f8431b851b1a5e34ac2588449290504d6aa88d2e819b03c400c80b928c21a4c69880eb1a2245b468e81111a4e178c09a805128f2033209ac06d0b7e17040218a070b92346a066c0f10032345c05c9765003203c405c80eb1a2245b468e8d1b00da51843498d310b92044469385e30b7e17040f18ac1040634ba00cc019019a01b41f097ba803303ac00c80b90d2a354a067c06300ce033a088c4af0495006600c86b700da0f8402885090d92145200cc051007e026c8ae80b922da1a4c2e285bf2802016407386bd0d96170400c813501c60b144278211049604445068143263e371c6e881b50bc60cb2088c11100da18dc36485c11aee35ec6be8d872f66088c1e993d5151216040bf87b2849717042e195188287084404d803f028628346b7806d0b92014401f809b22ba0444031806701ce02fc23593bd07d601b2108c0b90d261a54736413580a200fc04d915d022202e434985c50b7e500424c84b1095e04d20bfc06d007a16fc2e082230b921d440cb8cf6826b1b2c35b86bd0d92160c05c916d00b201b401e86390b7e17046f78dd91b4a391c733822307a617242f1949b19ee1fac3a88375032e326200cc01903ba077c9c584b11b49006605c809b00a200fc8ae916d01ce04d40718499096212bc00c8dee819f033c0a940198d921b2c0a4812d022202e403180e702fe514c0a8853d067e00641498e1682ff02e43cd87ed1c8e01b4a4d86931ccd04fe1e98406826b026c028803f22ba1b243658149025a04d408880b922da018c073945302a21464ae683430222379c19e948b1bc237ac1498018826b02e416281cf22da17142df940100ca1e7409a8343077e378a09ac7b9077e378ca808dcc81fb09640a840cf8f361fb420340b98bda38bc028803f0136457405bc06d07c21b2435b813d0a2901b60bf806d017202dc2f68e35042102de036817f019e141c05b86291c7618dc249813f02e602e423585bf0b8a09e407e826f026a2514303880d0eea1e3409b9509061e2204125868f23d25ec44a0460784de0a0413e8606826b18a40bf80cf0a0e38ec31b84930172347c140813484f302dc09f817f019e141c71d846b00da09e44a28d2f12f6349a13cc06d02fe033c28380b704f21e5c3148e3b0c6e124c09f846b0b821e144fb81132a1207943c794530eee1464a8190c71a4d27de0bf80cf088a27dc72397791b1d27de4bd8d872932367207ec06d02fe033c28380b704f218a471d8637092604fc0b9803908d6013c1fd8765085a04d44a2880d0eea1e34a8488810d1e369c733949901f922067348d93293236a2406c06d02fe033c2838e3b08d604fc3148637092604d44a280b90b7e1714a819323101a1a3cb978e02901b369c6a895511ccd04d6699868f1a6102de036813f017205fc06784451c6a2034bbc8db52efa27dc02794a70f1e04d42d780b71bf104d60bf80cf027e01b471a880d1b6a27dca53878f04f21dfc22297792efa013c0c2805302e600e40228e4d085204d48998d4d04de5dc2406c17f1c6a01b409f8173007202e406788810f1e20347268dfd1b1a012c730897b2efa10a4899828104fe398cbc98e10901b05fc71a88810f1e01b405c80cf0b5e37e46c48e4f009625ecbbe80b7816e01b409f8173007205fcbc98e51101a2952440c13f00da22042d795091b11220609f95091b1909e60bf80cf027e01b43c594a70a0e38ec23582792a12220471a89f71b6a36242d78d8c93ef01b46cf85af1b4522060678d171a2a526469742798ee61e2c13c480d817217042e2826f04d2516a108c0b900da03e407b8df8827f05fc067813f0a0e25ec6b7413f82fe033c283806d1ada35a409f806d017205fc06785071ac208446b897a3079a358a108c17f019e141c71a8d13006e01b402780b91ac203dc71d846b050210b44408d632f6220346af81031a6a540c16487750ee21da43be82112dc5220605c817f019e141c6b083cd00d9203621680b902fe033c2838d61050238d4689806d009e03dc71d846b041e01140c8880d1a6a01447d4828f1aba0adc44081d302da51e46ab480d82fe033c28384450322011488d8d5f0bc6344c05c8d611c7611ac31886390b820304a8182c905c21dd448e87b501164f5414782231ab91e16067817f0b8220345e887851b3920366a387ad92f6353a3c2c5c117a2554472340b982fe033c31485071c7618dc05c84930d2601b410780450b821e140288bd122da5d948f4880d2aa251e47338e47085a5e523c2c7ad0f0a20324a2c0f1294e4ce4a6e480d82fe033c28380b92be601b23d6c62902fe033c2838e3b0c6e)) (q (ReplayFast.packedGroup 6 0x239c28986e90dc21072473c1b509e2239a4b4c1b511621bb4451873500f20104022807d10ce218442f886923962054954875f264e15bc274819312d2144c2a985650b6a083cabd9474928b497493d9230865b23040da88a3116217b42c286d50dda25d492b92a91036208442f88890dea0cb44a285570e160f0c2da4975836a22c437688a309d213ac4a2897912ea1bd41964975910e22148e5883312e90cb619681b492f322c445181b50bfa0cb24bac6d50082011499387070aa6144c4b4c6e90dc225324a2c1b52652239e4c783ad12d1227615485ed036a0e9c1d0897f2ca62272460c5ed049623c22f6c8a325c2064c0da85ed073606d41d089568bdb4cdc35d85ec916306d439a824b0e9a225c1258a21136e162c0218ff9114623b411e8839128d228e2ee88a2915b1bb402080450da64be443b88711066467438392310aa6144c27484f309e2495c4f148a3836a0e844b84897836a1cd4125874d036a092c02190e300f2011403d88a3115a225c507897f06c2415a44bc1b5114622b436986ed0bf6010c87188b11182225c2c188e7128a273244bc043008a38fc32181b50cde225c4e488e5128b0e24464c663254523060da88c10c8643ac1d08962918306d44e6858321d522c601f80452bf122b601f80452bf222a61258a210086438c505864300ee00fc022807d13a643ac4fe845b2906123a451c1b50496010c871803f008a01ec03e866f2bf2228c5058a2113a6190c87589fd112e5cd473648a38086438c125803f008a57e445185830da61bb402088a9101b203438348a98da600fc02295f910c2217c8d690d30e4a161c2f693450d6e445cb1d89c891471bb40208045141e23c44ec86d52c76221c44291cb10664c9c3839231129a154c4f786e9241920e637485ec849701e4020804500fa1b8445441b5849619bc2f686e90dc2254451488a3036a26fc41c8589140506d60da88970b0e280a454c50f0ffb4fdc28a45ed80f20104022807d0ffa17b2451c24b144a177450a86d511e6260c17d834b2cc9177602180450dca193c2ee4897a68a445a41cc24b112220e4514489189e6010402286e10a2920e61258839099e2774440c0790082011403e850f21ce159241cca2525f221ec3af858b008201142d9880d8aa6143a125c041008a143c125807900fa523c2b2424b80f20104022807d04961ff627887fc8f0b155c378870a8497092c2f6c041008a1452125c5ed049622043c280790082011403e86d10dd21b9440688c1116222a444b88b70b0e190ca1a86b111220d4cb3245ed80820114287807900fa58842b2424b8082011437091df0dc21e1403c8041008a01f412588b12bd2159428986bf1071092e370824b0f0a010402288c9118222dc2f685bb0daa228c456894189e21452456c8ad0aae13acaf7889c919301e4020804500fa2032440c78500f20104022807d11922036af487fd8aca143a3f5c4eb28111ef6324920e8f7707ac79e47b3842a3eea3d6c7ad128e0d244bc478583ba17b403c8077008200fc022807b00fa143c1b08785043e159427885150dc20e4c0ed47ad869e0d4c4954785808201143748eef0c0f1b3428a45ed8cf201e403b8041002e011403d807d0552143c2f68803263e15942cc852f01c2475c17186910be2442a2f6c041008a09c635a86bf0a29090613882408b07190c32588e689b33d340f38fae897f1b4ca18449192c6274c1a58934883b25fc4a6834b14410fae2c980e084f3023c0748d852dc509662dd916b0f76485a12bd32706fe1ef2125c6df2bbd090e02a80510c7a18cc173421188765a5a0bfc1b306164cda0abc0370092515a0a1c1ef28f504ee1d38399171902e62cc941c80b3006403683e10d921adc05c80591af2072428a40598172006406681c900b236e4077814280b3006405c80cd039217142df8157280236ac0e18d9502321b2c31c81cf06e636cc31486b721f2016403683e10b821a4cbd3813b1a72025c0bf8db707a60844bd68dad26ae088c5448381048508466ca82570b7e0814562417f80322e7c125413b8b8a16fca00806d07c2072434997a70d96070c31c81cf06e636cc31486b721f217048b6813502224d5c09d8a8917fe0e0468341578172033400c81c91b5e03b40a1cd39027a04d601f85c50b864c3a05cc06d07c21b2435b850d017203cc07a8019026a36e46fc818f2b1e1af436586b702fe1b0c2e0843f2452146405c80f5026a050c0798df901d235248b68de91b12383419f80f5003236e40c780e91a92018c07386bd043e07740fa81572bea367c3cb81b5023202443d1839b033105fe0a180b901d203d409a8d49003236e40c780f31bf218c431b84bf03fa20f20a1c135017203d40798df901d235248b680191b72039c0a18089089a10fc72896c7275e02e407a80f31bf203a46a4916d1bd2362403683e10c6e18a424885bf0b82383419f8c5518521724bb2979e828745b46f48051031e362403685bf0b82170c20e8143219e022c706828d052a0cfc6e98e512d8e172462a41438c6218e400b80e301c251a4727413581ce01b41f086370892520c09a80b901e603a469f84b11bfd04d605c80e901ce04d40a181110f59050e0a186932f5a05fc6a88d470bc634f20a1c69308925eb4be1814302ff063c22484d92765050e03685bf0b8234dc6a88d3d1a82) (q (ReplayFast.packedGroup 6 0x4682468c933099e5c4a282c6550a0923060bd81790e1522de27c805700a64a9435a854c9093015c02890951dda126c84947ad8b4e21243d648b19ec2126c7b348ad80e201bc10f484980e201bc424821f115a22ac4e589db042a161c7ec48ad8bba224445188a980a2014c2d78ef503ca3d9a451c8b30b0e232a424c07100de087c42489cb1166085444848498042007c0288053109222ac10a8ecb1fb21eec2c28f7f135a1f6c0dd4897871e40b2424c05100a617742c288910b5e3bd47b381e51092229a448c05700a23f44765849b1f95212632c902d071e2124440c39b1149212602b805107625d1484f8215107316ac7e847ad8b4e01c40378021003e233c50289e10bba16142c389c1145655a41c7821f0376269c10a91408bbb015c02890a28bb7111c1fb86168bb3497492088568373001c15681b88b9b0b5ca8f4295ada621cc14a84db0ca6115cafd848d020e0f84036961105ed0cd637483348b8f14cc97a4551a6c6087a296c61123f1038690f80e501c2139c052866f2a59118e0038c88880f077c0a943e38f061fb4065800f080d0cde1e9842707d10cb601b80e90ea90bc625780e084af10149ba424b81ba19ec945415d800e19ec38184190bf2441c231826322ea13ec0ae8550847f03c4a6e423b830a14b42b2407d86fe0a7c17e823d0dba191c43c887710e2472c3df87c9220a437c15f97092ede0c741b4843304fe05d411f407b8dba0dfc14f8257078247c203cc0070d8e21248d4407785f60d2c4064061878a0f047dd404588620f92021c6e9060e0cda020c17102a500fe0e581c5040900d60038053232d007629b93a7005e107a00dc03d08e610bc948400780c2006c47d8007072a240200dc007072e0e744ab400787c6001a00bc1e903e23cc2003c007128e092c003894d0da6005c00e88771066006a00ec0070496253430e88d48037558c4954017800e251c00385fb002e24fc196895100c2006c03d85fd12860994ad14007865a018403c807700f601f41b18007124e28941a9801d0bf6005c881883911e500761968a25003a177450a401d84960cb451483870db6480c43b88332ac6260a00bc043008a176a003c07b00f20d8c44080070bba282c3d68061000e247c41c88ec800f0e1c36d807b00fa0d4c00e85c70c86480c43c887710fa472c3e488330ec201042fd86170e124c9c2e685cb0e1e1aac35686f1047610c418d81770fea1a3c00383cf0f86005caf2859d0b2e270ca0489e2802f018403c8077006a005c06f821f1d8248bc02482cb05e1001e01a8007007e16c4744400781e25d6c002800701664ce4ab5404186a600741c3920310ee20cc93e835300c2224448d883911d5007602180450082176c02083530cd6018403c801b003a01ec03e85d91122099c5038897083e15944f38557200a41b244bc061122a57fc44b45d980c2228c48a404180c201042ee8914808301e403e85d90aca0104022850e8bb319ac2ec95ff0bba225e1cb89988bb3225c2ec88a3874622da44bc07b00fa177430b4881849622042ee8a0e9103092c510835300f601e41b1888091231bfc030801b00f609948f048818496018449188f11073018402182eb047a47947f04831a05e3a1415d8fe2901b1b7499046658de24a2230fc6510cd61a6212cc64704b1160e37490fa865b0e94030832d12465874030832d12460e3c406432d8bba20c4196858300c2234447b90e110ee20cc0308041008a143c48f846d8aa64352196c32d076a2362196c8310c3e0cb41da8970865b0e2414d8665065a1c4c901916910f2472c1da95a908da437c49547538dda1c2a30fc6d90db6187a2c1c0610dda247a196c75311be00fc02295f911c217741968583107121461a98708907343ac47247538ea620c63748041008647d4406c06123551d4e0308753074a23da3a9c5dd00c21b6c1c58753122a187411e88770f924e0c47d4753876a0e2c32580610ea626dcb1f89068ea7438443890d3007e0114afc88a92c76258a30fc5dd127d17663278043008a17622f6c1630415107636c9252865b00fc022845b290106d630f82c280c3225c03088b1114606d403c80770082011403e895d075a261c1f18931049626ec19685870a1e26bc2b2819d0362571a196c2fb06961b54b3288de80c3092c030832d0bf6228c45885fd083a01e4020804500fa143c4408565265227e2248c34b05f60c6220ec8a311620cb444b807700fa139c41c81b500f2010c03d85ed092223c44ec823d099e0d7c20e8fe8892306d497c887910ee21c48e587c921a658ec470838b21be258c24882fb0bdd17b649a894d2c7644dc97c432d80c206d445886ed11460cb42f6963b1392238444889d90b1622b4b6686e9047a24d22f6c0611162228c0da888111ca25b41d6899507c624ec993883129590f8e1818850865b1b540208045110a20cc406406188a6228c32288b10b7606d438982c5006a16142f6832d1182154c2ab855b0aba239c33184cf2c76221c441888922b21fe442388150ebe43fca8e84a1094a024c92b856f21fa03c41f1804f2a8213bc3c0877f0ea61da43b9829d00c1239e020804513b2270c370920c91830cb40da88b10bda161444e824b13b1227686e90e92c750cb646085ed0b0a114c45188b10daa06d43768041008a227419685fb128a25a438387090aa6) (ReplayFast.packedGroup 6 0x1442507c3f90dca1442506c04b2ab210ac9344a0b81fe52122c6c1ef04f103f62c690e4819303e4385870711824b02008c11903d6066a006c12f0a21002e13980110f020324005800d01f9281e1468330940714bc2d049fdab821dfa4fcc45324a2162489c49f7828e0cd24f7d0f72995028605080be93cf1afc97448fb87860f1447d49e38e2a5b02448c45907bd173e32489e28a47190c2e7889086830d0429149e3806e00f4229858908fd173e8cc803b007a1b642e749dd8b264aca3fbc11903da06620d0c6fb080a197c22a84eb0fee1282003c007034127660038fa893a7001c89e49cd800e5dda4e4c0072ed1270e0039164937f001cae549bb800e55824dbc00725a526be00396d890b3001c42c499f800e4c4a4ccc007287d218e0038862932b001cb264501800e14024c7c0072c89262600395b6930f001c80f457d800e15f24c1c0072a4925fe003953692f3001c867405f800e017a4bac007221125c6003943892db001c95c4969800e4ada4b1c00723852576003931089f7001c27d4957800e47424a8c007244925360038fe6928f001c8a4484b800e212a4a2c007219121d600388749287001c8ba493f800e458249dc00722f924d6003915c9267001c88d4033800e00ca045c007011511a674982b71fe902ae055846891231b6489f484f9122217a2e6c71b2c5d0b7e154871f23ae0b9c16f80a3014e1a2c42786cb0b9924c60d2966092570e3419846c58d921afc36286b92cb9249e8f381f103d23d02491c16f02a115460c68550923f0c0c86c491b830e5ef248ac71122d1179e36a85e6920f1b6cb3248b78db222da0dcc0a9037105762cd815c92031c7c96748fb86fe5d8a47bc6db2edd23ce3258d9691e30e84bd2458d8b1a464a26ec45709b90bc608182f0827f109c09f48ed87125d5a00ec43f003923ae2ca8bd48c3f1d2c30f48e781d65502472c5932c51238607496e291bf1ba496243318dd20cc246cc1f52889233e2c7969e91771b5caf848b78e224bfa454c2012cad188638a8620913b1c0ca1548998dba47c2448c6d7281d21461e095b28f5b112c91d401b807a51da002c47300121dd405a8005001e006a04fd59526a6027ca2145e9ab3a0df41c48a308b973f740f48f02876f3f141e1905086bf001c0d894390bd10ace0288057056613041af85a508c25a3a1afc35f00a2015c159854d21ce172c1db88c51166229c37687ad119640b41c788808f5b454c37a8737117a196c38943b78566439c1af87ad076e25ba3d6c5cb05660d7c02880570a9a22443d6889700e201bc0288053043e1d34424cf731dfe07947ed47ad8b0a161c44b89bc8ec73dcc0f58efe8e271c0c3db45dd871e0cba2e5d1c705650d7e159866d119e014402b82b30a9a01c402980730986113c31e845708c2270450285850b9628ac51392f910e246743b1856f134e064c93c898506be254c1a58ee103d63d422e5d02d119e01c40378021003e0144029838f0376502a2a6c6270c5a130a159c2b3119e27842a68a2b0bba172c4e045dd899e162c45445cb8566233c3d6845b2a2e06c41cc89a68a9b0acc2e5854d1381172e15989e1119e01c4037805100a6133c237c21f0773085479b81f11d890ace1dc87ad004a01d442883a70b96229c1fc84cf09e60acc23785dd0b5222dc2a9889d118911be45d88a700ea00941fc806f003e008c039858b08ee232c3708249017e224c28a8e81047a051c44c42b3874e0ee445d85cb114e01d401283f910a2133c2dd86630e2601bc00f802300e621244628249017e224cb1d8ff71d2a0acc23788868b970ee41d388bb0a9a232c32186d90f5a116c428805700aa194c24683e1118a58ec44391cb0b9617ec2fe85f511792356089816b27ad2346037801f017d22a60288053115115363d6845b0cb2545caec81c72ad10ee6428854d07721eb446c88df11c21b6c46885ab11aa26e4376963b110a20cc385834b12bd23463d6854d11b22384468866300e2014c03988d5137258ec1d8888713121fe40d8951706be257c227834b094a07c47a748df91a223642a683b90f5a177446f85a891533d944548ef291bf237c470c8d51265237e02b86db11be59a44da86f5269e220a46fc4f900a2014c32b95d921de06c40e381bf2b160e2c1c088dc91a3236446887ac91b315341dc805100a6162c2678f651de622a444c86db24a621c4869963b118922a6038806f00ae237a2a6c54d11020ee4454858b0a9a01c4037805700a2014c46c84cf1eca3bcc46fc21f1f9123661d8898a91a3235445348a98a9a1eb446a8989075a257a448c3b70762256a2a6c7ad11a222a44d6854d114e01c40378890915321441dc858b0f5a17742a6c5a909f258921dcc7ad0a9a141446588a92bae0ee449248d18f5a116c0d895169153153428288cb0762268a2a6c54d118a1534454832f144522a62a68a23071e0ec44cf454d8a9a214645583b712cd1536376963b110a20cc42888cb113211b444c86d72c76221441986ed0f5a1534385834b1141153602b80530aae22bc27c854d0d822284b1383ad1149214642883b7130121463d6807100de21442d488918bba22a410f889090a3195436f963b110a20cc376802300e6235446886d7048e175c2fd885091a313e4b1d88890ebe015c02988d10aa61534360892d2c4e0eb449748d588b6)))) (q (q (ReplayFast.packedGroup 6 0x63ca664d6b809635aa744c30506693a0e1e290209c6f3cec0f68f7c879b064471b4163879a058a740c28716a13976279957525665a126e3c93b1cb936766ce8dc69cfb10fc210470f888a0fe2386c34918711a8e38686a30e1d39c61e083c31f551f5e14f87d69cdf23c4535839b14f939a637297249cbb1b94b9280329cb3161c3524e3f9c7e57b2729d4b7296a06ea725c385164d390e5f2858717bd38fe29787c29c7b3d341a190009c7708bcb594e3994620e045204e37a8b2159271ac03312760f7a719c5870b1633026d0d427078a3682717c5af2111013e027804d00923b4a713c6552895387621b8dd29ad7013c6b54dc79b8e3c1c0b78f109c2f16742c781ba9a8b09bc1358d449c173b340f88f3e9c0710fc91d4dff9e0e07c47504dfb9bf63d3c19d8f449bf70cf41a190029b7f0cf41a19006994736fc65146078d76181a6fcc5850b162afa1e6c3cd20960f2c80e4df3845e00ca0b1cfa502c63eca6f7c4c50982117c20f4aa795562a9c5548a5b2a4e2a926ccc0f71b3137ae3e18de78cf249da651cca31d7607c47914d739ae636626cec1731b3935ce07d8d72801300246f3800f807a1da43ba84772966003c9484de78eea4f4a115c22b049a171436742b5856a14921e6c3c9079a40a26f1cb39037523be01d85c9086623ba6f0c055050e022a6efc1e71d55376e31782a70dcd374e01c945e9b9f0f0c78b4dcd83ce3ca26e5c2cf04f13726217877a9b8f05d40b9816b1e65370e02a808a9b7f328c0f481e71d4936f61a1939c8f7708543dd4dbb9f5a40bc1e490269b6b145450a953f011536a62d590409b4b36946d480f501de39ba6d4ce7d01d23b126d2c0f101f203ac7384da187864072009c42d0025367e7c08ecf03d63d026cec17902da3c226cdc6cd22aa092419a4d99a6de4da476c4d979b2e40dc81f4d978b6216b481c4d9583d2079c74f4d6d828e35b498b4d938b5a41126c7d0450b5a41026c5d02707863eb26c4d0451b0f16bc81e4d8583224ffa6c0c07106c135fe2c386249afb05bc7864d7985d235e26bdcf551f1207ac7724d79a3e635de1e583c71f750b86155922b05c135ce0768ec49ae3015c21d808a9adf051c0ed4d6d851e5b5a6b5c0491d5d055608981549ad33c742d68f1e87bb4a7c20d83dd0a290ae616582b89acb023c0594d6383ce3ada6b0d2812dad357e15b852494ab013c52a4163878e3ef2091c12302c535760c080ff2f81356e32991be9ab3539c2b24d57909a4d1ca844d55887e4ea26a9c03d2521353e0e585149a97325c1ca8c529a931c6c38e85a49a8f046cb354787893653f43c3813e85730ae413c4d459a8a351c14082732011351e6a28ffb04ee40926a2c275050609fc7fe4d41a76a0cda69fd3030065328e0f781e303da3a9a005c2c900151eee7bf87bb1d9502ce65180b29a7b05d43b54d3b9a7611cc74d84711d2d11ce2398475213134ee84b8e9908ee42c269ccedd093640d2418c27b04fe3f8a002c42f000911a64188e8308d134de33b85992e0134d626785b3104a208c41988152d121c2a409c55710265b42357c5fb2bd90fbe1f780328d4b192c14d871108aa199c3528847103221e48c686a726191a9635786a5286934ce32f94049a5713ac93a96d09a4f155c45d4463831a043423140798d9601e268fc3c1242d34762c2950293b301444ec4d178452091a689c6370c62130a204c49b29f21e1c2044d078ba654d4a52400180964f0406580010ea91ec607f81fd290e12e4ac140138f621fa40094cf78212110ca704ce38a820812656c5d3224d326628d81131015322638893ec8f7707843dd4b3980522ce25a8c22f04d12d3e7ba833d20e92d3617e8301179d2d2e1d5862d29ad2d0e838847520c92ce6013830c965b0154145808a845708ac1264835901a20d486f42bb8576172429243b595ca0ed45694b238c5e189c8ab4b15983e0bec5ed4b03a33a4972578c4eb10a51c8e30d86a70e4615aa56ec8890ebe43f251dc5fb18dd26562328467006523a618282488a4b14945a883a1160514962928c9915b91f6e411953a8a4b322458a88e90a4a2d0c4ca8a3a8a4b322458a87db0a4928ee51d8b028fb7161c2c28b4f0fb62c8a292cb0315e22d342928a3b873e28ea578c71519122c541548b4d263e1f0c581870116962ce42de855709d622ec98e8af08a4b14942ce85970b3e2ce45a18b2d0de2155cb688817233a1cf4419882104ae4dd42da8b4b07f6083caf685fb0d222144386483f962e5d32292c5250e0232644018adc8a4b326456e85251696201e37f88028a4b2ce45819195195a2d0c2cb8a3b029e164c59686fd080a338c2fd885d107e201c29285571699338e59c8b4d232a32b45a18593165a101458185971476053c37e85570a4a201439e87f9104a215c5919603237132b627591950fea2d2c6568a3b0b3e2cb45a6865f0bb210142ab8b2303422194670c4cb0bf646e2656c39f160532661ce8b0299130e545814c7b871e4f62614c1a729ad2ffe2cb93ba937f11944df46258b6e18943954bef8d9e14341f0806c933316544cc4a25944a4ba203dc2fd00f506ce18581b306dd2f561a586f30e152f46148829706692e7e27082f501aa15362a6869c972f30bc1ce8b96965f1924a03925c94530824106821b02c528961c689689443155c0644a15acfe) (q (ReplayFast.packedGroup 6 0x5874024482fa6e256d21bdc82f2ea9027e1bd90bc809301244db809e8793443411482dd056106d68418fc10b6241fa04fcd97013e1d34baa409f9b2e027c7e081b52119027e6cb80490e3a1d347ed83cb0792085482290730bd21a3408786832b26069c4c4809f03ad20de41b8fd89b2f01244db8e91013a01247488fc306f6365c2f493f1074e5e1a748c74d105e012474881a703ae4d4ca6b4e91a20220bc2d485e909b613842568215129a55dc7eb8f411f9a146c9a88c8d0b1631aa725c0872729365e38e81a703ae43c44fec6811f7d20e67de85ad0b5e41f241bd0af0b6242da1dec3bd07763e82417d0ad1fae16ac7e9409d813a20e47ea409d8b5a16bc85540499c9620bc04e871f106e420c7e0817b0b6241fc84690890d2a1a3c34086890b4a1684258902b2116410c0ee84991dce0a0421c8e9129961df402448379c9620bc04e871f06ca20dc2d285a11e7e0774ac084990cda075c0ea8d4726f244247df8d971efa3b2479d8fcf01de025c9b5811913f93efe34490429b2f0f2c7df81071b2d20de41b90bca08704240504e4b813a20bc3a68e4a9f7f0f2c1e48d972b26418c76cc5b120d1392e14a85a1217920de85b8fd90b620f2c8578695208520be882809d105e1d341bd85a107120a54ad2482f905e02743a6837b1e7e43b45a3838517f520be3a68585013a0dec2d082951e7e43b47258e4286f73f742d690ba836b1a541e2902a813b440c04e914b19510276881809d06f6445204ed1031f7e32546548c8d0b0a31cc04e8bd91db23f0c2d08d5b238257ec1f08c9b163602bc323823d21be20bc41b90d30f8206d48ad4ed9870a2c6a04ed2e9028e43b436684f709ea143c0ed96d7013a00cc24482292ba6168476c4fbfa22244127decfbf0b563ef27e1cfc30b5a4212888d10306f70e6c1bd5103a206444488ac74d21194446881874d2211442e1d08c14a2130efc7ed51038b0e440c882910787122c4a882c74d2201440e3a6837d2203421c2d68fc4a1fb32042678c72a1ef040cb5450538d0243da6e8c62d0c661a72477c06d11de006c6e84e838cda136c829887290a321447418fb68927124c340863e9caf01b423b84711a51331e72b8cc681c3040c07050fb8322472287bc6890c7d3b663a68fa49b773b646dd50e98ca659b44ab46998cde596434c4f2b8c963caa86ec44d08921a6a86cc6690c2217c2795c29f0fa538de7958e369d67079c0f48eb29e57079c0f18f2a899319b426450cfae1a3412864c2dd04c319bc131826124ed42c62249530a12f1134224869ea12b4264a4a90a4a12701b421984271c9141b61a783531785415e654839518cd414ea9084c286d70c2c1b5899ea09708547ec503f878641ca81cc66b2bfd40de85293e9202d40b64a184c4a0530bcc17a808a9387069c4e150258c92162c26786248e471cac391872890ff161c43f50218ca6585a43fd10110fe1ca280fc6430a4901f643c807d2e6536dea4a8db6a03b487416b5009aa064e644705007831e20f2802c67905523a041735003867a3c5a800ceff214a42c424d89ee9ffb3f741e190749dfb3f647b881e51df93fee91c872a9fef4b0c3954409885210227f4cfe903da07bc75c4fe99d7a07c47974fe787a6109c2054fe18efa23827e8c7e90815213642683e30f353ba63b9823e865b04641964e69861e246263ecc7d1fb912be65184b1095e525a002c0f5000936067748fc2973f01cc6c04b4d8e2a575258acb4d1629101e3378b9e865b05b4203404980920cb20aac16b02a934de27a8e6888bf117c69b4d078522341a7e5c66d2d4d270e46789c29f4f165c7d349578d9a255a7cfc6db2e9d140638e850093131c744c44ebf9dfe3f6c0f08f949cf73e6c15b8e7a9d533e7c7a481e51dad005e00b8ea903ce3afa705c39d072e29aa6b1ce0b03d2358a09dc3a302753e967d290bc9f931c04af04fab840a14cc10449ef9d363c7c77f8f7313de21327d4cf4b067a409a6c5c0611b15004604b80109e8f0cf419d8f469f4b3f742d790b49f471184a6b4f818cf6592caa54f79ac9614027b2c6e527cd3d8658e839516153d167389023078a3ee2743ce8708ea11dc8294f3f834a06c42d24df387160dfc6394995932a535a127c057295210546f9419f833e093a798c103250d3ca694190d49e47073c6bc4f11828e0d6a784c0ef01f63b72783c0f301ea40f2782cf050e8935866b091249e0b1d1c360932c9de705cc0b68f0c9ddf5ca47e24eed9a2e18fa770c97f2dad3b662c58585176536f67a58fff1b7a3c52769c6db0d41379e3fa8de69d9b116c9794ecb82d605d47aa4ec594ce28b41c18a589b3336648244ebb9f8a16bc8464eb7872607526cccfff0bc640d205ec0bd043a075a313c6272d0535ce6cc8d729d5f3d2419d8f549d5b1e8c0cd4eab879241ca753c9bd0b0a2802750c585168d36ee5ca858717211d8e3b18f949af335e46dd4479896e11e26cfcd9f1d423af40f28f2e9d4b5c448244ea183c2077c75c4df99bf22a742c38a949d3f079c0f48eac965f161c5974e999e7607c47644e359e6e07b47bc400b82de002a05fc09d017d02b622e80ac96a344345a883349a7f285472e448d8c5218dc246493f87823e8a0cfc19f22490fbe49f83ef1c6923a61b681b31a7d067e474819e9d2f1bc437986ef1885002e19f800a9d2b) (ReplayFast.packedGroup 6 0xad403685bf0b8217142e1877b1b8236e4bd08df5089a5e34596842f08e203eca55826f052236b46d88dab009a272409e8033011a203c68c9791001e1de41ab8b24901f18a435b81cf21f25e5c704477b8ef616bc728477b803203340c5806d0b7e1704bd08df5089a5e3459694ab04de203c2d78e4f1bd23834694897b009a05e43bd480f839e381a3bdce41001d0ad606780cd136616fc2e2877b1372203c0a381cf049a0ad24dcc6951cc9203e06780cd1366398c3fd832b101d1fee03683e12ec2375a3bdc06d019e03344d98e6308660f842df86290b8a170c35b8e4d027a051c019808d1cc225ec72283d30ef634b40e7813521f238a44e68d131a9a093424d97610ff526ce2df85c12f421134a55880e911717f467d41399116359c02b805500a617047318ded1c8a04e48e848e38b7e17044dc89b50bfa26ca246c05100ae344c03683e1091a359c7288d5108e2238c4d646c9915a16743a6453d9ace015c02986bd0d9216fc2e095912e8614f44f689e913d617f47334ea7821e11244bc4e11852e4db26fec29326d926c675385870b1626c215dc2bb1c5537667148e11078e37f215dc06d0b7e399c69782bb1bb147a60e580cc9baf16fcbc28524856b01b41f085bf1c5237f47318dd72ec20ad2720c06d084e10bc72050f7889201b41f08637290643dc0378ddc91df006410b88eea3bf01b42df91dea3cf01d403784e69b5f15040b240fb803236e407d8dae95eb2b9c9bd8af4a3cb0a4419851df9b5636cc68c82bb1b8147462f189eaa35710e4aaa469980ba1a62830c4f3259646a2757c5ad20c1130e0c28d552972130a744c66b1d1112de25b866d09623a26a90869c98cb31941ca8ca6867b3abc19e91aa9a930cf47b945a59a9216924a4c2851d124a522e8c64f0ca617444a4869ea38b1ba436093da9e8f5c5474482b0845b18bc1168f46a2331c7488c51c38b4e4f8c2d45177a0d2295c1a78a649eef29e42ab8a709e4b193ca2545a58b4a45dc2d441e383c607b40f38f7683c73ccc0f18f248df3470c37986f9159d470e53c86ed14f942fe38f90ed0d1618fa382c705217d46feb938faea373423484385ab2101231e34f93c70d3922d697384470a1d14d637085352ea1148e45a8523118d46d6335866d0b4d144e35a851294ab09dc52a506d8de641b26bececb1af946ae1a1900a8f0f40f481a8edd20621e1c7c14f479e8e09927dac62f23dd3d1e296826c9e8716ac2d78fb49c7b38f419e833b1e8536fe2f5978e892736fc7a38f5088bb194c38f845d055e124a836c6ef18c11ae61a98c1a8a971ad435c854a9ddb2d641a98b768a6b0334896452b8a6a14aa386ceed20da1c3225ac0e3056212d289bc39b226d44d61449134a35313cc2884f59a10a146c7ac51a1978a0d3c5f94eeda0da2fb232bd4110522195c77651999856133c61c519786920d4c62242c3847a191c16151939066435a884c1b722112b7656e9232a3030a7c38b95ae897f48c425f88610c365a928bed70f246145d62fd83fb2bda2a228b6c2332a7121160358765108a1d4411b8604a2d7241c5d344239cfa108a8b4c4eb0c412f5636b8bd4a2cb1b4ca17400ba03241d4781800b1ee93ec61e08fb0a2c35164499515d8b7a19844f1515b8062107a89ed13d178e0d3c5fc5157874a0e845b849f9832627e2600c6d30db62fca211cc01084545265dd839d18c54506175829b057d434632590d0a27b0d4c89e513fa69a4cf49998b24a27b2fe41a48c4e8247082c09182088a271afc28951398da61c1a89bc3a52ecd447e88f8420a25701e493751238dae504a890d5f9218e3f2a88dc6e50ba9444632b911093a7274cb768243135d44264e9817f2c225cb4884511187ee444288ac66f243601e2888c6e5289544262338465048600ca3a7c3ff0e9d1b2e35e86caa20b17ec881c2332a0d440690187270c961492644c6db191143b615482f6a16f062c70150ada29e092c02a9028a03f1b3480f400b81da002a855c62d0c661a5a845c05d2369422684b93b2a10703a4a78507d9fae40ae1e1906e9c17382c815506986a60d2453c502b94920e54523501f92da0dd27f0d39d2a120e747f08788a02b0e8c1cc839f16d13dee4b8858097df5b2c8c246cb8d6e1b2c3648bee9e7328c41ca8a2e9d672c642ab8b109c6b3acc71a4dcd9b9a3dec0f68f388c271854309808a9fb3078c7ee4fd38122025c7394f7fa43e1a3434195209d8b078c7ea437f86fe3b12056c2ab01593cb67968f7e9f9f3db40f68f909f874a7c89194809f7f136c33694c512913ac67588ec685e346143a6402b85e200aca7b4f2d83c6079c796493f8c5e18d434d43bd877a24fc7d74f27878a0efc8174eb383c6079c79343cba11e0f2c8234107820e028271cc33d124537360f18dcc86ff38e41bf838b1519132641d84c89d333acc74c4fbd9e3e4e747b940038db60bf43e94001a78200043aa878100064d9a7d0d0b91ee6146c8524f7f9efe07b479e4f6b9ed60d0c80a4d17844e345cab34f7d842258048634ea1ab4a3a847044f3f8d7e1432264c21109910256b4d94d68127025404988469d63079c0f48eb09e77042405f4ee7888610f41ef4ec98c96407a748c6ed27de1c2241cccf70a1d20dea0689490d3501260678048813b027441b41b5907206d26cbc399183d26261c28b1c8093))) (q (ReplayFast.packedGroup 6 0x485265ac5bf02cd32ae27886e10b9923ce1c29571240220323ebd1c32abd1dbe1fb92968ad3197c2de84550e2e192c14f87d723021dbc438856911e531ae30691e1044e541a611cafb072a2c325c7c3a107360e941d38b8f181d2f7668b8227051a58625c7c38f14da56045b54b1f971e32f468c8a93163e32e25c7c3a118452c7e6918d1b18d63e9c65a8cbb0da6573c0d28bdd163e0e1c1a988ed0c9621dc3e488330b0e34942cf8cab0d4a50245c786ab0d624cdc384880d06321aec2fd9103196d34968d38c23073a2e3a691cd231a3631aa691d653071e5caa68dc395184534661cf8c228ad7161c1be924b0ad5345616e8487a78a121a42ac6db21c20e2c42a4d138c961c9a688c3a7074228ba663c395179d32661808b5892bb5794a6d841e890f44dc4ae4481890e120426443e381de126c1f14be182e2044c9cf4a0d8a3641724fed5bd1e4127e62fd9138939b3f647cb44c58cda13124e4c66d1bdd26e62028d2a93671ba4ab9499fab2e5004ac7833092f70e1c1c48aee92bb2dec1ca8b8c92af0e6c88549358692241a48dc64b0c922c82480cd47224923be1c686e9060617144ae84e913f1238e5b68b6f289a2dd246fc0a32a7923467ac9078911732741ca8c5a90eb040c930400180024462437c0011d1112de00084b68b4b00042d2480f800247123fdc001217d195e00086568a57000429544b5800212d222ec00108b9041e00081068fe300047bf479180023a0a3bdc00120851de600090528d9f00044fe436b80020daa23cc00108f11b2e00093da85c3000417040a180020282361c00112011af600096ec81c3000407045cd8002173235bc0012a4104ae000812a8c7f000489746398002267a31bc0012c2118c6000960a8c53000488b42db80020b6a2e4c0012a5d171600088de85af000416b45c38002510a2e0c001265516fe00087f08a8b0004437453d800221d208fc001023d1426000912c8993000431f449580021b3a246ca6f05f6296a217c4e92569102e1e9840a86af193cac4432b8cee40b216fc6770f86587c863863d2bd509261f88248857755dc65142b58db61b645f04277829e462c79e424fa23a0004080901c849b4b647ea422d8dda1c220c4d1972341000e1c0800282fb0aa488a4179a18a447a09cd5fb1f8504d67bd91ae82533efc34f4111a412132207dc2d10459033e1a38d7c819b1bb483640b780ba3de2041c5851a6901b633782de80d305c45064059860e255a00cc6c1049d00260948de2800f10ac64c40018d6e18a431b806d07c2000400480cd000e072c0de81c921f2475424a89b08013000431486b700320004067818f00da0f8431b86390b8a170c004810d0892033409e81bd039200cca41920b27e5002600480cf00021af431886290d2e1a6c80380cd1baa020c3a64019a3d243e2004c001000e01b406681c9001211dc9c28e56801301b41f086370c52033c00080cd039212540e589cd0d6e43e40a389c92f1a0a44bd080071c8638246f98d22800f000403680cf031e00247318e65019a072c0de81c91c52368c696800701221a54726883d1236537c0ee8d8d0ee204643d083670331002600085bf0b825e8422694ab019a072c6ec40078ff60cac6ec400180da0f842df85c10b8a001c039805500ae359c00093571b82282412494548003001c6b3805700aa011c039806d07c218a42e28001001211ac3c886e711dd002600480070b7e000429e806f00a2014c03a806d07c218dc36188e30b0a11dc36580cd028e5d0c90380191cae345468894831a360794873859b0b922aea00cc8d1000d002600381390012003e28c97428003001c6b3805700a60164037805500ea01b47318d911c9212340b680010932139c2358791003500066b380531b2201446a881e502da01546f8805721260164038804700e61e44000833f06c23862004cd6700ae424c029805900aa011c036803d1b1a37b47228e6302da09dc1e985e31fa21d52003c06d07c2001cb9b80b71269001e2df85c5001e17ec06681470032001c004824d23bd002603682b50032001c68c8477019e033400497cf0a3243dc6ee8499022236da003c0190012272415a800f019a033c03686290d6e001c23b80691a5e43e48588ddc800f0ad400c8009001e03340a3813d139217ec06785bf0c52171435b80fb21f227340eb8ea11c86001cbdc824d057637cca448df91a8607946c140fb819a5f3c28c806d21ee377424c84b1022252547234019819e0ad400780cd00125f3c28c8449028e272431486b70fde073c24c90f9139a3a8400c80698b7e17042c585851a02222c67f40198d6e18a487c806d292a390c6f98e2312f638aa004c2b5001e03340a380cf031617ec03683e10c6216fc31480691cae1a6c8e49389001251546638db08013395c0368433003216bc0be8d291c1a05e40044069856a03340a389c900da18a435b81cf21f2273475080691b7236cc2388df31c8501a635b862921f216bc57a8e24801f0ad4067806d0b8a170c06680fb08925f3c1ab8dc1003204f40a38033011a04d46988477016a1dd43f180691cda399c34a897b0a663804849944f0312003a034c06d00d205b41f28d9107a6349472441358c521adc28487ef039e04d46d390f91c5a27346a881e106fe166c7334357819e03ecbd0868f0a8903ee06780cd0316) (q (ReplayFast.packedGroup 6 0x13428c81f71f063b7404b802d1e9604640ee8449087e40f481a8f8129fa16843bf85671d5901a602a904703fa3b740fb8f83003a01a482080cb04ce177c11f8449088a10fc0bc40cba08e07dcb96801d019609aa0bcd035207a40c41e9840880d3411c0fb8f83005a3d2c08c801d03ba01a43cd8e39204e0994978972d019501a60268519005a3d2c28d903500d2412482381fd003a05e421e903d1e124d041428fe282f307dc0bc826483df3b7424c84ad26d63c2481e417980625cb420f80cb8fea121a034c4411b7e17ac8ad404da08e07dc7c181dd005a3d2c08c8179208201043cb8069207a07f476e879b0f06025c78480cb099e0132034d04703fa3b740f7822300aa01a2111c223047f00744dd422383ba00b47a5904703ee3e0c08c8179208201043cd87ed03fa3b7404b804b003a10942258443087a40c481a803d07a6102c00a85df1b32088413441ef83ba00b47a5904703ee3e0c08c8179208201043cd87ed0f061e5c3c581fd1dba025c025801d03de10942258443087a40c481a803d07a6102c00a85df1b32088413382c511c20c5c74241efa08e166c08681dd005a3d2c0fb8f83023205e482080410f2e139c235804c82f300b47a5904703ee07f476e801d03ba063c1118179021a07ba0bcc1dd208e07dc0fe8223003a05e402b89ba82f3411c0fe903d1e1200b47a581f71dba077481a878702f210a4426825a84471124222843f0f0d07be6e1808b1ffe0b7416797d080d33ffc16e82cf121d007600e81ef1f050076034808903ba088c11f801d1f5a00b47a58435039204e42979046803b08fc111819300d20214107801d041e41140e98d870a0e411c31387ad2d69007611f801d068e07741f38f4b1e4610d604280891ab23c521f3c23f1aaa01a211fc01d068e08fc7a5802d1b1508fe00e9041044611ac1a384351f5a0f9c3b9878b047e3a149d88f231e290f9e00e811903ba0f9a21ac11903ba01341f3c7971c7101363b9878b062e3a14a81804c862f07249d88f148447088c8234313a94e3c52111c2231f5a01a40408089208a0c4c2738d8686273eb42568d888447088c026c04d1db9088e00e802d1e9605bc01c834704de020404481dd04463a147d48e3921061e5c3cd84990ee6055c2739503099a40f2111c02d1e960d1c0ee81cd039240bc0facf1506263ea4ade4069803a07bc7c182231f5a00b47a58119062e1e5c3d180691d0a411c0fe8edd012e0734696902e80d3411c01b801d206a088c7d681ef1f0600b47a58119062e1e6c3c181f5068e09bc0ee81fd1dba3ea4074949d29fa01a424c903d2962410218bc02d1e96077471c41ef844607bc7d64223841e088a0fac1f5005a088a0fac1f5044700741a38d8a83eb07d40f78f8283eb013476e8f4b08d600740ee8119012e38e43cb87730f46540c6968da71d0907be0fb904682f334e4026c1fd208d007681381ef1f5a36248138297003a07d40f78fad051e3f8c01d8081011202144998fff009a09bc11190311d4a0c5c3f7846b09165ad4822852d0cde517476e80eb086a54640bc83d107ce16b43f090410eca14dc0b68f4a886b412481a8d9907a6181442083e6862f409c00e822303de3eb40ee8499051e0a5c81881f51fc600ec0408089010a24cc7ff804d209209bc43980bf1b5a4de47c18edd26d61e043ee8769293605b40bd90351e963554820422399ee19b424441f5a09210dc219842d207a40c481a8cf707ae04a200ed02703de3eb4742828f1fc600ec0408089010a24cc7ff8223052e09bc0ee801d1dba0c5c0fa8f4a862f07741378081011202144998297051e3f8c7ff8223007607bc7d68e85003a3b74078904902da0c5c82093410f3634a47c18201208d0c5e0b681491d0a03c414b90490102022404289331ffe0a3c1378dbd1fc600ec0268507206210cc89987650f361ea469495531f060714234425b8a0e3c520fac203208d00760788fff009a412404782cf29461e043da93df04b60d0c2ef8d991e960074820817b2cf107be0408089010a24cc7ff828f03ba07bc0fa81bf03823b7474284691b9507be0408089010a24cc7ff8f8303de072c0e68f151d0a0244823802d1e9607f476e80e9092d07be0168f4b051e3f8c0408089010a24cc7ff81dd205e07bc78a8317068656f20f7d02f1f0600e41478fe300760204044808512663ffc111804d00e607740e48e8501221cc40a38af506ca5b6c1e888e881c312c40704039805a3d2c08c81131b223e0a016cdb11aba3b7402d8db31e2a00e40c08e0522e2057c9d6821f27e64d2c7c1802d01ce40f404b81ef208e171c6d78543208240d42df8177086a5284374878106b2091c3b48831204d36ce9428db183f6411a596c44b165936b607880eb1d0a4de476e4dab811209bc20d83d11aa5369e0e6902e9b471264a4e4d91837a3c526c6d3a52a09360e256929e9afb0854aa88edd1e4e071c7f08e849acf05b40b98f4b250a3c52244ce05021212242218d518142193caae4d4d9dc6419424d905c941b283483548b191623ad26a1c5ab217534d62d8906a9a63021c41e43f387e6123a697c1b1132934b61b387f69a5304641a18150892f07c41a18497294534967b39065067e4042691ced7067e3ae268cc5bf2311345e38890d0997b0e2c4064cbb8c96344cab682be997345944764cb780a6) (ReplayFast.packedGroup 6 0x21c48ce831114ca0e8c8958b628623082c5fc874b1812161c11f8bd720722fcc0d296d106de2fb436095f484cb082c5fc874b1812161c42142618e6a55a43a6425f838a4cda105c20b04ca097c2c9874c84bf082c3a6826117c62fb41058c090b16097c5328311104e54ea188c26504c22f8c267820b181219242c5825f14ca06544a587f925f62d8c29e8bd7042a20fa132c20b0e9a082c604826117c6162c12f8a651fe22fb426790af1c964fcc8254261929609941308bd684cb0d7c968426184be0e64532425f84161d347d3825b97ae08fe1ca8bca8417252c42c8bd70e960e6c60541f58a92152c27887af252d071eab4832f07f104ee36b8385257d025639995dd1cde58740e383910a6214cc3288095236a57742d3813b0aa243eca7684af0d3504ee0e385630a5e0254aee85a70e6607d4a6a93f5107a3e0409d41f5ac3a071c1c885332bba078c1d39586838f1b849719285038e57740f7c7331cdd071eb0e86e125c6072c04a95dd0b4e328c6e68e37096207d204ac4f10dc21c6487290f1297e16042c7846703de025429a8941142a20ec0e3830b0612371a0e3c4f10b02119c87894bf0b1e02548c285630a6618cc31e81c729aa20f41718486838f074c9bc959519460b8c705409589e24394a5f858f038e14c409e809503964a1487881ef0b0226541c78b4b04161a5490f8ca32192382a105ce6f1c6e37340fac5ab1c69071e04a84f10b021c6423386e121ca43c4a5f858f03de18cc31e8495023e26541848327038d07be8f382b2838f142c8eb8486833f4b5c9a587010b7d060e68c853925e905e63a583aa815b02ec05641558dca00cc1f88f2482531ad479f40cb83ba22b2007c00f173e3b92034cd41026100e677f85ad1df5003e02a80531d72348c0078069019600e475140cb828e01a402a80531a4624b2034c02300e60c3c03482471da102ce1e3800480d3003c0298eb902de0c541888ea31dd6072c0e781c51d9e39cc75e8d9f1dfe3f4c19693910f2e1614774400f80a63ae402b8ef10a36003c77d4039a6920552016c51b12d500761c28387148100160348fad005a001400e8f4b03da3e0a00ed047208a00e40348fad005a3d2c00e93ad038206f40df8f151d0a05ac098878f0eee032c76e808f01d23634a8180b3296640f4235846920624fcc72a8e4b1a0e067c1f88128819701a47d6801d208a5354aa890410b5640f201cc06900723eb2002c0691f5a00b47a58005208205c401c80cb1e2a411c0c1851b206a41140f78f83037e282c7428179038d07be0348fad005a3d2c002904102e200e40658f1502621e243d0877d0306146c81a8519208e00740f785a30ace066c008808d2c6a3b720f7c4b903dd060e0658f1500d23eb40029041005a2f847a540cb80d23eb400e81870196060a0bcc0691f5a04340168f4b0a32146c81a843d095a360c2599482819741146d48005a08a01a47d6818f003a4fcc00280691f5a0074065903d208e11d40bc852f03ea3b7469c938e83eb01a47d6801d29a905e60348fad000a0074172910e816b1fd473e4005a04e082c81780691f5a00b47a581f500d23eb401c9027000a082c0168f4b02de007470281c9037a3a147c18091047e161482381790a32054c3cb87731a3a02d476e80e11e0d05e63988178847f00740348fad03923a140de8f83012200e40c7819b0f4e141c3bb903129be060a002c0691f5a00b47a5816f08921114226843f207a40c4824903508e20a0c46a8f1503920014742420b80d23eb40168f4b204e05bc0348fad031e00740e581cd27e6535478a8e850072071e81e8d8d1db9060e9f9903c81973a14082910e80d336246c990410892032c74280691f06007410a8e05208e52640708f4b1dba060c7f08f14830701a47c181c51e4d032e0348f83038e3c9a034cd93208201a48228d8701965f3a0bcc5670b4621cc6fc40cba08a411c6c9904100d2141c81880cb1dba025c00e8d67042a1464299852f1e9640d408c815327220f4c21387970b0a49c2065cd891b26410400e8e050892038482340699e2a0454a5387890efa1e848228d932082085400e8e051b0e112482380e11dba025c0bc88e6809b11ac1e88044803b0074820804d1b263eb200ec04d1f5a362402680691dba00744ec81911b1501a60348f8301963d2c0ff9046819701a47c1804d1f5a03040a4820b1e4e071478a8d7d1b1101a603480cb058a064c060804d003a381410282cf1ffe060c6c54223864e12520c1c11b030609ac19193d080d3032c04b81dd1e2a045403487890f4205e61cb819881970134065819301820812065c0cb009a064c06082091b16046c0268fad030614cc6c740cb809a3eb44738f150f021e34a534069809a0c4c7d6404d83ba00b47a5904703ee07f47c18edd012e01a47ff8343009a1e043bf87990f4651bc78a8d2d039640ba026c1dd005a3d2c82381fd03ee3e0c02680691ffe032c820818f1dba0b3c28c947b1e1252e481e40cb86863b74167851902e2146c69490350f3a1e6c3dc878328f60194784825f207a177caad4069a08e07f4034826100aa00744dd8069058a01340168f4b208e07dc7c181fd1dba012c00e81dd084a032c820851b206a10f4220843b207a41248188f09007a51ec3c095492aaa409c13e91351fc6376c17140cba08e07f400e80691bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f434883c9087610fc8088ef5059224a490d82a9134e0e544c2443f944e01c40288073099e126c4e095ab12a60d8c1a98ee28877014402b84c113c2289c0388073213a133c4e095ab12a60d8c1a9905c886f014402b84c113c2194402a802300e617d450f84370bfa286436f85d708764274267969d138110ee02a80510bc63b5424d9010886f015c02890a71e02126c85943ad886e0eb421d41c78046009403a83910a0a051c0e38607270d0eb602b8051214658741c783ad088910ee21d961d072224b221dc43b0736008c039830f048e236c1c2843e888b015c02880532e8a152484f88b11326146c2d5909c887f256c1c785dd1fe608f44b9443b861e01c402b805100e60d241ac8d4c886f1b8402880570982194487c838f086b0e6c4c543c980ae01441e49032881301440298ca287cf06c4a5f41f58c82118495984f303ea4a14145d3b925c6143c2a386e5042103560de93b881a74ca4226917305161c0c33987b709e259dc0c2808b07ce130406980d511390f9e2789677030a4ca438186730f6e11348b9828b09c2022a1e4cedb093640ea196cb81170649245be431198e2322c6528b2f192508c630695a281b30b7c2cf86770e360c4426e91a52412194c2e48fcb01b20f243a582cd096a08c41f3832d07262bd482783f1869e0d240ca43e7862246942cf920901b21c6c33b84dd1f96194c16684b500624f0c4ae43c98b3e52f2196d71506623d1c0e795fa864f155c2758bd51c2a213a188d5dd05be0e5402ec2cd05be0c9c18894db065a167c16f82cd064e0c44a6d834f00ba19dc1c488ed073a21f43b094bd2bca0f3c10783e707922e021f3c0dd0246021c04289c90d2a49da188c311064e0b349ad8c711926536c1668b2f19150f2636983e70aae4c5443091ad11da436c61143278b3e0b3416f8c73194a536ca498c8d0d7e12ec64a8327073a03745c543118b3e49b202ec311059a0b7c02e83c9072a2c6a1e4c05d0b3e52f4af294db06220b3417482df0cee1c6c1758409191a2e2c652855701ba0b8cb0c8deb23460d3c86482ab07923bdc9df86cf1fd60adc745405d85be0e5421a82eb07120b3417482df00ba0fc421b8c7080bb5794544859f29261ad4a6d82df0cee2e0464580dd05c6017416e8deb069e550c8b783fb26c2321a21bc3890b3e524c35f82df07e22cbc25d8c92886b536c16682df1846102458c8b1108171b4c2ab831688130e5416f43f18da623b4af1887687cf14649af838906fa0cb63698c231d660c5eafb925286231d2c2cf85030d6a194439742df8b3e0c5c92a874b0b3e0c5cafa86bf01ba57a41888c63188e469461682df064f155c92e8585102e467439e8821170e4dd218bd5dd06222de418882cd072e3072188c3270622167ca6d8b6f059a2da41be94932bca1afc18b8fcb218e356a18bcb6b165e12ec5b84311a9b60b34afa91a50d7e0c449ad840886231b4c06e859f24aa57d437f86eb0d7e469418886e929b60b3433b832d18260f9c68d8aff062e193414f887910ee1efc41983f12d2a1c1a1f8caff188617ec2fe83f118810cb63748557065a0df436980dd0dd20c5c43b887110f61cf4419919d0ebe48c425d840b0b0e0cba205c5fb062e21e43df8b01189a246c14f85fd18960fc6a8390f5221a1a5416e432d95122be41c48cb9065a17ec2fe8c15182e23ac86385d48623536c16683112bea469435a86bf0dd62b9c5ee8409062e0fc443b8c1323262efa204cc45185612ec5978c4e87e30c5c43b883307e221dc41987c908122f145e084bb165e2f1a204d5ad18de08f486b85fb2a0e31021f8cae52b6a2bfa18bc6d31a26436c57d4311a9b6167c16683270e222da45bb8b6f16b20c5c37886d32926579435f8b75097616f486b831116e10eae43090d6864f536c19340b9a65202e42fd85530d450c9e16683ab064d0f9e1be8c1287570e241be8af8864f167c1668327072e0cb2197c55726ea1fcc2d983fb089e132cb85432d8b0e306c609933d165e21dc607873d2e363f2a193c2cd2bca2ffc6278c15187e31343698e97054a155c19685fd18961b941938b00865b32e4580428590661bfc378855724621c2c2fd834723c20a144fb432787120bac65c910519750c8e3748494862f0bf464c43158dd225fc24a43138b0e45a2188caf110c10b7e25d8c50859b19dcaff859f034a0b3410382091a8e074c9bc84db05be356a166d4330d8206941b786bf0d6a19dcaff81cb25990aee9df93ae84f337940e088d084cb19ac31442618da6065212dc6490cc61c442c5925310f221c443d91590ff2434c3af90ff24224b1c39b8279059a1aa4b23423f85760752105c94f06fa24ba0cac25b041606544a5823f16c6451c60591bb267e1d64401853d0c6206941bb838f0e022fe46048bf31d9a2cbc5f1423fa306065444b820b18120e8c5328fa7034a2fe45798f050b0e1a942cf8bec84172bcc11f8bd704162fe41308be304ca302c3a58c090b12210c1c4887b165e1d7c5f9903914ca0e8ca9d8b63291e2fb2132d1d9062208fc5eb958122fd0986130826518160c4611f8bd7071e463a132c26106ee08fc5eb820b17f2252c3a58c090c96161c132887910e21efc8ce882914ca40e40d28bf3135e1fccb688b630c462fb417582c12bca167c057912084c308fc5eb819512960984605866b04ca) (ReplayFast.packedGroup 6 0x3c02b8055008e014c03990171ee6429481b90b908060ffc34985db02e2001484c80ed04e6354a186c0cb004a01bc03a84e7163e03642c583ad115d032e01280710a32032ca5c830c8197146401280712972161c012807100ae014c0658f631ede16b4b9f8f41064a19c4012807100de01d427383c92bfa4fca065c5870e4219c4028800f004a01bc03a80cb0a3a147c28d90bb1cb60ecc273866b07924fac93593f10c520a641fc8405093a127c4ce891514110fe64c589cf126e190c64443c993f610144e543b38b26471c4d840cb80ae014c85085ad0aae42a4065928c864b167c9f940cb819623142cb89fe861b015c0298fa08487090c502830d1456161c01284cb00e20f241fc89f309e20ecc51383250aa64ba44c289532976593a192c9f3144e1b4c2c383b30bf6015c19285b31382209441183f71066205484a87070d5646321fcc025048628141868a2b0b0e015c85280531ee6132c28c851b217a0c942d091c713810f262c3807100ea289c1e489f30aca32821e4c07300ea0ecc30b867f0e250ece02b80550bee40dc50f430d84862814186802300e65a8491688f5048e254c50c823d1ff10c362c2924f1381090e1fc80250486136c4e0830d00e201cc03780750b2a23342c583ad80a20094038805327e62122186d26d04870094037807509ce5bac038807300de01d4466805100a6087c493402d84862c8c3184025804a015c028802d07920eb423583b32a52465421a830d04865a3c21b430d8876164c2cf8021003e06ec21f830d115d10fe02880531fd110ee4b3890d0752262a21ac0730ce201d4335843b118d0ece02b8051076619b4b47854d048601bc03982f6876727841d2890d04862c8c21a43ad805a0eb41d989e1135a194c1d2890d048610d631b84348767015c02891c72d1e270412183a512110eb6016802500e201d433591e32a52465435f83b3135a10fc31490ef279606fc1d643b380ae01448e3968f0b3e257c12188a70766242221fc0252a520f24016807100aa014c03a89c71396275c4b385650aae161c7b543c9805a0094b5b805100ae276cb478243056724941ce8980805b0094159802500ae0144029800f005a07c46488f62805b11141e48051001e0b3c0168895089a090c5918631067722841ca88a4805b015c028800f07925d2424c807100e610fc338859706c200b419d8300887f0f24028800f00ae0b3cba484990b4210fc0d3824329ad11161e48051001e0b3ca948445089b01c4037807300ea233444a8243164618dc4404445aa520f24028800f00ae0b3cba48591087e19bc1218b23007e18dc3898299088a28144d388f5143e161c1be864b2d9e4d32222c4450736265a222d0eb0c960e6c46e443f92520e8447e443b80de01cc876803f05ed0b2614d915c85670b2415943f9ad6e28aa1e4c051001e015c02a900f0936404a1d6c56506f50c0621f897c85930094b5b42b394460b2402b80510566003a164c34f13010ace5cf802da0ce126c82f4025804a1c843a6802d056601c40378597043e163c02b805111ca014c03a856507923a640288053059216ac75842b3805a19c40128055008e014c1598b9f075a1674180888d143627fc4f6897d13ae161c37d84051bf6450cb688d2b09a613441298819103615643b3862b10f6207c42e92bb0c150c06016802505660eb42ce86710da610fc18095cf034a11141fc839d12190fe61ce83f9122210ec48744458ce201540289337200a0b7221dc711248e13ac29389b5123a090c35e43f985f20bec99b88f8860310fc74b83f906022a244cb89930876262a21fce9712d6259c4bb896f087710142ab85871a550fe6369871107f20e544c543f9872a2a244cb973913250eb61d683c980aa22841ca839d114a01b444a43ad875a0e7c4b743ad80e201bc10f805100a6161c74c42b3804a1c84016807100de014402985990b3e471c10f89b105663a6445742b38e4226c4038806f043e0acc186c8c5114e492445942b380a2014c74c4277873e25f2126c4f104b90096016824d004a1d3413b807100de014402980750566087c4658215061a16642b289f10aae3b1a186c8cb00aa01b41d18924856719c450e807100ae01cc03a859d0b3e573c2b289f113b6253c1b18557080a0d4c82c427793461d343388a1d04ee2804159859d0b3e27c44ed855709d60684267865f080a542c4de886528062842159c07100de0144029807300ea087c4658e53194509de2cb839911950096012802c807f0154028866f05cd00963a5961d0566009413b838f038e1c64010802300a2014c01f830d0a6900963a5961d071e01cc0e38023048e194402a8051004a5bf43488d14804b5874159805100a600fc012807507f21b8403887fd17dd0b26038806f00a2014c0ee846e849b09345114277a38e0accb7585a0849b1d2c51383a112f900b61d682c900a2015c2608053005a276c1e488ab115a1eec126898b0362272c2c38efc849b014c0288057098222ac3dd80710042007c03a83650376233c4e38967029e09dc7b385b10aca09321e4c05100ae130401683ad23fa0f2421bc98b072a259a1e4c02100a20694514402d80a2015c02988b1075a01c402a80732cc6152484f836107924274692802c8793014402b85ab21450eb63a682c980a2015c2608055075a1d2c51389e1086e)) (q (ReplayFast.packedGroup 6 0x20cc86986f5151256e48b985fb0e120d1c4a443f997121bb4369871d09f20fe44428883106646b497c8b7d256643c49538b85240606bc57386e927e2016428443f9971258ec5bf80fd2e950fbe0c0883c87ab392c9f942a5a7023954b73405180a23ee20b1c1631c1e16c41de42a381320a9415196da879706049f943c987060a7c65d436b9f6a0dac98c43b3870e5ae486b434ba4624d5437a40d38832034a192c6350c5e040c2a24315adb615ba0fac5870add01be2c386d3097d015e92e927b21ad00361ce800c808f163c0fa400d801a015c43094ad21ae17ec0238a9280af46b48708a32808f00340238df909e6292c02b8675282a098c20884170462017c192852f027a4b9a02bc0471bf2439c00684f31532549c1d08a97153e1b942c7863f090a446a023c00d070e292c17d834b00ae21dc3e48833295a435c2fd8a9300de0d2c33a8251008d003e007831482ab003c0aa43ad801e34ba1d4c00f11dd0cae007832a8703003c753436b801e118a1b1c00f203d0d7e0078612826b003c09a4049801e01221a1c00f06d50cfe00790288677003c8744325801e265205bc00f016d0c360078ee08603003c1f742dd801e2662159c00f144906e600781b880f3003c03c4279801e0d7a0aec00f02b909de0078d2084e7003c4df425d801e26ea12ac00f136d094e0078858849b003c31c4247801e218a121c00f0a010906007898e8463003c2be4225801e260a105c00f12fd071e007897880bf003c02f414d801e25d20a5c00f12e1048e007896c81f7003c4b440cb801e258a063c00f09f5016600780588187003c4a84093801e251a045c00f109501d6007894480e7003c4a14071801e24ea019c00f00650156007808a801b4be443b883317aa155c438858b061e0d6c17d86f306961b5c02a807115620034274876c80e34be443b883317aa155c2c582fb0696241c51b4055a5f221dc41994ad0bf6162c17d834b00e201549948073120e49f451e4073a5f221dc41994ad0bf64ca45608387069621c4869858b008e17848c394db158d01562c582fb0696192403883871f3e4be443b87c90dae0c642918833295a21e48ac8711061e01cc553845121fe5a8c2f788b9158216f4992865f2b62015408b83d5057a024c11282410ead01ce97c8877106652b42fd834b0b160154128959880e313c4006c6e525f221dc4198bd50aa6162c32482fb06960e1c0068f9e80df1b5c54c838724fa0c648b68a9680af0e1c99e4055870e011e36b82fb0a321bcc39488770f921f4418d8d57068900fe007803f008e1cec2e2896d2639014e007838d123d011e335804722f5014669a9064808f1c044f393bf275e5b5201fc3030e3600fc38085c0807f4654ae796090ca61c6c2d18ecd0f221af41c6871b0b920ab407d96d3088221cc329803f0dfe216a01fc3030dd21c6c9148231133d00b62b6856f08a62c7a012c397072a2db2011c66b0991008685d973f2151003e007839b001e0e841d2895b11fa0aa401f401f87963f72007c01f001e00940108a1f00ae015434785f48043007c513800f004a1d34344868f004601cc37081c711ea091c4a985d706a65abc50c401f805a003c012874b00ea007c010804700a6030c038805700a2048ca2082790295014e00f80250042011c029874b0d2a19c42cf806f06022602037c05100aa0b741ce83951209011e2ce8cb6804301c4063401f804a01c40378021003e087c02394b92cc6385c204833a808f01c4037821f00e601d41b180250d2a011c19d82770196052e4b583951325032e2ab8e0e80eb1d2c012868f01961ba401284cb00e201bc011807300ea4fc40a380470296036427383611b3614420a5c07100de008400f821f0376102446588c50bd2224c45788a30c96155c7fd40cb8e961a5403880550042007c02894b92cc65d1470b86c90b3a102445082dd07522252063d4b90b3a598a02ec361262d014e012806f00ae014403a88e52bfa139a016c00f00e201cc063802d0e960acc3a5802d06ca0094037807500a6139c02e80cb073e0e8c47e40cb829a2282029c02d0196083c029814b073e05361ce889482970854450405380a2014c0d282048197009426d802d09964fac0a580cb070e236c4b7864b1afd032e0a583870196192c6bf839d1221052e49e893711f2396446b40cb873a234a063c3612da9030e10580c306f2268a062d00d067e4142061c3870415011e380824c801f090c02b8051008e239491f80c7004a132c26d80d92d6e01440078053137a27c450089b1119649747b9919d03ca1d72023c0c70ce20144007807100de015c02a804700a657744ed888f143a032c46580c3018a087c4c082151d523d047e6825504a6052c0a6874e819719c450e805700aa014c3a0898113e2101480783431ec5031e3388051001e0094265806f00ae01540298075019648fc467870109e2139c12e87410aa6031c80b8f73214a16cc4128823106620548d692bb04e60c344e889d70bca178c89c430d893a46342b786a70d5607ac45e88c50bc61c1a139c07100de01cc03a89fb13fe27d42f286d3254d031e3908051001e161c45189cb018e200c48840cb819619c4012807100ea27ac2b289ed0da60c348e389c70cd609cc2c389e527d649ac878862927e2264c4f48193053224e417e864307021f4a139c46b00a2) (q (ReplayFast.packedGroup 6 0x39c718848309160b5c07183fd8962423a13ad05104ea0a0c8068cad21210b1e71880f501d24204775828983fa038208dcff50512403414b90910112022c002803b04de02140de81c91f163a4c23480f32f921dd43d5955320ee046c7ad85072356421a08dc11b058e057c2c681f91dd50fe629c85c08493061c02a403180620922145c4f105150fa6a4584c70a363f9a049c28701250e46937865300f10dfe22a84eb0ad50cae33184a486234b543f942bf834a274a10cc3c1057d045e08b81150ae1005600a946c841b083465a421387c2437a106d2f5250a4ee20c1c20d040e03fc07140db89ee0c2c24a409581ae0b9a023c79728a500a622b86c2801300a43a580088053060c19592f910f61d7c438919d04320dfc188858b008e025410a85b70426132c014802701b5084e38082150e3616dc265845f0722495c60a834f09e2003c109439189d2003c109839f08110cae188839f1835036e06d832a86ff08642c785990622025604a83f886230864af4858b0c921c8454586d325f221e44389159233a59cc2cc858f15022a142788451099e505c87f951d286a15bc2a9855d01220f8435884ef03324c143d2837f14b21e341a993a31f3d0866188821907222a0c2cb83e887230c441c842198622086460983fd07d30c4464592f910ee20cc3698c132ac617ec1a7887922b2162c32480d90f8631dc54484cf2a3a49f41f0911b190d08661888c8508a6322c97c887b0ebe21c48ce8877106621e48ac8991131a162c3249245246a15bc27484ed09de100c2d18c7703ba133ca0b90ff2a3a16dc2a9855b0aba02441f0821903324c143d28bd30fc61da4637860307d1100e18880d915060e461cf8c1286a313e4b1e800e86230c44023839124920d421c8c58b19262a142ab929b25f10c4639080d907221464235804726b60c421c8c6d30aae4be41ff887710664c5460840958b160854a9d902510460e24ba38b128013002492a85972d6e0252004c39108060024b5b840b183a0d3c28c93ad25d6155c96f906e88172a3460e814f0a32155c10a8fd725ea3d02204c353177d0e4660d839118fe10241cf8a8a8813167c92a43918932011c1c844038e42011c04a43ff8da6155c94e439198fe324c00485d9100e2a2204ac095194a00246498351a46e206c43d858926b64cca04ac183012a49240044095801232542058c14801300241a88731030500261ff92592c0a57a41a88183072202540048caa87ff304c6458351191a011cb508c8506b616141a7907286a30d44645858b2bd2581491f8a8b192631fcba387da86a319e41a887010e850d463698c1325f20d3c43b88332ac617ec1a883fd873e2a0a1a8d2f910ee20cc43c91590b16192492a88030b3e1fd435a8c7715125a8c93e83e10baa321a112d57725ea059c0b286c50a22143c017808725c9060e0238c95194a16140c180d9151a0894646855723a64972112c0d9194a1c6c2788701247e166460e834f04261ba42e08225060e18fc18284130066036c15587790989084e1ad90708307011c64a8ca503063234af48a8d073e30720c1c46b21fa32040bcc5851025011e2358bff1fe2011c0bc858f2bba2a346528c8d21fa1bc42ab818317b2085486a92dd0b71060e7f890fd191a32944d08c8117fe2a34279871b061e1ba40a393f1142a0f74830818305ca30742b296a9029e05a40c88f371e9e3c2c7af821306a20ff46e941798c8218b40bc94bf17fe2a3460e8ca5042a0d3c1ff8af506b64bb482743ff828e13cc3748a1527e219041188e5d04e60c14122870105760cd2023cff1008e31fc0238bff1516011c267858b0c9208549ad8624808f3fc45ff804715020fe61cf8c10808f2ffc7f883f925f221ec3af858b07fe154c023953b15050ffe369929c87f34be443d875f0da6162c2ab929d23222a021aec0a921e10a16142976717190a1605c8bff05090d5636994210c390a1680a8a4881732e2405c8b8117060a145ad90d710c220548d6925d16fa0d545c5865906e21d2c2434355870e0cb62c38722850b02e45c08b8309d62e2437896bd17161b4c196858700de0d742fd8b8d22aa2e14b7c88b70bfa21dc17c8285151102e6bb38b8d017257745c540b989e2100c5c183552df221f43b0887b0ebe21c48ce8877106621e43fc858707f22e343358b890da610241ff927d151202e45bf918d0d5616dc38484cb099e17ec5be86530d360ba41e7838915ad10261ff8b89120623fc93e8a8901722dfc22a918d0d5615bc38587091182156c2d885fb0c0657b41fd84a311ce03ac97e440387f259245c643ff97120d3c5b4435597120fe45c68b8507fe21dc419887b0ebe100c5be84090ab615742a9864910e2467443c91590b0e1b4c48188ff09e2536c5bf96a3099e463487f83e10b6e1aac27680f122364c141f485fb16b61f841aa870888130fe45c6941729b62dfa201c3ff10ee20cc5c486d309e25ac454486ef254d0ffe2c38b890da64c3456b43f997121b4c37683f917060d7427483ff170a100c442915310664a9c5be43ff87fe2d6c5c486ed07f22e0c28c86432df243ac43b88711066434c37a8a3b2b71100e5c4963b0dea2dfcb0d8a8887ff2e241fc8b830b0e1b4c0a383ff170a2b5c325930d21d621c45bf90d32c365d2a1ffcb890dda1b4c28c86432df243ac43b887116fe) (ReplayFast.packedGroup 6 0x3d6c28d8e312aa212c47c5804d03fa4e2c0708e930886112c003404d80223c640b78f5b00d63f12022c02b00223c640b78f5b008a01347e292232aa23e2c035c1df1aad013671881fd009a10f4070404d805646e2022c4b90056421c0b78f5b00223c64089816b0a3251fc83b81310f1e1ddc3f280452102488ca7a81fd2c6a3a4c04694de808b040c21e94f7009a139a01ec1bf1d2500ae847806b008a00ac840816f1eb6004478c816b018a063c701907b29ca3bac24d80e303ba07dc01e8f8b016a53c2071c0111e3205bc7ad900728ce001408282ed1aca3a4a062c06b1f8a004478c816f1eb608546ab939d0a3202d61a6827a80d70114015908102de3d6c0088f19022605ac025876b084a10a483d852f27663aea022c02b210203e47e2802b2102039c077946703fa3baa01ec16f1eb6004478c811302d61464297815320f61e6c21483e2805700ac00881d527ea063c224816f1eb6004478c81dd1ab100ae01e802b0a3205bc7ad80111e3253246ab403d805614640088f1902de3d6c6ab816f1dde5544847402ba11e00ac0868e9480570aec1db401b8022355c78c401180d610240358011210204340c394c702de3d6c08c803d0056006c83b402b80224204022816f1eb6141c843948b211e360c83d401b80d607247498091006e423401e816f1eb604640089081021a01140c3804b08ee00ac3ba908f016a421c2248055058e038c137801b02a203dc3b440b58022420403581c91d26423423b810d008a061c0b78f5b009605c4a45843120f610f42568055058e36aa015c47700224204022806b02de3d6ca59950300c603cc7758151205e02d4843908f291607f4015907a816b0044840806b02de3d6c22483810126031201ec011210201ac3cb8773007a421c224850720ee42340e48e930122042ca59403d8f2e05bc7ad8171016a3bac075907708621e7c40887e102320044840803d089610f4848907b0a360fa419b85fd0abd00f60b78f5b02e202d477580eb20ee10c401e879b00d60044840810d030e012c02a814d04de44ca0a6c06b0806042e163908e81d70044840806b1c62110c144908e816b01ac05a80e9080502d604b816f1eb605c43cd87830f2e04640358011210204340c3804b28f60b1405a902f029a42449a08ff5051a0154221843d20ee41ec01e83d307d229543a885df201a088413340b582de3d6c0b8878300d60044840810d030e527c8068b2d212210e4140815708050046847908d03163bac07784111f16025c085816f1eb6141c83b80b501d63a4ca59938d002102d6035818b1dd610447c5816f1eb6159c05a94fb080502d6085818b1dd6011424c849b0b4202d483d418b821605bc7ad84111f160464265806b211a423c0fe81c90a0e3a4c83b848f0122537c3b887a10316066c2b387311bf1062e0b781ed1eb5042e26591b8808b01ac0de908f02de3d6c7c5811906b2042c83b851900d6061c022907b03923a4c04882d703ba062a16bd08d210e05bc7ad80410f2e46e43b9843d058e52ca022cf8b02de0d64085907707a63d6c08c90870a3201ac0e4908d1d260b5c23b804128a201121acc10b20ee01ac2b0908d211e14bc83d81bd03923e2c749809108ee0b1c143c3592965042e283908f01d63a4c843851900d6102c8dc8409088605bc7ad81711c62046404880410f2e1e6c3b98783021603848468eeb1a3a5a42085c06b030e07f477580e911c2528c165900d205e042c1438dc31ae2110c83d94a1210110460de806a881701ac16b8409837a3e2a16bc1dd00d6061c0b78f5b031707aca698eea82db06fc7c540eb839201ae8478fc50236421c0c5850720ee42342d7908100d610cc21390910f5a41ea035c11b210e062c2048fc5211a16bc840810908920154137850720ee00f484780eb02de3d6c0b6804b0ed201ac3c087d905ae11aca7f83e520f60f44a5742d78236421c7e2908d0b5e4204224908f01d610240b78f5b26f2070c3f78eeb1b463e2a07bc2d720f503ae07c80eb21023bac25880f688133f1484684090b5a421a204d08f0316141c83b8fc5211a16bc8408e9308ee075caa88eeb2a061dd43f194ff1c0641ea16bc16f1eb6141c0a390770866424489494ed0189026e078809b1d2503de71880f701e203ac8178e931dd64de4a2e848309160b5a201c1c91d2509ee15d905082df423c0b781fb0b8e05bc8dc81fb079505be7e2816f04f6080c2e3427ba9323e2c0c28fc51dd607846aa907b2e7a3c640b98115076e0f148178381210253f43c0878d02660c3c8e44275a0a209ec13a8ff486b31dd43f194fe8237046c7e2416fa10e046e2d6908c800f05c428d9077212210b401b804b02de40bc003833727421f7c3ec87e91fce04fc2ef85e30c021264806835900d5001e025909120ee146c0b8816f205e154c1e9842d006e100c3f488090abe58cc301875501e23f1408d8006880705bc817842d006e3f9c09f85df0bc617f42ff8499201a4cd41acd47d01d23baa0b7c42d006e03cc14087650eaa4cd43f087e9066e17f47f3411b82e241dc9c081dd037a42347c5847702320f94a288152800f046c28d8f19000e4e04149835903ba39a2003c5532c66001a08dc553031a061cb1980071e31038e0b4816f02d601548288f19051e046a04dc0eb1dd64de40758eeb013603dc81780f92102)))) (q (q (ReplayFast.packedGroup 6 0x4ee20a0c4eb117504ce1de83bf078a406a08ec1e91bbd0446181833281fb1ba411140fb823238e2069c6e906421252065c7d10689031e33781328137026c48040c3816e030c62c40b78196020407d96ff188102060408c17073229d2040ca750102312c065871f01f6310438080b7070e2f2418185c0816f03ec6208701042a161c62b933d10e221f48ce876109e217145e48353079e0e8c17494db16e630d48129723184e064c0699336810302dc07d8c4109f2020462d87010b8a031a05bc0fb188229d49f58c270b164ccc43c887110f61fe4869875f016e592462d40b781f6310437a92c7016d03ee0618c590052032e0408c5a805300a40658c4a8053030c62c852507123b2459787eb184e30d432980d914ea0e641d18c1700522dca065c0c318b214941c48bff1fe229d461a8215204a309c9f58399182d031e1c38bc88187030caee8c5a818758741c7839b182d02de62a80fd186902061cd8c17010202dc62581b11f4502de05b839b182e06942c380812b9e5cb42928bc921c20e2c43880f921a6310437a8c5502ba513205bc3a714e9020661a808118963b248754081986a0e6c60b87350362020405b8c272dd61f5a05bc58b24a6596c43c887b18821fe43af92c72c6229d2055c55327e102063698c5680bb0d4cac690d6809319f434284c880870cc414b89b28047007c18186e900461a7c021805d028a5b5c971850f009200fc683405d8606007c011869f00ba022404080ab17a10176181805c8087051c02140ab80aa09dc8f240438606449400f80230d3e2f449d74023828e0c0c892815f2af2565c1b0401f803e02ac02283032e3e031c98c844b003e04341b5833300860cc200fc023003e055c02440ab821a4fcc887816a808b008c0b6404385220922011c303260e008c0de83328047008c0229131055e18f41b693070e761a24347830324de1bfc35f803f003e055c05580b70086550c86393048087392c0618033023a010c1b0912481873b9c2738081018626ca055c2cd0366237c72585ec808b573c0a3802306064494abe96d724de011437f86bf003e564c055955b22620db431e82af263253bc1ef81a9006502ae0118303224a4f0cabe926f008a3cc400f86ff0cd600fc0ab84e710da0c0c89296d7051e06a42898111006209140194045808a0c0c335803f0e3e0dcc31780c726321dec2258d792afa09dc0e8404586060114199814127e5008e181803f02ae1ba438f8495019603ec09184f502ca1d1405580230b8617440a981bd0a1d02ae25480aa82a71c7c3748303092a048c01f80cb01f605940a982e91af255f40a3894c82df14942fe8b3a82a70c0c937871f0dd2125407d8123007e032c0b281472dae054c00241658dd2125427a8779015635b40a3931709c24b7c4a640cb819613fc3a2824703721a242bc8022803f0c0c374814b003e051c0b24043823a010c1479124818f0c0c087815f21d9030e01886e6803f0c0c374913101861c0c15782ad018e0aa431e816d00fe0214983816b031a4d94ac9931929de06a401983df0a7e007a0b6d61d0e9905ae0a092da82cb0c0c6b041578606051c0ab415f8526281a0abd1252f5e5b5a0a9c10f105505468bb814d86b641ca0a5c4f10b9904fe43b8885255504ce15582e105b60b8a092c1a503ad046e7b981e71fb5044e662977319a1008e38d8022800306ac0d896f70001042e0a585c4820b19ac1c841038aae430c86b41018da601bc35085fb22aa3b2207cc6f709d64aa4438872b0c32186c94940f787262bd400340f58bf255bc2f940f3a33a48d2077c71d06a103b63318c1081d71b1c1a140e7860e0cea026c4bd0099038e36b849081b71c6c0cf40d38ca605f2062c45927f502de31d8324816b1c7c06d409b8d8e203a045c0d3283900ee01d884480d71bbc51040698e2e448a033c4f305e1019638e80b6809b040423c404b9a9241ca022d2ef03ee4cea01ed0031e1900ae35d91ec803741cc38290b88023057c0b284fd024a1732003c0070022026c7e24011800e039c015908702de3d6c00d908f0a3641ec0088eeb290a53d401e40118056421c0b78f5b0036146c83d908f0a32001c033806500223c640b580ef01da4204817843d2ab6022c34985df27564244b1986088037001c0b78f5b0036011477580e903d605b47494045800e0114a8a81bf1d2603d41fe9080808b006c0ee802b211e00f49c584b1237100f600881d8803705bc00d8f5a800f00ac8dc908f0056421c08d804d008a41ec21e802b210e05bc7ad80111e32044c0b5804b1c620434273846b000e14642aa929f0836556c259907707a219a46d58d5307ca01543ec818d0f2641440998283061e47fc32b9090800f011483d843d009a0434273846b000e3bac0b78f5b00223c64089816b1aae04c40f5878f1f161ddca81803c808b0134003802b210e05bc7ad80111e32044c0b5804b0856146c3b5806b021a011483b802b210e05bc7ad851b0856004478c811302d6202c9eb806908d6180cb2a909080d7004478c816f1eb63bbc6ab404d800e05bc01590871eb6013483d851b09323bac0088f1900d62134777810d022605ac025876b008a41dc9cd813e80d700ac843842b20f60136256908e800f001c847404588860132003c02b008a41ec00391b8809b09bc13a818d00a9001e015908702de) (ReplayFast.packedGroup 6 0x5af413d4069811e01a2163c22728224782161c39b19250ab61d08c4484f71ccc13d42ab985e0a262dd8288852f155c378880510ce45f42904281ad7a0e84140873307362efa140c39b0e6601941404291822a47ec09842898dfa0a22147c64d05910a2636e86b282670ef41e1813285030e8460d427b97b601946534277837a418213ad0151c15099e4788e6f074e365a129c1850d95090e230867b048500960128285073a3042124d6730e99084e0a38212847f255c6a542138396001c1ad81fb077641d20f7c1fb0e8207bc7888147042507be11f81ef06b508fe3a081fb03de084eac3907483df13c40fc815b0e821ba497495cf142a14e429b848704ba0cfc86c869883b33f6cba983c32b1e41ca077c58f01dd04a628491a881db1b6c929887b0ebe54ec1cf8c38819b08541234019803217c203dc59707d5019e27586f10b7a4a6412b4065abba019c1cd80650e66019c1d08af880cb1ccc033835300ca1b5c03d80cd074230546088c1708aa198cb1d8e91110e17ec8ac915524ca303c1f085850c9a4b22066c07b00ce0e84187835b06a601940f78c15182e4704607858500ae41c42cd8c1280f7019c1a986ed00ca442c9fc96af0bf62a2403d849907425b9486b805710ce09d48e582131ab501ee03383a100ce1bb407691b1110e22148e588330dc2437c86a90d707c2154c94b8c1280d30f846e494d880cf019cb0e837700ca177403d806906a607bc36b830f21ae03348a89155223608cc1f0812918ea0c6464b8b1d191e114c32685850f964564b51847f08f6320c265859b06b62d0a094c39702523d82066c5fb0c1a03343844129853e0e5438b806700ca07bc187915122aa08ccad687c5044e352c6248c2f16f65664229864d17ba3184ad78c3c80f7019c2ee806902520e540328c5300ce21843e38069025201ec0ec83f703de01a43e3807b00ce56b41199151088e48b430a825d0d1e19f434883530dae0de418d812f0faa0c3c38c8249053e0da40c981d31aa24de49b182050412368411f853305c909262c28b2883b3019c43087c700d204a4ad6823322a20d4c36b8379063604bc3ea807b03de0c3c7b0829f06d2064c22386550e320dc41fb86910cfa185412e885103a64d8c6a8412990c21f1c03d83e1102a219c8ac80670caa0d4c03281ef0dae325c4d28b1d070a04ec18c823304724544223837107ee1a4463a861508a619342c2825d08f6045c23f84d709aa02bcb568e7e80f7019c36f835303de1b5c18795e71c4e08cc03d95ad13120c6203dc1a518f501a618787331629019e3998253049216ecb0e837700ce1ccc3708065061e07641a986d70e3201a463a8b1d0cca04a447996af113220d46478285151217ec1f084f12b362504b59849480d31ccc7b08069072a09242dd961d06ee019c032830f03b20d4c0f7812911f601ec11e8647101a20d414f85fb0f961efc1618c2f13c611dc32d85f3044e3e747f6821d04364582034c06503b21b84033961d06ee0924034839518c101a62dd83530dae1bbc2fe927d2d5e01a44338861165213ac8e587c70c8a2d04947831b07c204bc4a042498e66222a033d61d0e660ddc03382531ec201940ec8249072a030c094c6eb06a6203441a87cd07c221ac236812884930d4c64e85bb2d5e0924ad38a8884a70c3c58a40678e661b8403281d906a61c6403382f90d5a0bf424a8b1d193a13c4b5793f9191e2a242fd90d70cd25c742f84067ac3a0ddc39986e100ca0c3c0ec83530e32019c58e8c9d0b7623ccb578899106a09241428a890bf60f84647866f282a4c2c94b89411c7614aa033c06503b21c5436b806704a62d0429290d70de213acb334253872a58741bb835304a60f8441a80c284a7019c1ca806503b2356c12942498e2a1b5c124425380ca168438a83530dae0c3c1ad8c491c2a092637884eb105d019e1ca961d06ee1ccc3708353061e1c64278822b06b6030c7b088fb047a20d47cd83e11a9d019612981ef034e5bcc0ce96eb09e6535c319806500ce320c1d08c1080cf0e6c17e80672c3a0ddc37083530dae277c59a8cd9053e435c124886109ae13543ea87c706d256b418d8115047204bc3b58511142a05a42b24067971e32ca032c1ef034e2d2ca6b8633089e587427996eb0dc206741a9826704ea133c13b86ed2c760e944438885050a1fe4419832b21aa03042a9806500ce46f434a8dfd044509de13a84cf2c3a0ddc647824905f6307a13acb8f18e9099e1ca839b185e0e5417e961d06ee133c62482498dc20d4c36b87190aae435c43088690f8e1d7c18d85b9025e083c28a81d30a2228541728d50848f16143ad925683df57740f7411d823a3ccc0f88ec0847f3d0c76c8fb684473ecc757906283df1ccc0f7822303de0e641cf8c1e83df0e9c0f74223951e08861ca8a7c83b30764399910b2bba325a0ecc1d903d30e5462741d983b207a403d85fb047a191c1b291f707360ba430f8d4a83d30e5406141d9abba0e6c5a441b9830a14cc0dc40b987360e9405c40c78fe2490c06394f283a33a1c7469054834719d4a0a8263130d02b60d180d7015906e699881b3aaee074a0cfc6fb137106362c98abc83170e5453c417d828e143a0b6d5772696462c75b416b80120a12077c7012aea03ba0b2d5a1047d057e1c681bd0221055e33c914c82a728347a94145838a)) (q (ReplayFast.packedGroup 6 0x29321abc2fb21c2215443b8d5701950b2638082c909121b041ab81a5266e0e7423d43578e020b2423f870105920e7c24442c98a0a1c04164851b06ae0e745af43578e020b24289851b0a0a300437f86b50a3e18741ce887910ee2ea45d591cb2c720d5c5d3451f8e02146c282839d15b1144e1c4838715d9141637f8701188616f462287110a36000c2828b6f0c9623b45388661053621e406c8fa7108e30c422a8c3e8a0b1c0428d850485931b041c6926f0dfe1c0401f8b1f0c92162c28f884310f20dbc0d895cf0a262abc52682c91565147e38095cf0a2628da28dc7010d8249bc99b838d06ee0d6c0c48c01036206940e0918b0a3a146c61f97190b0e3eda28ec7291a26161c59b451b980221dc3e4839f14ba2abc27b85871aae3d42289d343073e14161d18b6e8a07133c16d84630bb2215c2ab83210ff2266c413849b0b7208545ff830c89ff303c19783a118e90d661978c7518d2198c1ac9187110646b458688ed18e10c462c39191104620548d68310865f0cbc53f839f181d0cbe1978bff18d90cbe1ac84ff163e0cbc6348c710a03161c275918d102e1cf4037937504ae45d2197c4ff0b3e0cba27fd5e9050a0e74607432f981e31c41ac86d3163e13ac2c396bf10c2217c43488150ffe1d7c197918d18d10f4e6a584ff17fa0e341e98b490712138227fc4fb1691086614f864b070e086447b44fb87a60e1c27d88770f92314c17d8349101a33f45a483d30c9e340c47688771a060f4c1c38c9f18a513f611e8387053e347c47b44fba1c20f4a27bc2fb2b85138624e800689bb044c1d284be8427095426041ef828e03da0eccf7302b742e40ad81f303f23e5477f809704263c7c0bb81dd05220e6c0f7415b82b6076226bc11523f656ea124c37d220d041e3178635020e24fa032c065049105b6032816c801b0194006401d80ca007226ac06520ad133603290ce898f01948a444c580ca3a82260c06515e912fe0328dba8227019408944bd80ca390a25dc0651bf112e603285e8896b019489d44b380ca2ee2257c0652cf912b6032916289530194abf44a580ca4dca251c0652425127e0329218893b01943a6449b80ca342a24bc06518bd12460328c1c89170194628448980ca311a242c0651765120e0328b6488ff019455b447b80ca2eb223cc065190111c60328cd688df0194555446d80ca294a234c06514f5118e0328d0888bf01945aa445980ca333a226c06519c9112e0328cf2888b0194566444180ca329221fc065191910f60328bd888770194680443780ca2afa21ac065192910c60328ce8885b019467f442b80ca2b42213c06516f110960328c3a88370194633441980ca2a3220bc0651595104e0328d0c88230194631440b80ca2eea204c0651a1d100e0328ba2880301945de43fd80ca33c21f5c06519510fa60328cd087cb01945ab43e380ca33721e9c0651a090e4e032839287a301945e643bd80ca30321dbc06514cd0ec60328bf4872301945fd438f80ca32c21c5c06517290de60328a9c86e70194661437180ca30b21b4c06517c90d660328c7286a30194666434d80ca2c9a1a1c06515c10cee0328b46866f019459f433180ca2cca195c06514810c960328b528643019467d430d80ca2b12178c065176d0b860328cc885b7019467642d780ca326a09ac39b050901d603a972d026a0dd4232846705330c2c019425b93fa3dd209fc6e9028e41840ea410380ca4d7a05bd57509e61ba41868a15048a3972045c395151501a622a930910f221c4b9d8d16800702dc034800329b6022a05bc06500d2000c584858b0b0e2becb038b0081172bf404583a315aa0194045806900061c0410a866b16120e6457c84f10b8a0aa45728387160e0d6c812835315f641347db8653038201e41ba408b80d219ac0018fc9145d01a605b8af9161601a41d88a2e80d301a457f808b033a2c0205bc06915fe022c58080b72c6228ba05bc3a71615022e5858d1100ca2c2c584858700d22bfc2788b070da61bb409f883301162bf487591671d924a9c57d408b80ca13c4584859b01162c1437a888322a646b457d92bb23821492034c06516162c2408180b7145e01a458540b780ca2c2c58480b702072c042c392bd160d02de58581030a3202dc23094d703620ec457c410380ca2c2c584858b15f64fac1cd8af88007040c5808003160d040e0328aff1612096c57d810315fa0404583425b80ca2c249248b0682072bfc583806501b228bc584858702060e64572803f15f1000e0328aff0aae2c240018afb0b160ffc97c8afd10f603643af9191145d000e00189dd15f9000e12d806504ca0a6458491451d920194878819309e62c249f581af15f2000c57286e900b2444a12dc06515fe2c2458383ff15f6155c58285e7228a149205bc06509e62bf457f8b0904b62c2c16b8afb21e24fac1329145032606bc57c82991d9202dc58380030aae2b942f386e900b2444c58242d780ca0b5c584425b95fe2bf439a80690cc648cc51785a9110e4acc3fc8afb044a2b7490881e51ee101a60d380690afe2bf2034c0651612198c9198887111245643fc875f09e65bac57d858b04b61924b519419242243fc368840100d10b5e1ff8b06859b0fc4776428180ca452c82b427b8dd2051c038851481ef03dc032d6bd0502577413d8cc704f601941b28c6484f7) (q (ReplayFast.packedGroup 6 0x45dca1480cb14be295c52d8455032a1b4c379858706ca146451683890c96344c1ce940910ee21c452286b109de1f44419919d00da558c2b78251044e17ec0c983452a724cdc0208a6106161e5c93e87a314c61fdc04681a281971cec02991770a320e1c36d80ed14f22aa455e8a3f00220bec3258d1310aa01b4a0488771aae094435580ca81db1cec029835b22ee14642ae80690de6004c51c839d06ae293c128806c80270bec37986db070e14642c3872910ee18841ce87c90fa220cc27784f72ac604c46ab8789068a3d44009854120b501a636d838722ee29bc53980030b0e192c0348d132812291c43b86ab0d6201b44198c6f120e089c2fd95390185037e06a85a3005e037c07280ed151629ac2ab86f1069e047e1aa8a3081db1c6c02180d50e76062c1be80e5013a168c1ca83ff0aae1b4c3788a6d1c1609040c9857500063cac1aa82f9064645da06ac0430e92019435f800b01aa039653883951505035606a80df88d2036e1ca841881ab027406a8a8b0a020ffc542925f065d03560c5839507fe1b4c536837f24be29ca04eca6f072a2a02030c22f09e614449f8811f075a142a028c307060a082c1eb8300809743c40d7805880871d0c35a86c10d7e1c040058042808b401c84440438fea1c6c07b8f39041a4ba40a393bf05764bac5a8833500c20cf41198a7914d611a436983c880530e0c2b44027ac823f6a008c02714f1002e0088003001600a416485570822192c38086bf0d821ad41c4804305be3ddc1d18b770a22097c93740438592155c20887010d7e30e43f58c4f1f4e4b449f88f77185606542c580ec8053000c16486ff0dd600a47d380d92b9e010c2088497091610941e8825726ba4352021c04b189e2f1c79488ec80531c04360802900860ddc937804506de4c047b781e703e23f5c46c8efa808b1b0493787010e760dbc9808f6d03ce07c47ea88d91df1010e014821500861afc35a8045237a3f5a022c7010e763f549a581c11f9d010e003873b210900a616486ff0dd61ad42348a7914ee192c3698389197223b42fd85fd10f221dc01487bf1066193c2eb870b046645dc8a09343148d002e02180110e020114005846905764bacb6a8215095a3eea005c00b005f06c403a400b80860114008870100164bd417293bf0e360aec975802f00a2249c25b8653023602162c585871849014653996d50b0e0542005c70125ea0b949df86ff0b4646ec13582f701ca4ebc975800518fa002a022c0430022000c2a982c90dfe1bac7d380d9008a012c6268c4f186632e41ff85e70bf60144612404b8c96161c0258c39186e32e492485fb0bfa3084028d1550051012e275819f286a1b4c62e4045892e122c21284eb0bb206846998ce106e1010e38082bb0e76004416496d500964bac02284ad0085012e39c873b0e021b0406c81a5266e0dd431782af0a46060a022c2bb2daa4bd4975804507ce000c7968193009644f4021404b8b0e15b440d887b1085004616487010282012c10480110aa60aec9df82e525ea4bacb6a802f07ce01140a78f2d1ea6064c89e858725ee49cc2b64045a2ee010e7a28fb90d2a41942d79070805f46ec17b90cc804f0e7452840118412012c37f87010d821ad402180450022059c8c5808700fe00bc013933706ea037c20f9542808b1b04022815301aa0dba022c043009652f41048051013a011434a835b026501461c6835b028a3cb48bb80510d2a3d12021c20900961b040428271008619e4154926f24aa070404e869510ea0b8a021c04b0412021413881a9035a0f9c0a086ff0902010c06d93ad02be070413584931c7a161c4bd40438dfe1c0435f86c106b64f0c1c6931d08420db4977862f0c6a18f401983df008a1a6ca5585d30085036e13886ff01b609b40a2836c81b7012c16486ff0e020cf406d838d008a058a240c2090096565c8ca883d0d2a0272138c04b04120b2437f87010d824c6c1b78f0506b6054c79680db22ee1a5402841538d7e1ad48de40db86b639c4028942502a5021638086c10d6a036c00894232316021403f933705ee3d12104c04b0e021afc36086b501b20694ae78f05266e0dbc1ba835b0e7218bc15781830a4608240fc953d07e20142104c1a5237a0822025c7010d7e1ad40258d47095e1442025c4c7071a0d6c39d81410dfe1c04025833d0b16161c138826d04d65cb49df814484e30e341ad873b0e7e0b24360871b05524cdc0e281c1034a06c4138913d1eaa5a4c0a784811529131e39d86ff0e021afc360926f06da0dbcb2f826d067a0aec974835a895f2854a614141828206940a080d90a361cec16486ff0e021b0499b851f098e155cae7835b095e39f4837451fab9e12b2257d05f073a12ca0a0c51b0e761c0436086b50a5a050406d80112316021403f837521da362a0a0c52d0a4e146c39d82c90dfe1c04360833d221a24ac2568e1f1c363d5428f814f095e155c0a083b68a5b146c39d835b2afa443c295c38d0045149e36081b1266e12a228dc66b05921c04360851b01b20694ae7933706ea0d6c25684c70c5e0abc2ab818320d6148e9df82e529860bdc86e451b8a36147e1cf84448a370f9c16486ff0aae146c20b84370b7a1c542758d27076e4d0c254451b85921c0435a814f0a3e036c8c592f50a35147e7b682bb2daa12b47a9451b9d8a3e42282ca71073a) (ReplayFast.packedGroup 6 0x59c05a819502a22bbc97c887110f646743af925d0a2624c4516953b29b62baa05ac04b2b9e059c005812b071202d451f8a390da64be41d48871160628da05ac1670b16012c00585c502560e2410a80b5168a4be443d875f255e13c459b40b5842a162c02585c509d21ba438f838906ee48d4123881b099e21ec97c841d166214940a380b50246193c2c182450499059e025800b02a604ac38f838707122ba45908b250606573c3698a330b822c7c0b1c5570621054e0258153007e012c0a9802386060ddc24e81470666008a0aad3af0a21054e095804b070e0e241bb8aef0b0e054c0aa849d217a0a542d34155945a0e8c0828ad282a70e1c025838906ee5604569839d000505462c584bc827f0e1c1c48af7074e28b2095c04b06ee0952094ceab1fb5012e095837d07122b9c3748377028e04fc2c38b130e3a13cc2c584ff0ca64acc02596eb1eca04a4b6b93870452169209fc12b06fa0e2458e813f0492054458892bd26b50546095837d07122c7457396c30aa62c6436986ed077e4ab20a7d6950b6904fe1be838915ce04ac58e813f033a0e9c518413f86ee0e9c25c81a7027d04ae1be8389025628c40a2c39f0005050654196bf14d504ae9ad866b1f9205041be812b09fe57f41c482490a022c420a0c37d01b20e24587412b87120df40958bff162504ae095837d07122c64369925110e246742c4845306fa0e243f9937702d61c042ce814101b22c3a0a0c871233a21e43fc8453099e199c8c6842f094104ae573837d0aa604ac9ad86d324a221dc419931501b2505c608412b97fe324c2a9814502563fc40a04145938605063698317182904ae5ff8c7907fe321208fc587102a46b4b78918c8113002c34a810f09ce022440182f6822f130c10240ed8daa17f41a540e7a1c221e443b87bf0f920862071c23d0fce1f2499390df101a0c7414184331a79032e870819480d301a46458395188901a60718bab019601a40718bab089600bc673858701b22cf43528cd481c7038c55a8069188a19e401540e3873e3112065c3a31569022e005931e80d30ab467a402b81163f2400587432b9e0d6c1ce8c0107e203647d38513005633546738b3d1756065428e85870c960afc17d88791f3e50d458f915909de505ca95880a80570694b96851318020fc406c8fa703ba147443c887722b220cc98a855301962c7c2c5864901c62fa45af84cf2d464cdcac0806907c200aa071c6f310661c242fd87d10f92002c17d84f701c6355c119834504a24784a9c86490b164564388816f120e33ac66985bd0cbe114415e90fe81970afc5af8ba515b2444417d858722d5022e7e481dd0896032cae780d90762022c02140cb9f9203b2045c395073a10fc15f847a81073f242528489084a57f486b85570916217c27587ff0a42095c1fd84970dfe543cb5885fb01864fe4001404380263f24021848906e2015c5ff848a80870c3c1ad80131f92020c04580cb0086039c076c395087d039e02b80d5872a13fa065c35300161cec1ca8715064e10fa045c74300160e5421f805706b1020e009808b0e8e1d0c2cb800b0105022e187801301161d2402185970105022e0058bff01070e5421a40438e92165c7e4804307c610c41b990d710ce218419d87f90f8e0e1442b8077085a0254190404386b61d242cb8fc90106010c0d2972c8107022c1c282fb069e1bcc04a82c701960b6c2388b1f047a23cc41a8585099e020c0d28fe508f60f842a9806900564cda065c71509d60a2402b82e0812b1b94635408b866e015c1a640438e2a0bec36b8043066e0cc4033832480870d3c0218471163e0ff41ce96af0a0611ec32786e52b0a05fc154863705ce029c0aa40438e2a13ac045804300ae0e3a045c4a31a4d010e1c2864f0dca5624ac280b5102e05541ce96d1055e025425f401580263f24225844d002a10ec38a84eb072a110400595cf032a0694b96845f0512118c3728c6b2222104c2ec8458803b0f0c7d840159f4e0e54220401380261c6c02180d50e76037ca14846f002a0d6c2348445069e007425d8379099e418c34a83d510a101a60e588510d2a088a00ec01d01b6194c1ce846d00f2097c082401d89e20edc17d8445069e1bcc7b2830d065600749fc96af106a17ec20b83e11c7e143a00ac469088a0d3c37984370dd2014c2e081472d86154c2b1808306f2194c073805902564fccb0a40138086035406f94290e761c6c0348013002a29e45378a6b14ae29cc369845506fa1ba42c3856b0e5213a443d84950ebe5a542c394170b6629b426580e6802b1c6c00a834722ee0d3c3748aa9157a5b0c2c385530a12505c2b18a9b01ce1a549f98850802b022cb6280148117022c3798395023d00561ca8a5880270c3c1c386db20d20d6c00a808b0de6004c385839510c22a14040c815235a0cb2009c55d00260e545424015a0d21b6c1c3889f113629e45378a6b14e6115417e85870ad61ca435584ef09da21dc43887c91066467418c831b0e1631bc2b7823302ee17ec0cb9539002a08dc040406981be50a402180d50e76014c8bb80cb01da045c0348a78822f045c55e8a390de60d5208bc6db070e161c394887710e221ec3e48833233a1d7c9c184f7262a16cc2da88c3155228fc26984d1042e115411c81170ed503b652b81950de60d5451640cb81aa010c39d80df00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x48cc20142518742109a127d039084e0e84200424d8b5a41ca125c4830686444499382f084930c2414c4247a21e04ca08fc11f2335090601184ac82a31b943b740a182a20282075c30901d501be037832a81f707b407d423583ba355a115c02329210746005917a818b13d4062403b84fa00ea0d1c71b10dd05fe38890e1285a21c20b4c02309c1055e2ab835482ab535c27986e9028e4fc428a90610671054e374838d060613c498b81471ada055209fc00b1005045e2bd81ba82271c049df40d7801658aa046c0232679022616684ad227a1c34352813e80e71c34011887e8087002c8f1401989d60a2200ac117048e069499b86c10e3e4d0c36686bb2b020afcb968241045619bc039849d263e00540e5821b043a07f40ab82f31b69005615f81a5266e56049a1972d0482091c08b86c1093a4c7c2ce808d00321c7c36686bb045619bc0bf81dd03a600546a382f5040a035c0448032802b12741ad88510142010c00a841081430da42c2839081131274256835b0cde0bcc044869105aa1fecad183d907b607441b8834d06d20b847ef8350811b19bc38f937902ae0bd434580a080e712b41ad87431fde41cc08984c507420f4411e80c28033045cac09343034a4cdcb9686c10cde0aa40bf871f06ca0774126914f01ba092c039868d0d0e1a2caa58e810032103c046920b06b612b485681cf1f123c5c0b48290822f560415f81a5266e5cb436686c10cde0aa40bf871f034609348a780dd049601cc0a9868d0d0e0bccaa58e810032103c20a920b04ba073c08b92e683470264123958126860afc0d293372e5a090417c81a3046a09241d08bc684931b641bb83a12406000c43b823d0f9244f418c41a3834608d61d080c283470e8400181a31786459c5e041a386ee480c43b87c9197a21fc3864099ab024d0c15f81a5266e5cb41208ec9048e0ddc04c88710e56440436d815082a70aa40bf871f049a453c06e859b0d1a553204cc2472b024d0c15f81a5266e5cb412086c105f20aa40bf871f233a0264afa824d229e092c1e981530d0e3a04994824e81334674ac09343057e069499b972d04823b2412382f906ee02640d1913d046a092467c83ff19b50926901887710661b642c58785032a241c5a2423597be32fc1d98cc0834748dc15a872706261bc437e8c2a82a71c441e984eb246e2ca45f382ab19950266123958126860afc0d293372e5a0904154817f06ca0924ac3809900062f3c12f8c5a81330be41e9824f233a3b240ee809915ee2ca42628525096a2cd40a9915e81330f4c3e7919d05f20ddc0ee81a31806285c5098ccb0db616248af872d246a3e7c43c88770d5613bc2768d570f7e1f241a2831904a208d48d996db05d2024404c82c083470f4c36686c10d760ddc36c826b17ce5cc443b8833032a558c98a85fb180e154c0d192a1237a035c671967084d70d2412fc2f90226241a127cb1f17ee2d046248cef0b1224d2124d58126860afc0d293372e5a090476486c105f20ddc337931f0b3a30040c4872710ee1f240158003178a20340614247834a5cb40bf83ac84831b0435d866f05523c94635864f2b0a442431b80eb2d560b9a026c04d049d08e661b8c430fd6313211bc697088654ca117c0690822313c3f58c3884473e5c0f68f7483cf162c2c284cc838f38cc21d858508b106de0db8074832f3c0c0f88f74831f065c001410d83ce071c22493b3021a12743408fc8821b079c0e38449276604340c7893307020dac8d9835b0e82573c24341e7a7ea071e0c781c72afa087a0e3c1e71b0a1a7c15d821d0ac2071a10cc39b05ad079e0c7849d2afa19ac0f3821e84170bac25f4209823e432a06dc0db085504ce0998d6f06b5079e7e482ba824710240178d030b0e008c24e8007071a0d6cac3907281bf0734011800681b711a406d80df086e082423f84eb03ce168c38a84690656048c1db8289061a47041bc80570889048e00585c502464c72104c66b03ce166400941e7811612a206fcff12c92037a04eca6f041211bc1058aa30b0e008c394887710661f2455481e72ac617ec237802309e22aa404e821914b61ba4181838d0b9a138210cc46f004600348aa8aa500ee28d2105c1e71552082c52d84f1013a11bc968800d14dd082eb04809c83cf2a84104809d08de008c105800b15521bc40f38aa30b0e13ac92487290c422a4401f848c83cf2aa423780231542027427985c503cd082e55683a114dd082623786d31551079e52d90d70766218455291ad228a436c54841ad804602041cd88832e9506a62a993150005065e1ce83a115c5060e324858b1fed05be40e887d065905160059492827f0fc4001412b828a01ba080d1cf0116055ca8a954f26c604ca037ca3f0da6060c519816f146e04fc521812b0e36008c33586530202161c0378a350e5217ec22b84db10ee408439e86b7236e4dd20c1c16f146e04fc521812b02f7008c597416f827e290ca6d81678cd6004a0a9c0230e5621e48ac929d183243fc0bd83c301220a447cf413f8742000a095c04b016a00bc0a28f3881bf19ac06f40b597fe012a04dc1810135012e001804b000602d41ce8ada816b03645958b45000657a459b83ff072a2c8415f8b1280970e7c51c4023809604ac05a802282570e1c05a804b07120ddc57b813f2b020ed205ac1530256012c1c3838906ee) (ReplayFast.packedGroup 6 0x1fd40a380612932418434780a7275e0ee400b8d6b1b3a35cc08e827f1ba610a400e405180a20d74132410b8472125a073c49d0446002206dd21f1ba1029e6ca8dfe814703fc26083930112003204ec0a7095654f203bd019059e3c0a037c015016901966e8849d17fe0194b2492ea80cb002423081db03aa4e2c2bb86e31b01007e05186410375004e36986d70879004674f8ec31e6900367a68f8503d63b7a004c01f01b6092c011806f019621dc3e48009032a00448348a7905f64e0c406823315861834a9c40098026019400680db003e01bc065887121a6002404e963b00de0034009806501ce036c00f80cb10ee1f240118a7d157201dc3818095158d002606d801f019621dc41986f918de17ec994800901cf036c00f80cb232621da009c00d003e29a41d08a56801b059c06d806f003e032c43b801301ce536c004c0090e3e036c2828a710552172400640e7803e536c52e40139066007c06d824b01121e12004c01f0026036c52c8a8b06a6002454186f102ae01ba004c01301ce2a3c70580092c422a12004c0db00de192c00f801314b2019454580e7151e382c00484ff0216536c04e870106a6008ca0486b1012a241c543410b81b6161cb038a8481cf007c06d873500460e4c270401f803e004c54580e701b608ac43b88330216036c369801f002613c4b5d8a6a8217039c06d822b10ee20cc3698013003e0502073c0db0c9601ba00fd60901b6008c1c680e7007e12ec00f8fc1275a4b7cb6a401f871a007c06d80232c12039c01f84bb20fe4d0c181871f0dd2083c71781b50a120b949df931b05ee02fc12396d481cf0e340b480da802701bc009839b0441039624e80f680270a7c1b2839514f219ac06d88ed10ee20cc0098ff129b6039c37880e481cf036c4768871233a21e43df866b0c96008c00980e71eee194c4fc818e81e71b4c3c240e78cd6004c5398a6d29b64974072401180ca06540a580db004600441c684e08023036c011803f00162a6c00885c50b164ccc08584e910e203cc55e406580ca2b240af818902fe036c03790e110e2467443c802303160274a6d80e683172a2c46188bf0ff2036c0c58abd04f2163c968806910ae2a6a0c5c64b0b0e50240f08b4c8313057c0bf80db00de4384438864b053e039c2cc858f013a583455e417f82960046045801082bf036c03790e110e2434c0af40e780d216f406d806f21c221c486980e702bf1bd456740e781ce052e0c58a8a81cf19ac00980db0db601bc53c801102fe022c275818c80cb019406d806f21c221dc3e4802301ce2b0403b8a7681cf193c372958914ed0196037830f00ca03dc06d90e110ee20cc3778c6f0bf60d4c1aa95270f921b6c011849d0aae19ac073814b01b61b6c54382fd29b650a404e80291575052ea9c86e50466052c17c831881cf036c5418ab122da039a032c0db00de438443b88330dde31bc2fd835306aa549c0328557156245540068f7680cb057c04e80db00de438443890d32c7601940f2858f27ca06220f2c5a7236a004a0f0c45505420a7427784ed0629019606d806f21c20d4c43b88330dde31bc2fd83550aa60c3c032835b2181057e06d806f21c221dc41986ef18de17ec43890d302be166437a849d2da606260068a7c82bf0d4c187835b00ca41d206dc0db08d1047e98d815f0a55036e1d080da811301cc256811f22ee2ffc89e8587011209440c48397059906262568073023e45dc5ff913d0b0e092c120872910e24674af480d903125b44386411f823e078412f84570732094435e826083c301cc08f8ff1227a12b412592470312523c130411f83ba01cc256824b0e1a09ac12f864924a6047c94e858b099e21e4438887b0aa645643fc919d0ebe5a8ca0c92110b6e0f841fd80c1041e07940f0915f227a084ca0f850f044a48140e28f5684d709ac9f5839904a109ae386913d08aa09ac256858704960904926825084d712b4125870d227a194c039866b0b0e098403c9337020a064c1bb924b2e4509861d182cc84a30944aed819484270ddc1094073ab0e01cc1d3917680e7561c130913d095a092c24e8587286e062485e859b00e50986256824b2dd65bcc0ce870d031248cc44191ad24a6097e1f88bc106a630aa128c3f10d71022639a84ad01b20264044424b8db6098208fc4ad0b16047c125913c823f12b42c584cf095a19241e1811e8497133c33382cd095a1924b10818907fe065436d872510f61d7c1e185b6831f136c81090f32b3d032e47680ca816b063c12580d91f4e40e4ae780b5049f2b7c0ca806917622e843258ed2816b573c81c8fa701b2092c36980b506a62b4c5af8b6116ba192c35040b5ab9e40e47d380d9049602d45698b5f0aae094205ac24b004640e47d380d9049e094405a8ad901020eaa128c8ed06aa21c435586f1233a2e945cc85872319093e33590390aae00ac5b7418f849e063c1d08b76831f093c24e818f04961b4c3768023034a5cb4325861d119221c48698251036e455c95e86f50742238a128c24b0b0e162c0db8b9b22f22e42127d5cf093a092c0918ae316ce23b41a988771066435c5d7963106b65b7c27d424bab9e102c12584851f4e1004241824f08f6435c42f90d305ba097a125c40b09060694127847b04a2100406c972d21ae015c433885f0716472c3ff937507f612cc357824a84bf)) (q (ReplayFast.packedGroup 6 0x2410a8045000e00bc029802300ba021403a808d10f61d7c01692af187d00b6042808d10f61d7c438919d001208541cc9191005a4abc2a981930566304a03acc4f00d22cbc615405d808a001c0178053001200fc02e86d30732306a02ec009009e304c60d81631829011600482150092536c044835b000e00bc0298023009200240228faf269601740df904d2bf6021202ecf4d03da3e12022c08906b6001c0178053009201147db8587010a313c61f8bc7238201561d980c2808b02241ad802f00124d2c0e681c12bf602147a881ed1f0d001e02980230092002491f805506b6022402e8007008a3eec9a581c11af641cc2d590750962419a02ec215001101560298023000e01247f8800900ba01546278399165e306c01f8c2a80bb014c0118007009248fc0048399071a304a02ac6d30012155c188838d009e3052022c35b011241bc0228fba80a701247f8848b00120854208805307a20e642488003070a01542cc848900ae01741b882eb08ae1af4213405580120e64248800301120d6c10a8fb901165ba421382eb2045014e0248ff100a60024024814500a9014e004848b042a10442cc848900a60dc401f805587321242029c4eb0b0a48d42a792ae809f0e64004404980120e64000804f00a6306c0048049009e014c02a8c1500db3044030c5011825015610a802309e230542c380811046053a029c00b2c56014c2d1404f8092002410a824b009e015409583a3050a002cb1585a316e22d64476887b0ebe161c2da855d0ab6154c011864b1afe21f43b088770f920d4c1e782ef05da0184036815116d6133c5b6406d91da21dc3e4864b122e2e744899133286a1e3c35884ef026204ea030c64b047a32f418f86b105fe5024485876a80ab013c02481950496002410a80230256192c1d190e1176224845d0824f10ee161ca048d7f204a082435884ef09a62e4c2a9815101c62ed2027c04f032a0124335812b21c221c48ce80550ca6306c15486bd00f2113c1ba819303ea313a02ac04f009204ac3258009042a008c0e391990c49013e0248009042a008c1ad8089009e30542c3805187264132027c08906b6008c335813f055201b4095822711da21f43b083cf05d20b8c080938b1cf65354a8a81cb233e4cda024c491084a002c335874300120e8c213841100924d0c1e8404989160d4c036830f044e002410a866b00060d6c02483710ca60414871807901864cdc11e81c11f3501261c283530dae08542c284cf0c9a54ec0668827104a20b435891590f921d8418c847d056e0f3a018c7eb165e32ba017c0010939005e125872880230e34088400d8c22183c02a4001801a000438086c10d6a13cc335814727e2285428a811324fe0cd40aa803100be091411486290e1d003600087010d6a13cc3358bff001a0044975850d04ee0142008c01100022ffc00487010d6a1c6c106821306b6022426c4011801a00045ff80090e021ad438d820d1fe219ac008873b002e00bc0e293b905ca0f34aa7807a805f0024a6b804d1945005e27992eb0a1a0704028401189e630140e28d3e801b0004005800d04260d6c0448393209d0036000864f00162ffc38086b50e3608347f8873b07260034063804d03450036004821306b6022403f82770019000601780110e3613cc3728495009259245ff80091fe2005c327866b2c5608940008b3904260d6c04481e325d658d48de800c809313cc1398305028e535c69b805e802f581c8a24011802e0124027858f0b2e164c0308075036215dc00886531152084c1c9807f801205b41ad8089237d01ee044811c8023005c0248061009e01d42cb80090b26163c03d81db129a4e2c03f93310426004203dc01700920184027807503620e4a03ac5970012164c2c7866b21e2535c0e9862d08ce11949c58065106e143c86e94c319450196aca81d280c3013c2cb80090b26163c02480170cd64bac28782130aa20144a8a81c11bca02247a681f11dbd014687894d70c5a11949fe8d31106d013e024801709e64acc7f88bff297e084c3209575009e0f540e080512dea4b9a028d00700c9013ea5f81ab2aea2ffc959804909e6013c8c492e705160582027c01717fe084c1f38ff100920e4c00481db27163602024c66b285213cc024804f038a2ffcabb80510af6070c0048ff1002e084c00883af0265014633585770e91013e5ff8ff10092005ca5f858f001201d41c98164809b18b402680da8093005c0c381bd17fe072ca5f82550b1e55dc004821f0aa2028a00bc147002e13cc3748514803b2dbc1cb8c12802f13cc13994d709e609cc38d8017003a01248f1401d8cd61c6c2798273002e1324374849500a20844a898305061e57b48f187790d162ffc0a3805f27e206bcaba820d0012285483082bb05ca4efc6ce807b2aba09a470980a7077235146b58d631b4a387200bc71b09e61ba424a80510422007400b871b09e61ba424a8307060a02a401983ed00a20c3c7f88bff028e4fc407795750012094c15d93b305ca4efc6ce807b09ce09a408e80a70772013c6b181071b4a0a0c70e401d8e3613cc374849500a2084400b8307060a02a401983ed0b8a0ac4279871b0dd2125418382730b8a5bec08b93f10b1e4efc30b401781521c6c27986e9092a0c1c18282730b8a0c3c33585f92aca57b486c82d12df60b6400481172852) (q (ReplayFast.packedGroup 6 0xe7414280ad01ae0b5c2dd86d52d7e218442f88530ffe0d0200bc00b00fe007412580170056032c43b8833011200a4012402b8cd640e403781d100860694bbd83632e5a02bc05a813908ba03141808249027a04b40fd81d2802f007406c80230002014402585870102005c4308871233a000cb688aeb21ae2cc2001c66b0056000a028c007000200a4589404585465712014c01d0046161c1ad808900a1007606c8023000e00043748147007e00740258b19161e1b4c2808b1101024b8c43081a8803b00fc00380010c96007464986d3045621dc4198025069e3052012c001000e324cb7f878519090076325803f01b2008c0038587108621dc41980292dfe0074369878518ee502401284e92d7500a632580d90cd63f2401f8023000e00741a7806c804b001c030401d80d21fac63f4007819a0e5401496ff00d60d94022800702f60072003c06b0052161c02a974d10f21efc16f802300025bfc11786d3008a001c0a383650cd6002c00180592d0e01f497484e92812009203ec2bb2766214202cc29f028e0ba4acb83c90582563c11980af066a02d42b2919e808b01ac02280558c96000a022c06b0052161cb7f82df00460004ba6822f10f221dc438887b0da620cc8ce875f00aa042c001829f169a30c44b089650aae4974022405580d600a42c3974d10f2456416f802300025bfc11786d3235a001c374871b0dfe02f4618940909d21254016800b282e4cbcb51402d815a0162014d6ff05be001c0a3806b004600040148055187e08bc61985570da608ac1ff802d10f221dc00585fb0c5620cc05691550f0a016406183472e2e0cd408591272b4501561cb800116e100a60008028800f035400340298c96012a003c06b049600040148395000e0b7c5e18bc706fe2f12027c17b07fe2faa014c04f00d6092c02a802905fa008c38b807d0b0e0e541bf84eb002e30dcb1b8c3880fb0224035824b00aa00a4000807d0de2155c1aa804a80fb00040f4404f81b2013a014c06b00d20e5400382df05fa00046188c3f1d2e310c014800280ab0e5400382df0132030c02a806b00460e5437f807d02de020412580bd178a1f343e084fd0005015603e839500022f1c00382df013201ac02a8083800230fa03ec395000e0b7c04c8069000e0b7c0008c4f032a01ac12580230b0e0dfc00b89d519be01f4598406b80d601c606c807e80d70e542088395000e035433580010e36038c37f80ef01fe1094245842701ea002c04180ad07a20164374849509ea01ac03840ff872a109407780e30dfe0e5406a87170202543c94f911b07f6000424580c308aa4dd407f8804820303bc00080e3072a1c5c306848b0186115427586d5052e03feb81800281c70e5406a80e30aae1222071c0d5072a038a077c0d5072a1222071c489084a038c077849681eb133c0bc40ef89d617642f38d33001617ec8aa80c281c7000424540d7a1c60fdc122827a81ab19ac06a8fc9001103560ee80cd872a001a064c58b0b0a10c2063c58b162e4be205ec5570de2200443093750e0e0fec2fd950e8173141c04ac48f012902d627183f281674a7c09c84e3091d029e0a380a181120d6c7dd824d20dd025669d800a8117082c262406b84c603d2029c0a1017100c62c5800b8062022c1f480530062022c1f4800b163e1674af4838b01ae0e5c27f400b8062022c1f4800b00a700241cf8052801700c404583e900020dcc38a806b09fe002c06c95cf00de11641c78369069a0a6c33385570de2115486a838505d6217c12c87ff05c2095c04a835080d700c404583e901b200c404583e900020dcc275866b0a320e3c22a84590aae01ac1a8950b04ae10140d0819f0cbe34cc17088051002132c2d785fb0c9e1fe440a869b0dca54e493384a70ae60a3421183f50182064c12e820529863f1a035c03101160fa428c806b05c20266327860d2bda4a7c933406b811600c41f484590aae00041b984eb0b761b54af78370806300c4045806b09fe029c617809901530e7c00440a78062022c5cb406b8062022c1ca8c2e808b4abc03585b2806300c406a8031008a0024046c39d00dd01161cf8031800e0b7c33580a9014e008c02280310c962c92022c0230102218441185870da602343788557255e21c42d9919d2da20112054c0011849029e58f95ff2bd213fc1cb8b6a8117028c04580a5802a0282051c3a7001102861d280b481170e6c27f405d80f6127404584c104aa028402e80b300121304b74829523b90176260807b0116095402e80a1068e12741e380052dd204a2050c49d06b6130483990750b4e0a5402e408b80ea01ec26081a5016a0d6c044849d1dca095483984dd059e0b2c05e900b2c1e0012042c023077a0e141f24075810a130403a88d901165a0405291cc811701d403d849d03fa021e1ad808920e901d603d849d010a130403a835b01120494b49945d096241d203ac07b093a021403a9545250e00149b18d76810b01ec260958106b602240048085093a1eca042c0ff098202241ad958100f64df424e94d5043e41bc04390730b5641d4070906680f701ec03fc009073e001a03dc4c100de0e740118003070a0f4203cc08307a101d6a3581d680bb02841c284c4809339d411a8e76808b26a44d580c8805f00247ed8ebf1f2a077c9bc81b31ee500b63789139250608aa003c04929b6) (ReplayFast.packedGroup 6 0xde0398fba8067000424e812501ed009600081cf003f007c27040198032073c0a3800109c2001c00fc01f2b02017200fc00101c90066000849d003e004c0eb8329004a00640154025807a41f200cc001000e164400c849d028e03dc000849d0a0e02540a3801506b601cc8398ee509ba0274a4040198002007c00e8013000e077424e802506ca14ac1ad8073014241cc7c48e8f0056046400c8519008d00aebe780b8804b000424e81ee803f0004003849d034a07ba00ec0010026001c24e801d003e07fc0158f411e1a070c73b8f73011e009200fc001003a004c003849d003e3d047868037039e3dcc2d785ad1ed23dbc67b81092f9e42dc29496a9112204f4b378033028e4f6407b40378002007424e801f1e1a3cbc0098f411cee02447b9802581e216b47b790b70a0e3d8c7ae8477050d007e0008013000e12741018025003e00e40e981d7006e168401d902b007b16b481f403b83ae074c7088dfd2cea535a01bc15b006e16b472f40398002007c24e80131e26000424e80070026080c0128dc503ae00dc2d081b703dd00de2a1853b01fa028200fc001093a001c0098203004a00dc78981cf003d00de000849d000e004c1018025003e073c6b4401f8002127405381d4803b0004003849d003e00ac00e8001093a001c10180131d9e009401c401d80021274003801f0056004c7a0801d00021274003801f025e004c0e9802b83fe080475c401f8002004c003849d003e07fc7a083c5000a3dcc000849d00263d042d785ad1ed23dbc1c083c31ea9007e00080c1025e004c003849d003e009441c837a8053119c22d80652ce9009600082051f5606142d094e9297242ac614401f825e004c0e9401d80023cbc08a812f1de63dcc2d785ad1ed23dbc67b81092d5211247ae846b27ae3d8c501852f0a2d005e00385a10a3208d2009c001000e07ec0fe849d0026168428c8017003a3ae411a8ea2803b000424e821b03ee07ec28c801d03ba025c00f8f731e1a00947b7810d1eaa3b2c1e08561000a0a4419f8365090d00960008115012e12740bb93b10f121e3c14887a10eee0d9c0cd8d1d09c2073473b401f800212740fb81fb0a32007404b81dd0232007c27081cd004a00a4a1e80410f2e1dcc3d1819906ca00ac78f8919061e03da015cbe11a3a39d2014cd571e39009628c81fb03fa086c0ee810d0a5e009478f900108923562012c11903ba355c024803d1e2e248c06787972d221dcc68e401d9e5e08d478740178002004c2d08519093a001c0fe81fb03ee087410d81dd039607242708017003a00947c9810d07763e22012c001039613840e4849d012e0d9c00f8f6f1ee639dc283801901d20ae404a877f2946001422480931e91007e04b8d2d02321e943d387990f0638840ac8063073a050a00ecebd1d723bec7e98d2d021a1e94772879901f5005e00084e10a32127402d800703ba007475e8eb91fa6005a00ec00109c2001c0ee849d003a3e5473c8f2f0b5600dc04780e9057205c47c780050d061a343498f990872007c3b99503296611ac11b8f8c803f1d94137828306c23e2200ec5530a32077404b8367002e076473b80e90572001400c877f2946050c7a482c52c1d00663b987a31a3a048200bcd2d02e21e943cc8e208027000400381b7093a03dc003819d03ee0552003c001000e004cb0482668027000400380130b521c74004849d002e006400e804d1b3e14cc050401d800e535c00cc001000e12740d880f6802f000400380170362070426084e0802f000400380130b5213e424e87d707aa005c0e581cd2a2e02542328dd12156401c2238a0e802f000427084c1239e0172009c013000e52fc00081b1035e07040de84e1046202dc26040138002002424e85cb0002001c24e8009139a0f9c0d5926301b6007a003c0070002169c004849d0026065c1e5818107de42f410f8dd1000a422ca24808a802700042d38d5d2a2a039a003c001093a169c8ed80088007014c05140018002004c03f80072072573c001801708220f4424480570915005e03f808d000d000e03f800700de0e7403f80072b9e000403d80130c92036481c822f00fe001cae780010026162c06c806f2072005c1a9804f00062fc43528be8802f01fc00395cf00f6004c235858b227e21f43b0887b0ebe21c48ce8877106621e43df824b0c92036403790390f0a000c175829b22820b041e797070162085c00c9245002e156c385401980fe001c81c8082802f1e142c5924524ae0a3c352870909de13b45f489c50075001e03f866b1f92001c03f80130002005c2208435087e03d406c8478802f006400080070026005c0b5807f03ba008c324933310f221dc8ac8833004a05ec2e7899100d21b4c0388c77003a5022012cc9301e6321200cc007002605ac03f81dd0002006460d849105be015460a8c1112b2255436992f90046502443c801d8f7a13bc2768044803300040038013002e05ac03f834f0882324c06c8b190d4a31fa00bc58b0b0a10d2009c07f0cd63f2400580d9002e000400e8013034a5cb48888025087610440ca806908be118c38a8018804b0074005801701b219ac7e48013011a01e2009c0070002127c2208435092211e421f843d002613ac17d80671a4e2a242dd809905ad00763358fc90016005c0038001007e127c2208435092210fc25284eb0aae)))) (q (q (ReplayFast.packedGroup 5 0x540044001800200dc007864f003e001c1cf80eb073a0024b6e801c800300dc00880010085003e00780370023051c008802b0a55003e0098029003e003c17d834911e600741ca8019002a02a200bc1fd002e573c0158086802f005c06e80068003000404240458002048a021c00109c1010600083d2807f0004140403d800208fa01dc00104cd00e600082a4806f000426a403380021332016c00118c900ae000849c8053000424d40258002323a010c0011891007e000841a803b0004200401980020faa009c00107c9003e00083bc800f000400780af0026001c24e8019003a02d405990bd003e3e9485a93b31a85007e000849d015e02d423581dd09ca007c85d809f043600946ae8f7500422f847908147039601d427040259e06402416580771bc2001200fc001093a02bc0ee802b298615947908f7503222d3c9ce401d8002006400380132776003c24e800b217a03240e38475247a5a3485a40198002004c003849d000214640ee8087028e3c846ab8f7509e24eec73590bd02a64ba41fc8017005a079c00540178002121a007c0010026127474e8001093a005c00990bd003207340e4800f0a32001c00e810d217616ac85a8cf702f9007618781dd01362d3c12d40198002007c00bc0010026127404f8001001e146424e80131d3a005c1e6801c802f0004374830f002e1464009849d028e3c840b981370f1e1f947d2809f19ee042422496a921360f7423594ff2151005e0008016801f0004009849d001e3f740008013093a006474e8001003f007c003401980020094009800703ba12741878e9d1eea072400c40258026001c0ee802503f207cc014830f0002127474e8f971e0607240e680971e4213841b384d702ea05dc83a810d217500a60008007004a004c24e8e9d003f073400f40258002003c00bc013093a3f72007c0170002083c009849d1f4a027c2248e9d19ee1fbc05d8e6b1eea3554a61823b112214e4007835b003b01cc83a40178002004c24e8017003a070c74e401d802e001c0d280010026001c0ee849d01ee0c3c00cc9191e41005e0a4820f0026081c003401380020074009800703ba127400c8017004a168401485310a5215842b18d591aea3c7c2d78f1b00661ba44a08cf703b6034c6e740338002001c0ee8d59093a02241ad8f168053000401285a10a32005c00c801d000e077424e8d571ad1009600080190026001c24e8591034e13ccb758c2908ce11940148065116a425cb458dd0802f000400c8013000e12747898017034e16440aa84f32dd630a42328029116a53ac01b40178002005c00e40198026001c00c81470002127401280330652) (q (ReplayFast.packedGroup 4 0x1c00080110c32192439b800b110a5b4c26d88330bf644e42a9837b039a57ea008c043000e1264000963f2a2219740088013041e072c0e681c12bf6002c2c58183018e42f478f8e9b20e63e542a9855b0aae157423993a30036111c3c487e90efa1e54206939301f6429477f8f730a821ec2009c0110002001c00986d30e4e21dc41985fb246258fc1d3956307363ff4004859b00de304a009c0a3000258fc03780072da6002ca88865d00260e6c54493292c8600f459783a11825004e000963f00de04d2008c0010da61c9c43b883300860d1c00887850bf6004c00080072da6002c2c5866d0932072c0e68039217a07740fe81fb13dd004e00086d30e4e21dc41983470ea6154c00885fb0086001c1d096d30016162c00980050d3e132c1e280c6802737f4149837b021e137c01a811b1f790046369822d1d22218430c941a801b02240a640018026003400880010006005407b400d801a14ac01f400d801a004e00483a7000100360038011001a000424c96d30016004c000839b2b9e10d2009c1dd0b0a42f40fe81f703f63bfc7ca8f73012e0e6c1d287f728760342006c00101460044003821d04360d7c00680132b9e00041cd8219088210fc0768a888027166c08f801700664824958800a8023000400396f30145003e1d381ad0006) (ReplayFast.packedGroup 3 0x46336858b0016003e329862910e6356cafd917905a60a9cb28805f0485000e00b80150022003400080070586008c2c380f9001e000c0ae8068802f0044006802c802b00ec008c01100120e9c0068044802300340528044801b001c0008023008600440048215001a0e3401d400d86b602247dd81cd2bf600c40064011800200440118043002a01042c38017071a003200bc0070022000400a8041003600642cd80168037008c2c3933d10ee20cc369817b2462002c2fd96d2803300941ca8020802f0004008801524b6010200ad6f3000d004600080230021004e00490bd004e046c258937903720dea008c0430dda))) (q (ReplayFast.packedGroup 2 0x4401780df012900160018fa30006003c00080110362069c00280f70026401c9f84005800a000c0d884cb00170004001800f00161924008800d020603dc0558ffa800b000c00790e7035e00541f08001002219b434f869d0bf6341c32780051d3637dc6af8ff8802b3cec05f95951efa101a007c66d001d) (q (ReplayFast.packedGroup 1 0x6c40d7800b09960254aca93792115000600184610e3a439c0078001002215fcae48009001a137c070802f024e1d8a006c0030afe0014873800f0002) (ReplayFast.packedGroup 0 0x2b000e000400184611f4630a40d882748003000c00780050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34665 : (runProg 6 (evenMask 217) (s34665,get4 s34665 0) p34665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h31 h32 h47 h48 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7578,(R u1 Z4 1)⟩,⟨Z746,Z4644,Z746,Z746⟩,⟨Z1776,(R Z5405 u124 124),Z1776,Z1776⟩,⟨Z2675,Z6486,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z169 68),Z3881,(R Z7758 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z989 4),Z4968,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,Z5540,Z1951,Z1951⟩,⟨(R u120 Z2893 120),Z6800,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4198,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1248 57),(R (R Z5094 u86 86) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z5835 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),(R Z7034 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4364 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,Z5226,Z1507,Z1507⟩,⟨(R Z2346 u110 110),Z6190,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3385,(R Z7306 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7639 u110 110),(R u65 Z25 65)⟩,⟨Z811,(R Z4722 u124 124),Z811,Z811⟩,⟨Z1816,(R Z5443 u91 91),Z1816,Z1816⟩,⟨(R u53 Z2731 53),Z6538,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4064 u91 91),(R Z7826 u64 64),(R u65 Z208 65)⟩,⟨(R u53 Z1033 53),Z5003,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1998 u47 47),Z5579,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u120 Z2911 120),Z6886,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4243 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,(R Z5130 u86 86),Z1315,Z1315⟩,⟨(R Z2210 u47 47),Z5986,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3158,(R (R Z7171 u47 47) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z626 78),Z4415,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u32 (R u31 Z1560 31) 32),(R Z5265 u124 124),(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨(R Z2448 u112 112),Z6274,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3441,Z7423,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3794,(R Z7681 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z887,(R Z4919 u86 86),Z887,Z887⟩,⟨(R u68 Z1854 68),(R Z5475 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z6630,Z2753,Z2753⟩⟩,⟨⟨Z281,(R Z4110 u124 124),(R (R Z7852 u47 47) u64 64),Z281⟩,⟨Z1100,Z5042,Z1100,Z1100⟩,⟨Z2025,(R Z5684 u124 124),Z2025,Z2025⟩,⟨(R u121 Z2938 121),Z6935,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4291,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u31 Z1353 31),(R Z5164 u86 86),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2233,Z6058,Z2233,Z2233⟩,⟨Z3258,(R Z7201 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z681 78),Z4512,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z5315 u91 91),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6342,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,(R Z7449 u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3859,Z7718,(R u4 Z150 4)⟩,⟨Z944,Z4946,Z944,Z944⟩,⟨(R u117 Z1911 117),(R Z5502 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2819 53),(R (R Z6690 u47 47) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z329,(R Z4146 u86 86),Z329,Z329⟩,⟨Z1178,(R Z5071 u86 86),Z1178,Z1178⟩,⟨(R u120 Z2066 120),Z5741,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6988 u110 110),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z541,(R Z4325 u91 91),Z541,Z541⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5200,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u106 Z2270 106),Z6122,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3339,(R Z7275 u47 47),Z3339,Z3339⟩⟩,⟨⟨Z707,Z4552,Z707,Z707⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨Z2620,Z6406,Z2620,Z2620⟩,⟨Z3633,Z7501,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3725,Z7586,(R u1 Z11 1)⟩,⟨(R Z755 u95 95),Z4676,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1788,(R Z5415 u124 124),Z1788,Z1788⟩,⟨(R Z2691 u56 56),Z6502,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z173 68),Z3885,(R (R Z7763 u47 47) u110 110),(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),Z4974,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,Z5554,Z1963,Z1963⟩,⟨(R u120 Z2899 120),Z6833,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z373 68),Z4208,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1279 121),(R (R Z5100 u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2178 106),(R Z5860 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3074 u64 64),Z7042,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4376,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1515 32),(R Z5232 u124 124),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2356,Z6210,Z2356,Z2356⟩,⟨Z3412,(R Z7352 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7646,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),(R Z5449 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z6554 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4078,(R (R Z7831 u47 47) u64 64),(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),(R Z5009 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2005,Z5586,Z2005,Z2005⟩,⟨(R u57 Z2920 57),Z6905,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4252,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,(R Z5137 u86 86),Z1326,Z1326⟩,⟨Z2216,Z6006,Z2216,Z2216⟩,⟨(R Z3181 u64 64),Z7183,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4469,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u31 Z1564 31),Z5280,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2452 u112 112),(R Z6290 u64 64),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3489,(R Z7430 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3801,(R Z7687 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z913 u86 86),Z4923,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1862 68),(R Z5480 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),Z6646,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z302,Z4114,Z302,Z302⟩,⟨Z1135,(R Z5048 u124 124),Z1135,Z1135⟩,⟨Z2029,Z5696,Z2029,Z2029⟩,⟨(R u121 Z2942 121),(R Z6942 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,(R Z4303 u124 124),Z493,Z493⟩,⟨(R u32 Z1395 32),(R Z5171 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2237,Z6078,Z2237,Z2237⟩,⟨(R Z3263 u95 95),(R Z7226 u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 Z689 78),Z4522,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1618 32),(R Z5321 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2576,Z6354,Z2576,Z2576⟩,⟨Z3566,(R Z7470 u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3863,(R Z7723 u110 110),(R u4 Z156 4)⟩,⟨(R Z967 u91 91),Z4951,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1919,Z5521,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6706 u47 47) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4168 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R Z5076 u86 86),Z1182,Z1182⟩,⟨Z2083,Z5794,Z2083,Z2083⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6998 u47 47),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z546,(R Z4334 u91 91),Z546,Z546⟩,⟨Z1472,(R Z5208 u91 91),Z1472,Z1472⟩,⟨Z2302,Z6142,Z2302,Z2302⟩,⟨Z3353,(R Z7282 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u31 Z713 31),Z4600,(R u31 Z713 31),(R u31 Z713 31)⟩,⟨(R Z1736 u42 42),Z5364,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,Z6426,Z2639,Z2639⟩,⟨Z3642,Z7516,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R Z7620 u47 47),(R u1 Z15 1)⟩,⟨(R u48 Z765 48),Z4688,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1799,(R Z5420 u91 91),Z1799,Z1799⟩,⟨(R u120 Z2699 120),(R Z6518 u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4050 u86 86),(R Z7768 u64 64),(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),Z4991,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1973,Z5561,Z1973,Z1973⟩,⟨(R u120 Z2903 120),(R Z6844 u110 110),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z387,Z4224,Z387,Z387⟩,⟨Z1299,(R Z5106 u86 86),Z1299,Z1299⟩,⟨(R (R u106 Z2185 106) u110 110),Z5954,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7071,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4387,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1545 78),Z5250,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2440,Z6226,Z2440,Z2440⟩,⟨Z3418,(R Z7389 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,(R Z7666 u64 64),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R Z4907 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1833 4),(R Z5455 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z6568 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z238,Z4090,(R (R Z7839 u64 64) u110 110),Z238⟩,⟨(R Z1070 u86 86),Z5023,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2012,Z5661,Z2012,Z2012⟩,⟨(R u57 Z2928 57),Z6912,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4266,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1336,(R (R Z5145 u86 86) u124 124),Z1336,Z1336⟩,⟨Z2221,Z6022,Z2221,Z2221⟩,⟨(R Z3207 u110 110),Z7190,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z635 78),Z4484,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u31 Z1569 31),(R Z5289 u124 124),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R u48 Z2472 48),Z6306,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3833,(R Z7696 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z917,(R Z4934 u124 124),Z917,Z917⟩,⟨(R u53 Z1874 53),(R Z5486 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6666,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z307,(R Z4122 u86 86),Z307,Z307⟩,⟨Z1156,Z5056,Z1156,Z1156⟩,⟨(R u48 Z2035 48),Z5707,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R Z6958 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z514,Z4310,Z514,Z514⟩,⟨Z1403,(R Z5182 u86 86),Z1403,Z1403⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨Z3319,(R Z7244 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z699 78),Z4536,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1659,Z5329,Z1659,Z1659⟩,⟨Z2598,Z6374,Z2598,Z2598⟩,⟨Z3575,(R Z7476 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3873,(R (R Z7727 u47 47) u110 110),(R u68 Z161 68)⟩,⟨(R u4 Z973 4),(R Z4957 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1935,(R Z5529 u124 124),Z1935,Z1935⟩,⟨(R u117 Z2843 117),Z6725,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4182 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u56 56),(R Z5082 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5809,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3002 57),(R Z7021 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4346 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u95 95),(R Z5214 u91 91),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2320,Z6162,Z2320,Z2320⟩,⟨Z3372,(R (R Z7287 u47 47) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u31 Z722 31),Z4616,(R u31 Z722 31),(R u31 Z722 31)⟩,⟨(R u106 Z1746 106),Z5382,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,Z6442,Z2660,Z2660⟩,⟨Z3651,Z7525,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R (R Z7631 u47 47) u64 64),(R u65 Z21 65)⟩,⟨(R u48 (R u32 Z778 32) 48),Z4692,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1808,(R Z5426 u91 91),Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z6526,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z192 1),Z4060,(R (R Z7814 u64 64) u110 110),(R u1 Z192 1)⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨Z1977,Z5572,Z1977,Z1977⟩,⟨(R u120 Z2907 120),(R Z6873 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4232,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1310,(R (R Z5112 u86 86) u124 124),Z1310,Z1310⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7136 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4398,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 (R u31 Z1556 31) 32),Z5259,(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨Z2444,Z6254,Z2444,Z2444⟩,⟨Z3425,(R Z7397 u64 64),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3784,(R Z7674 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z875,(R Z4913 u86 86),Z875,Z875⟩,⟨(R u4 Z1838 4),(R (R Z5461 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z6614 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4099,(R (R Z7845 u64 64) u110 110),(R Z254 u14 14)⟩,⟨Z1090,Z5028,Z1090,Z1090⟩,⟨Z2021,(R Z5677 u124 124),Z2021,Z2021⟩,⟨(R u121 Z2933 121),(R Z6916 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4280,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1340,(R Z5159 u86 86),Z1340,Z1340⟩,⟨Z2225,Z6042,Z2225,Z2225⟩,⟨Z3242,Z7197,Z3242,Z3242⟩⟩,⟨⟨Z644,(R Z4504 u124 124),Z644,Z644⟩,⟨(R u31 Z1573 31),Z5305,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),Z6326,(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3505,(R Z7441 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3840,Z7713,(R u4 Z144 4)⟩,⟨Z938,Z4938,Z938,Z938⟩,⟨(R u117 Z1903 117),(R Z5497 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),Z6682,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z322,(R (R Z4130 u86 86) u91 91),Z322,Z322⟩,⟨Z1167,(R Z5064 u86 86),Z1167,Z1167⟩,⟨(R Z2053 u56 56),Z5724,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2951 57),Z6976,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z519,(R Z4315 u91 91),Z519,Z519⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5193 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u48 Z2249 48),Z6106,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3331,(R Z7254 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4546,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1692 65),Z5338,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,(R Z6390 u47 47),Z2609,Z2609⟩,⟨Z3613,(R (R Z7483 u47 47) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3877,(R Z7751 u47 47),(R u68 Z165 68)⟩,⟨(R u4 Z982 4),(R (R Z4963 u91 91) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1944,Z5534,Z1944,Z1944⟩,⟨(R u117 Z2847 117),(R Z6778 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4192,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1235,(R (R Z5088 u86 86) u91 91),Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5825 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),(R Z7028 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4358 u91 91) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1501 32),(R Z5220 u91 91),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2339,Z6174,Z2339,Z2339⟩,⟨Z3378,Z7301,Z3378,Z3378⟩⟩,⟨⟨Z736,Z4630,Z736,Z736⟩,⟨Z1761,(R Z5394 u124 124),Z1761,Z1761⟩,⟨Z2665,Z6470,Z2665,Z2665⟩,⟨Z3684,(R (R Z7563 u64 64) u110 110),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7582,(R u1 Z5 1)⟩,⟨Z749,Z4646,Z749,Z749⟩,⟨Z1777,Z5407,Z1777,Z1777⟩,⟨Z2681,(R Z6490 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z170 68),Z3882,(R Z7759 u110 110),(R u68 Z170 68)⟩,⟨(R u4 Z990 4),Z4970,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z5541,Z1954,Z1954⟩,⟨(R u120 Z2895 120),(R Z6805 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4199,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R (R Z5096 u86 86) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),(R Z5836 u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z3039 121),(R (R Z7035 u47 47) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4366 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,Z5227,Z1509,Z1509⟩,⟨Z2347,Z6194,Z2347,Z2347⟩,⟨Z3386,(R Z7342 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3759,(R Z7640 u47 47),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R Z4724 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,(R Z5445 u91 91),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z6542,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4066,(R (R Z7827 u47 47) u110 110),(R u65 Z212 65)⟩,⟨(R u53 Z1036 53),Z5004,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1999 u47 47),Z5580,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6900 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4246,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z5132 u86 86),Z1317,Z1317⟩,⟨(R Z2212 u47 47),Z5990,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3175,Z7173,Z3175,Z3175⟩⟩,⟨⟨(R u78 Z627 78),Z4416,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 (R u31 Z1561 31) 32),Z5266,(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨(R Z2449 u112 112),(R Z6278 u110 110),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3443,Z7424,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3797,(R (R Z7682 u47 47) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z888,(R Z4920 u86 86),Z888,Z888⟩,⟨(R u68 Z1857 68),(R Z5476 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z6634,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z290,(R Z4111 u124 124),Z290,Z290⟩,⟨Z1101,(R Z5044 u124 124),Z1101,Z1101⟩,⟨Z2026,Z5685,Z2026,Z2026⟩,⟨(R u121 Z2939 121),Z6936,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4294,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u31 Z1358 31),(R Z5166 u86 86),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2234,Z6062,Z2234,Z2234⟩,⟨(R Z3259 u95 95),Z7217,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u78 Z683 78),Z4518,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5316 u91 91),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6346 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,(R Z7450 u47 47),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3860,(R Z7719 u110 110),(R u4 Z152 4)⟩,⟨Z956,Z4947,Z956,Z956⟩,⟨(R u117 Z1913 117),(R (R Z5506 u91 91) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R Z6694 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z330,(R Z4156 u86 86),Z330,Z330⟩,⟨(R Z1179 u95 95),(R Z5072 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u120 Z2068 120),Z5745,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2979 121),(R Z6989 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4326 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5205 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u106 Z2272 106),Z6126,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3341,(R Z7277 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u31 Z708 31),Z4590,(R u31 Z708 31),(R u31 Z708 31)⟩,⟨Z1718,(R Z5360 u124 124),Z1718,Z1718⟩,⟨Z2623,Z6410,Z2623,Z2623⟩,⟨Z3635,(R Z7511 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3726,(R Z7587 u64 64),(R u1 Z12 1)⟩,⟨(R Z756 u95 95),(R Z4682 u124 124),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1789,(R Z5416 u124 124),Z1789,Z1789⟩,⟨(R Z2692 u56 56),Z6506,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z174 68),Z3954,(R Z7764 u110 110),(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R Z4976 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z5556 u124 124),Z1966,Z1966⟩,⟨(R u120 Z2900 120),Z6834,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4211,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5101 u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),Z5862,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3075 u64 64),Z7047,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4380,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1518,Z5233,Z1518,Z1518⟩,⟨(R u48 Z2362 48),Z6214,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3413,(R Z7361 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7648 u110 110),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4732,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1827 4),(R (R Z5451 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R Z6558 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4080,(R Z7834 u47 47),(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),Z5010,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2007,Z5654,Z2007,Z2007⟩,⟨(R u57 Z2921 57),Z6906,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4254 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z5140 u86 86),Z1328,Z1328⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨(R Z3182 u64 64),(R Z7184 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4471,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u31 Z1565 31),(R Z5282 u124 124),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u48 Z2465 48),Z6294,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3491,(R Z7431 u47 47),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,Z7691,(R u4 (R u1 Z90 1) 4)⟩,⟨Z914,Z4925,Z914,Z914⟩,⟨(R u68 Z1863 68),(R Z5482 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),Z6654,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z303,Z4116,Z303,Z303⟩,⟨(R u31 Z1137 31),Z5049,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2030,Z5697,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z6943 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z499,(R Z4304 u124 124),Z499,Z499⟩,⟨Z1398,(R Z5178 u86 86),Z1398,Z1398⟩,⟨Z2238,Z6082,Z2238,Z2238⟩,⟨(R u120 Z3292 120),(R Z7237 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u78 Z690 78),Z4524,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1620 32),(R (R Z5324 u91 91) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2581,Z6358,Z2581,Z2581⟩,⟨Z3568,(R Z7471 u47 47),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3864,(R Z7724 u47 47),(R u4 Z158 4)⟩,⟨(R Z968 u91 91),(R Z4952 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,Z5523,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6708 u47 47) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4170 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1184 32),(R Z5077 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2095 57),Z5802,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R Z7000 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z548 4),(R Z4336 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1478,(R Z5210 u91 91),Z1478,Z1478⟩,⟨(R Z2316 u47 47),Z6146,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3355,(R Z7283 u110 110),Z3355,Z3355⟩⟩,⟨⟨Z716,Z4604,Z716,Z716⟩,⟨(R Z1738 u42 42),Z5365,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2649,Z6430,Z2649,Z2649⟩,⟨Z3644,Z7517,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R Z7622 u64 64),(R u1 Z17 1)⟩,⟨(R u48 Z767 48),Z4689,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨Z1802,(R Z5422 u91 91),Z1802,Z1802⟩,⟨(R u120 Z2704 120),(R Z6519 u110 110),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4052 u86 86),(R Z7799 u110 110),(R u1 Z181 1)⟩,⟨(R u68 Z1013 68),Z4993,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1974 u110 110),(R Z5563 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2904 120),(R Z6847 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4229,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R Z5107 u86 86),Z1300,Z1300⟩,⟨(R u106 Z2186 106),Z5958,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7081 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,Z4388,Z599,Z599⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5255 u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2441,(R Z6230 u64 64),Z2441,Z2441⟩,⟨Z3420,(R Z7391 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3778,(R Z7670 u47 47),(R u65 Z34 65)⟩,⟨Z864,(R Z4909 u86 86),Z864,Z864⟩,⟨(R u4 Z1834 4),(R Z5456 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6602,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4092,(R Z7840 u47 47),(R Z249 u14 14)⟩,⟨Z1082,Z5024,Z1082,Z1082⟩,⟨Z2014,Z5662,Z2014,Z2014⟩,⟨(R u57 Z2929 57),(R Z6913 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4268,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1337,(R Z5146 u86 86),Z1337,Z1337⟩,⟨Z2222,(R Z6026 u64 64),Z2222,Z2222⟩,⟨(R Z3209 u110 110),Z7191,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z637,Z4492,Z637,Z637⟩,⟨(R u31 Z1570 31),Z5290,(R u31 Z1570 31),(R u31 Z1570 31)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),Z6310,(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3500,Z7438,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3835,Z7706,(R u68 (R u65 Z116 65) 68)⟩,⟨Z926,Z4935,Z926,Z926⟩,⟨(R u53 Z1879 53),(R Z5487 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6670 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z316,(R Z4124 u86 86),Z316,Z316⟩,⟨Z1158,(R Z5057 u86 86),Z1158,Z1158⟩,⟨(R u48 Z2039 48),Z5719,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,Z4312,Z515,Z515⟩,⟨(R u32 Z1407 32),(R Z5185 u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2242,(R Z6098 u64 64),Z2242,Z2242⟩,⟨Z3321,(R Z7245 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4542 u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u1 Z1663 1),Z5331,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6378,Z2602,Z2602⟩,⟨Z3589,(R Z7478 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3874,(R (R Z7729 u64 64) u110 110),(R u68 Z162 68)⟩,⟨(R u4 Z976 4),(R Z4958 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨(R u117 Z2844 117),(R Z6730 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4186 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1215 120),(R (R Z5085 u86 86) u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5814 u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3003 57),(R Z7023 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4348 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1498,(R Z5216 u91 91),Z1498,Z1498⟩,⟨(R Z2321 u47 47),(R Z6166 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3373,(R (R Z7289 u64 64) u110 110),Z3373,Z3373⟩⟩,⟨⟨Z732,Z4620,Z732,Z732⟩,⟨(R u106 Z1749 106),(R Z5387 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,Z6450,Z2661,Z2661⟩,⟨Z3675,(R Z7528 u47 47),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7633,(R u65 Z22 65)⟩,⟨(R u78 Z785 78),(R Z4700 u124 124),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1813,(R (R Z5428 u91 91) u124 124),Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z6529 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4061 u91 91),(R (R Z7816 u47 47) u64 64),(R u65 Z202 65)⟩,⟨(R u53 Z1027 53),(R Z4999 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z5575,Z1984,Z1984⟩,⟨(R u120 Z2908 120),(R (R Z6880 u64 64) u110 110),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4234,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1311,(R Z5113 u86 86),Z1311,Z1311⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4400,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 (R u31 Z1557 31) 32),Z5260,(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2445,Z6262,Z2445,Z2445⟩,⟨Z3427,Z7400,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3786,(R Z7675 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z879,(R Z4915 u86 86),Z879,Z879⟩,⟨(R u68 Z1848 68),(R Z5462 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z6618 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4100,(R (R Z7847 u47 47) u64 64),(R u78 Z263 78)⟩,⟨Z1093,Z5030,Z1093,Z1093⟩,⟨Z2022,Z5678,Z2022,Z2022⟩,⟨(R u121 Z2934 121),Z6917,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4282,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u31 Z1346 31),(R Z5160 u86 86),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2228,Z6046,Z2228,Z2228⟩,⟨Z3243,(R Z7198 u110 110),Z3243,Z3243⟩⟩,⟨⟨Z651,Z4506,Z651,Z651⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z5310 u124 124),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6330,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,(R Z7443 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3841,(R Z7714 u110 110),(R u4 Z145 4)⟩,⟨Z940,Z4941,Z940,Z940⟩,⟨(R u117 Z1905 117),(R Z5498 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,(R Z6685 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z323,(R (R Z4132 u86 86) u91 91),Z323,Z323⟩,⟨Z1174,(R Z5065 u86 86),Z1174,Z1174⟩,⟨(R u120 Z2059 120),Z5726,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2953 57),(R Z6979 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z526,(R Z4316 u91 91),Z526,Z526⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5194,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2259 48),Z6110,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3333,(R Z7256 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4548,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1698 65),Z5339,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6394,Z2610,Z2610⟩,⟨Z3619,(R (R Z7485 u64 64) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3878,(R Z7753 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z984 4),(R Z4964 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1945,Z5536,Z1945,Z1945⟩,⟨(R u117 Z2848 117),Z6782,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4194 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1239 57),(R (R Z5090 u86 86) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),(R Z7030 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4359 u91 91) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1502 32),(R Z5221 u91 91),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2342 u110 110),Z6178,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3380,Z7302,Z3380,Z3380⟩⟩,⟨⟨Z738,Z4632,Z738,Z738⟩,⟨Z1765,Z5395,Z1765,Z1765⟩,⟨Z2666,Z6474,Z2666,Z2666⟩,⟨Z3689,Z7567,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3721,Z7583,(R u1 Z8 1)⟩,⟨(R Z752 u95 95),Z4648,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1782,(R Z5409 u124 124),Z1782,Z1782⟩,⟨(R Z2689 u56 56),(R Z6492 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z171 68),Z3883,(R Z7760 u47 47),(R u68 Z171 68)⟩,⟨(R u68 Z999 68),Z4971,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,Z5551,Z1957,Z1957⟩,⟨(R u120 Z2896 120),(R Z6828 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4200,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1270 121),(R (R Z5097 u86 86) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2176 106),Z5837,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3072,(R Z7036 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z581 68),(R Z4368 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1511 32),Z5229,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u48 Z2350 48),Z6202,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,Z7343,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,Z7641,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R Z4726 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5446 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6546,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4068,(R (R Z7829 u64 64) u110 110),(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),Z5006,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u47 47),(R Z5584 u124 124),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2916 57),Z6901,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4248,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R (R Z5135 u86 86) u124 124),Z1319,Z1319⟩,⟨(R Z2214 u47 47),Z5998,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3179 u64 64),Z7177,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4419,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 (R u31 Z1562 31) 32),Z5277,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨(R Z2450 u112 112),(R Z6282 u47 47),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3445,Z7428,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3799,(R (R Z7684 u64 64) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z899,Z4921,Z899,Z899⟩,⟨(R u68 Z1859 68),(R (R Z5478 u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),(R Z6638 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z296,(R Z4112 u124 124),Z296,Z296⟩,⟨Z1129,Z5045,Z1129,Z1129⟩,⟨Z2027,Z5686,Z2027,Z2027⟩,⟨(R u121 Z2940 121),Z6940,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4296,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1365,(R (R Z5169 u86 86) u124 124),Z1365,Z1365⟩,⟨Z2235,Z6070,Z2235,Z2235⟩,⟨(R Z3260 u95 95),Z7221,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u78 Z684 78),Z4519,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5318 u91 91),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6348 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,(R Z7452 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3861,(R Z7720 u47 47),(R u4 Z153 4)⟩,⟨(R Z964 u91 91),(R Z4949 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1914 117),(R (R Z5507 u91 91) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2821 53),(R (R Z6698 u64 64) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z332,(R Z4158 u86 86),Z332,Z332⟩,⟨(R Z1180 u95 95),(R (R Z5073 u86 86) u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u120 Z2072 120),(R Z5750 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6991 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4327 u91 91),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1447,Z5206,Z1447,Z1447⟩,⟨(R (R Z2293 u112 112) u124 124),Z6130,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3351,(R Z7279 u110 110),Z3351,Z3351⟩⟩,⟨⟨Z710,Z4592,Z710,Z710⟩,⟨(R Z1734 u42 42),Z5361,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2633,Z6418,Z2633,Z2633⟩,⟨Z3637,Z7512,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3727,(R Z7596 u64 64),(R u1 Z13 1)⟩,⟨(R Z757 u95 95),(R Z4683 u124 124),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1790,Z5417,Z1790,Z1790⟩,⟨(R u120 Z2693 120),Z6510,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z175,(R Z3962 u124 124),(R (R Z7765 u64 64) u110 110),Z175⟩,⟨(R u68 Z1008 68),Z4977,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1971 u110 110),Z5557,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2901 120),(R Z6835 u110 110),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z378 68),Z4212,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1282 u91 91),(R Z5103 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z5866 u124 124),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3077 u64 64),(R Z7052 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4385,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1532 78),Z5234,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2438,(R Z6218 u110 110),Z2438,Z2438⟩,⟨Z3415,(R Z7376 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R Z7649 u47 47),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z4905 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1828 4),(R Z5452 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6562,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z4086,(R Z7836 u64 64),Z225⟩,⟨(R u117 Z1067 117),Z5011,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2008,Z5655,Z2008,Z2008⟩,⟨(R u57 Z2922 57),Z6907,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R Z4256 u91 91),Z436,Z436⟩,⟨Z1331,(R Z5142 u86 86),Z1331,Z1331⟩,⟨Z2219,(R Z6014 u110 110),Z2219,Z2219⟩,⟨Z3183,(R Z7185 u47 47),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z633 78),Z4472,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u31 Z1566 31),Z5283,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R u48 Z2467 48),Z6298,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3493,(R Z7433 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3823,(R Z7693 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z915 u86 86),Z4928,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1864 68),(R Z5483 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R Z6658 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,Z4118,Z304,Z304⟩,⟨(R u31 Z1143 31),(R Z5054 u124 124),(R u31 Z1143 31),(R u31 Z1143 31)⟩,⟨Z2031,Z5700,Z2031,Z2031⟩,⟨(R u121 Z2944 121),Z6944,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z505,Z4306,Z505,Z505⟩,⟨(R u32 Z1399 32),(R (R Z5180 u86 86) u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2239,(R Z6086 u110 110),Z2239,Z2239⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7238,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4530,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1623 32),(R Z5325 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2582,Z6362,Z2582,Z2582⟩,⟨Z3570,(R Z7473 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3866,Z7725,(R u68 Z159 68)⟩,⟨(R Z969 u91 91),(R Z4954 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,Z5524,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6710 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4178 u86 86) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1193 32),(R Z5079 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2100 57),Z5805,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3000 57),(R Z7012 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4338 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u95 95),(R Z5211 u91 91),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2318 u47 47),(R Z6154 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3357,(R Z7284 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u31 Z717 31),(R Z4612 u124 124),(R u31 Z717 31),(R u31 Z717 31)⟩,⟨(R u106 Z1740 106),(R Z5370 u124 124),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2658,(R Z6434 u110 110),Z2658,Z2658⟩,⟨Z3645,(R Z7518 u110 110),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7623 u110 110),(R u1 Z18 1)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4690,(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1803,(R Z5423 u91 91),Z1803,Z1803⟩,⟨(R u120 Z2705 120),(R Z6521 u47 47),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z182 1),Z4056,(R Z7804 u110 110),(R u1 Z182 1)⟩,⟨(R u68 Z1015 68),Z4994,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1975 u110 110),Z5564,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2905 120),Z6857,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4230,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,(R Z5109 u86 86),Z1302,Z1302⟩,⟨(R (R u106 Z2187 106) u110 110),Z5962,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z615,Z4390,Z615,Z615⟩,⟨(R u32 (R u31 Z1554 31) 32),Z5256,(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨Z2442,Z6234,Z2442,Z2442⟩,⟨Z3422,(R (R Z7394 u64 64) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3780,(R Z7672 u64 64),Z35⟩,⟨Z869,(R Z4910 u86 86),Z869,Z869⟩,⟨(R u4 Z1836 4),(R Z5458 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z6606,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4097,(R (R Z7841 u47 47) u64 64),(R Z250 u14 14)⟩,⟨Z1087,(R Z5026 u124 124),Z1087,Z1087⟩,⟨Z2016,Z5672,Z2016,Z2016⟩,⟨(R u121 Z2930 121),(R Z6914 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4270,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1338,(R Z5147 u86 86),Z1338,Z1338⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,⟨Z3211,Z7192,Z3211,Z3211⟩⟩,⟨⟨Z639,Z4496,Z639,Z639⟩,⟨(R u31 Z1571 31),(R Z5300 u124 124),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),Z6318,(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3501,Z7439,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3837,(R Z7708 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z932,Z4936,Z932,Z932⟩,⟨(R u53 Z1885 53),(R Z5494 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R Z6674 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z317,(R Z4126 u86 86),Z317,Z317⟩,⟨Z1161,(R (R Z5058 u86 86) u91 91),Z1161,Z1161⟩,⟨(R u48 Z2041 48),(R Z5722 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2948 57),(R Z6968 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z517,(R Z4313 u91 91),Z517,Z517⟩,⟨Z1409,(R (R Z5190 u86 86) u124 124),Z1409,Z1409⟩,⟨(R u48 Z2247 48),(R Z6100 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3323,(R Z7247 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4543 u124 124),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u1 Z1668 1),Z5335,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2607,Z6382,Z2607,Z2607⟩,⟨Z3591,(R Z7480 u47 47),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3875,(R (R Z7731 u47 47) u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z978 4),(R Z4960 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1939,Z5531,Z1939,Z1939⟩,⟨(R u117 Z2845 117),(R Z6747 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4188 u86 86),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1218 120),(R Z5086 u86 86),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5815 u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3010 57),(R Z7024 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4350 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1499 u95 95),(R Z5217 u91 91),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2334,(R Z6168 u64 64),Z2334,Z2334⟩,⟨Z3375,(R (R Z7291 u47 47) u64 64),Z3375,Z3375⟩⟩,⟨⟨Z733,Z4626,Z733,Z733⟩,⟨(R u106 Z1752 106),Z5388,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,Z6454,Z2662,Z2662⟩,⟨Z3680,(R Z7530 u64 64),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,Z7637,(R u65 Z23 65)⟩,⟨(R u78 Z786 78),Z4704,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1814,(R Z5429 u91 91),Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z6530 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4062 u91 91),(R Z7820 u47 47),(R u65 Z206 65)⟩,⟨(R u53 Z1030 53),Z5000,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1990,Z5576,Z1990,Z1990⟩,⟨(R u120 Z2909 120),(R (R Z6882 u47 47) u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4236,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,(R Z5114 u86 86),Z1313,Z1313⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7166 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z622 u14 14),Z4404,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 (R u31 Z1558 31) 32),Z5262,(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨Z2446,Z6266,Z2446,Z2446⟩,⟨Z3428,(R Z7407 u110 110),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R Z7677 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z882,(R Z4916 u86 86),Z882,Z882⟩,⟨(R u68 Z1851 68),(R Z5463 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z6622,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4104,(R (R (R Z7850 u47 47) u64 64) u110 110),(R u78 Z269 78)⟩,⟨Z1095,(R Z5033 u124 124),Z1095,Z1095⟩,⟨Z2023,Z5679,Z2023,Z2023⟩,⟨(R u121 Z2936 121),(R Z6931 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4284,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u31 Z1347 31),(R (R Z5162 u86 86) u124 124),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨Z3245,(R Z7199 u47 47),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z679 78),Z4508,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u31 Z1608 31) 32),Z5312,(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6334 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,Z7447,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3854,(R Z7715 u47 47),(R u4 Z146 4)⟩,⟨Z941,Z4943,Z941,Z941⟩,⟨(R u117 Z1907 117),(R (R Z5500 u91 91) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),(R Z6686 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z327,(R Z4136 u86 86),Z327,Z327⟩,⟨(R Z1176 u95 95),(R Z5067 u86 86),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2060,Z5730,Z2060,Z2060⟩,⟨(R u57 Z2955 57),(R Z6981 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z532,(R Z4322 u91 91),Z532,Z532⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5197,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2261 48),Z6114,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3335,(R Z7271 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z705,Z4550,Z705,Z705⟩,⟨(R u65 Z1700 65),Z5354,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6398 u64 64),Z2611,Z2611⟩,⟨Z3620,(R (R Z7487 u47 47) u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3879,Z7754,(R u68 Z167 68)⟩,⟨(R u4 Z986 4),(R Z4965 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,Z5537,Z1948,Z1948⟩,⟨(R u120 Z2890 120),Z6787,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4196 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1242 57),(R (R Z5091 u86 86) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5827,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3015 57),(R (R Z7031 u47 47) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4360 u91 91) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1504 32),Z5223,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2344 u110 110),Z6182,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3382,(R Z7303 u110 110),Z3382,Z3382⟩⟩,⟨⟨Z740,(R Z4638 u124 124),Z740,Z740⟩,⟨Z1770,Z5396,Z1770,Z1770⟩,⟨Z2668,(R Z6478 u110 110),Z2668,Z2668⟩,⟨Z3691,Z7576,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R Z7584 u110 110),(R u1 Z9 1)⟩,⟨(R Z754 u95 95),Z4674,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1787,Z5411,Z1787,Z1787⟩,⟨Z2690,Z6494,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z172 68),Z3884,(R Z7762 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),Z4973,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5553,Z1962,Z1962⟩,⟨(R u120 Z2898 120),Z6831,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4206,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2177 106),Z5855,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3073 u64 64),Z7038,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4374,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1513 32),Z5230,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 Z2351 48),Z6206,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3390,(R Z7349 u110 110),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,(R Z7642 u64 64),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4728 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),(R Z5448 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6550,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4076,(R Z7830 u47 47),(R u65 Z214 65)⟩,⟨(R u117 Z1062 117),Z5007,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2003 u47 47),(R Z5585 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2917 57),Z6902,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R Z5136 u86 86),Z1320,Z1320⟩,⟨(R Z2215 u47 47),Z6002,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3180 u64 64),Z7182,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4420,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u31 Z1563 31) 32),Z5279,(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨(R Z2451 u112 112),Z6286,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3446,Z7429,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R (R Z7686 u47 47) u64 64),Z88⟩,⟨(R Z911 u86 86),(R Z4922 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1860 68),(R Z5479 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),(R Z6642 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z301,Z4113,Z301,Z301⟩,⟨(R u31 Z1134 31),Z5046,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2028,(R Z5695 u124 124),Z2028,Z2028⟩,⟨(R u121 Z2941 121),Z6941,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4302 u124 124),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1394,(R Z5170 u86 86),Z1394,Z1394⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨(R Z3261 u95 95),(R Z7223 u110 110),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u78 Z686 78),Z4520,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1617 32),(R Z5319 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2560,Z6350,Z2560,Z2560⟩,⟨Z3564,Z7469,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3862,(R Z7722 u64 64),(R u4 Z154 4)⟩,⟨Z966,Z4950,Z966,Z966⟩,⟨(R u117 Z1917 117),(R Z5508 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2822 53),(R Z6702 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,(R Z4166 u86 86),Z334,Z334⟩,⟨(R Z1181 u95 95),(R Z5074 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2078 u112 112),(R Z5793 u124 124),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2981 121),(R Z6997 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4328 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u31 Z1450 31),Z5207,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3352,(R Z7280 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u31 Z711 31),Z4598,(R u31 Z711 31),(R u31 Z711 31)⟩,⟨Z1735,Z5362,Z1735,Z1735⟩,⟨Z2634,Z6422,Z2634,Z2634⟩,⟨Z3641,Z7515,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7617 u64 64),(R u1 Z14 1)⟩,⟨Z758,Z4686,Z758,Z758⟩,⟨Z1797,(R Z5419 u91 91),Z1797,Z1797⟩,⟨(R u120 Z2698 120),(R Z6517 u110 110),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3966,(R (R Z7767 u47 47) u64 64),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),Z4978,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1972 u110 110),Z5558,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2902 120),(R Z6838 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4220,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,(R Z5104 u86 86),Z1288,Z1288⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5872 u124 124),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3078 u64 64),(R Z7067 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4386,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1536 78),Z5249,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2439,(R Z6222 u47 47),Z2439,Z2439⟩,⟨Z3417,(R Z7387 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,(R Z7651 u64 64),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R (R Z4906 u86 86) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1831 4),(R Z5453 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z6566 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z4088,(R (R Z7837 u47 47) u110 110),Z228⟩,⟨(R u117 Z1069 117),Z5021,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,(R Z5660 u124 124),Z2010,Z2010⟩,⟨(R u57 Z2926 57),Z6910,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,Z4260,Z440,Z440⟩,⟨Z1335,(R Z5143 u86 86),Z1335,Z1335⟩,⟨Z2220,(R Z6018 u47 47),Z2220,Z2220⟩,⟨(R Z3205 u110 110),(R Z7187 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z634 78),Z4482,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u31 Z1568 31),Z5284,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R u48 Z2469 48),Z6302,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3495,Z7434,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3830,(R Z7694 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z916 u86 86),Z4929,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1871,(R (R Z5485 u91 91) u124 124),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6662 u47 47),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z306,Z4120,Z306,Z306⟩,⟨(R u31 Z1146 31),(R Z5055 u124 124),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R u48 Z2032 48),(R Z5705 u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2945 121),(R Z6945 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨(R u32 Z1401 32),(R Z5181 u86 86),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2240,(R Z6090 u47 47),Z2240,Z2240⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z695 78),Z4532,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5326 u91 91),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2585,Z6370,Z2585,Z2585⟩,⟨Z3572,(R Z7475 u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3868,(R Z7726 u64 64),(R u68 Z160 68)⟩,⟨Z970,(R Z4955 u91 91),Z970,Z970⟩,⟨Z1933,Z5527,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6716,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4179 u86 86) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1196 32),(R Z5080 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2102 57),Z5806,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3001 57),(R Z7015 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4340 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u95 95),(R Z5213 u91 91),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2319 u47 47),(R Z6158 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3359,(R Z7286 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u31 Z719 31),Z4614,(R u31 Z719 31),(R u31 Z719 31)⟩,⟨(R u106 Z1743 106),Z5371,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2659,(R Z6438 u47 47),Z2659,Z2659⟩,⟨Z3647,(R Z7521 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R (R Z7629 u64 64) u110 110),(R u65 Z20 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4691,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1805,(R Z5425 u91 91),Z1805,Z1805⟩,⟨(R Z2716 u124 124),(R Z6522 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z4058,(R Z7807 u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1016 68),Z4996,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1976 u110 110),Z5565,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2906 120),(R Z6862 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4231,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1305,(R Z5110 u86 86),Z1305,Z1305⟩,⟨(R (R u106 Z2188 106) u110 110),Z5966,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7127 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z619,Z4392,Z619,Z619⟩,⟨(R u32 (R u31 Z1555 31) 32),Z5257,(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨Z2443,Z6238,Z2443,Z2443⟩,⟨Z3424,(R (R Z7396 u47 47) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3783,Z7673,(R u4 (R u1 Z36 1) 4)⟩,⟨Z873,(R Z4912 u86 86),Z873,Z873⟩,⟨(R u4 Z1837 4),(R Z5459 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6610,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4098,(R (R Z7843 u47 47) u110 110),(R Z253 u14 14)⟩,⟨Z1088,Z5027,Z1088,Z1088⟩,⟨Z2018,Z5674,Z2018,Z2018⟩,⟨(R u121 Z2932 121),Z6915,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4272,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1339,(R Z5157 u86 86),Z1339,Z1339⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R (R Z3232 u47 47) u64 64),Z7196,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z641,(R Z4502 u124 124),Z641,Z641⟩,⟨(R u31 Z1572 31),Z5301,(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6322,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3503,(R Z7440 u110 110),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3839,(R Z7711 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z935,(R Z4937 u91 91),Z935,Z935⟩,⟨(R u117 Z1900 117),(R (R Z5496 u91 91) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),(R Z6678 u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z321,(R Z4128 u86 86),Z321,Z321⟩,⟨Z1165,(R Z5059 u86 86),Z1165,Z1165⟩,⟨(R u48 Z2045 48),Z5723,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2950 57),(R Z6970 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z518,(R Z4314 u91 91),Z518,Z518⟩,⟨Z1410,(R Z5192 u86 86),Z1410,Z1410⟩,⟨(R u48 Z2248 48),Z6102,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3325,(R Z7253 u110 110),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4544 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5337 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z6386 u110 110),Z2608,Z2608⟩,⟨Z3594,(R Z7482 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3876,(R Z7747 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z980 4),(R Z4961 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1942,Z5533,Z1942,Z1942⟩,⟨(R u117 Z2846 117),(R Z6763 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4190,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5087 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5823,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3011 57),(R Z7026 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4352 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1500,(R (R Z5219 u91 91) u124 124),Z1500,Z1500⟩,⟨Z2336,Z6170,Z2336,Z2336⟩,⟨Z3376,Z7296,Z3376,Z3376⟩⟩,⟨⟨Z735,Z4628,Z735,Z735⟩,⟨(R u106 Z1755 106),Z5389,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,Z6462,Z2663,Z2663⟩,⟨Z3683,Z7540,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7638,(R u65 Z24 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4708,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1815,(R Z5430 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z6531 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4063 u91 91),(R Z7824 u47 47),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),Z5001,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1996,(R Z5578 u124 124),Z1996,Z1996⟩,⟨(R u120 Z2910 120),Z6884,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4242 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1314,(R Z5129 u86 86),Z1314,Z1314⟩,⟨Z2209,Z5982,Z2209,Z2209⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7169 u64 64) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4412 u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 (R u31 Z1559 31) 32),Z5263,(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,⟨Z2447,Z6270,Z2447,Z2447⟩,⟨Z3430,(R Z7422 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R Z7678 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨Z885,(R (R Z4918 u86 86) u124 124),Z885,Z885⟩,⟨(R u68 Z1853 68),(R Z5473 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),(R Z6626 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4109 u124 124),(R (R Z7851 u64 64) u110 110),(R Z277 u86 86)⟩,⟨Z1098,Z5034,Z1098,Z1098⟩,⟨Z2024,Z5681,Z2024,Z2024⟩,⟨(R u121 Z2937 121),Z6934,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4290,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1349,(R Z5163 u86 86),Z1349,Z1349⟩,⟨Z2232,Z6054,Z2232,Z2232⟩,⟨Z3254,Z7200,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z680 78),Z4510,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z5313 u91 91),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6338 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,Z7448,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3858,(R Z7717 u64 64),(R u4 Z147 4)⟩,⟨Z942,Z4944,Z942,Z942⟩,⟨(R u117 Z1909 117),(R Z5501 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),(R Z6688 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R Z4142 u86 86),Z328,Z328⟩,⟨(R Z1177 u95 95),(R (R Z5070 u86 86) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u120 Z2062 120),(R Z5740 u124 124),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2977 121),Z6982,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4324 u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5199,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2266 u42 42),Z6118,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3337,Z7272,Z3337,Z3337⟩⟩,⟨⟨Z706,Z4551,Z706,Z706⟩,⟨Z1706,Z5355,Z1706,Z1706⟩,⟨Z2613,Z6402,Z2613,Z2613⟩,⟨Z3632,Z7490,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3880,(R Z7755 u110 110),(R u68 Z168 68)⟩,⟨(R u4 Z987 4),Z4967,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1949,(R Z5539 u124 124),Z1949,Z1949⟩,⟨(R u120 Z2891 120),(R Z6789 u110 110),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4197,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1245 57),(R (R Z5093 u86 86) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2126 121),Z5830,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),(R (R Z7033 u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4362 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,Z5224,Z1505,Z1505⟩,⟨(R Z2345 u110 110),Z6186,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3384,(R Z7304 u47 47),Z3384,Z3384⟩⟩,⟨⟨Z744,(R Z4640 u124 124),Z744,Z744⟩,⟨Z1771,Z5403,Z1771,Z1771⟩,⟨Z2670,(R Z6482 u47 47),Z2670,Z2670⟩,⟨Z3716,(R Z7577 u64 64),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34665 ok34665)
