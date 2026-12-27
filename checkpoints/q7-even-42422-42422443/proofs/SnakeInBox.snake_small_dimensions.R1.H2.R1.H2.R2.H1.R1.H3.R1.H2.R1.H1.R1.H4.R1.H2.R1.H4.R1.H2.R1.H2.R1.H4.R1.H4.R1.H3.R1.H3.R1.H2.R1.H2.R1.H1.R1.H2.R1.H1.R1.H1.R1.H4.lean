import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25707 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026932874287022156) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 8456405038) (lf 30239321546787) (lf 30239321546787)) (node (lf 12544308436063486623812) (lf 1153018271025725452) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3277079) (lf 999906882033008708) (lf 3277079) (lf 3277079))) (node (node (lf 1646761) (lf 112160789856300) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 981896874993221686) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 6789122476433113088020) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 8560289168072744091736) (lf 3260743) (lf 3260743))) (node (node (lf 12147925139) (lf 123155906297942) (lf 12147925139) (lf 12147925139)) (node (lf 12819316894) (lf 9298185936127558189114) (lf 12819316894) (lf 12819316894)) (node (lf 1941707) (lf 990896381961420826) (lf 1941707) (lf 1941707)) (lf 3219847)) (node (node (lf 14832607373) (lf 123151745450028) (lf 14832607373) (lf 14832607373)) (node (lf 15638143177) (lf 138546921832532) (lf 15638143177) (lf 15638143177)) (node (lf 17248755897) (lf 6789194543922755797030) (lf 17248755897) (lf 17248755897)) (lf 119855827861550))) (node (node (node (lf 1204363) (lf 9060728910) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 98961684086836) (lf 7046766631) (lf 7046766631)) (node (lf 53332287332425) (lf 7674512145478718750734) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 1153029269497610302) (lf 3227941) (lf 3227941))) (node (node (lf 42334217674763) (lf 123155906297902) (lf 42334217674763) (lf 42334217674763)) (node (lf 103915996881045) (lf 6845808694) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709890961617) (lf 8191291198819703324692) (lf 123709890961617) (lf 123709890961617)) (lf 3424599)) (node (node (lf 5972893719) (lf 98959536537644) (lf 5972893719) (lf 5972893719)) (node (lf 111063963566275) (lf 112157031841868) (lf 111063963566275) (lf 111063963566275)) (node (lf 16980484325) (lf 990888685782564896) (lf 16980484325) (lf 16980484325)) (lf 9060384773)) (node (node (lf 87421577519247) (lf 1135030259721961516) (lf 87421577519247) (lf 87421577519247)) (node (lf 59928820162629) (lf 1026940570264436826) (lf 59928820162629) (lf 59928820162629)) (node (lf 140754468700348) (lf 1153025969352065062) (lf 140754468700348) (lf 140754468700348)) (lf 1008905279020367877))) (node (node (node (lf 1105927) (lf 9060532310) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 918833286875807796) (lf 15637881001) (lf 15637881001)) (node (lf 122060556427418) (lf 8191102044336818536462) (lf 122060556427418) (lf 122060556427418)) (node (lf 3391797) (lf 990900782826569796) (lf 3391797) (lf 3391797))) (node (node (lf 3288473615) (lf 10604232758) (lf 3288473615) (lf 3288473615)) (node (lf 3825655849) (lf 918836584202731578) (lf 3825655849) (lf 3825655849)) (node (lf 57731139018789) (lf 7969822184643240591382) (lf 57731139018789) (lf 57731139018789)) (lf 3408225)) (node (node (lf 1269787) (lf 102258474139692) (lf 1269787) (lf 1269787)) (node (lf 1026932878448541828) (lf 8456405070) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709681) (lf 990896382364074016) (lf 15906709681) (lf 15906709681)) (lf 138549069406332)) (node (node (lf 6509830169) (lf 119852807667758) (lf 6509830169) (lf 6509830169)) (node (lf 8707854107422429315212) (lf 103364160151574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3260675) (lf 990896383437815856) (lf 3260675) (lf 3260675)) (lf 119855827861558))) (node (node (node (lf 598057) (lf 123154363039840) (lf 598057) (lf 598057)) (node (lf 11068532859376786292748) (lf 981883683269722164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53332690034767) (lf 7674728318260832927758) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522875) (lf 1153040265150922822) (lf 3522875) (lf 3522875))) (node (node (lf 14027071633) (lf 112160790265932) (lf 14027071633) (lf 14027071633)) (node (lf 12685107381) (lf 102261427175482) (lf 12685107381) (lf 12685107381)) (node (lf 15638241481) (lf 1153040261929697302) (lf 15638241481) (lf 15638241481)) (lf 3359083)) (node (node (lf 14832378011) (lf 112155421147180) (lf 14832378011) (lf 14832378011)) (node (lf 7047028807) (lf 138546921832526) (lf 7047028807) (lf 7047028807)) (node (lf 679987) (lf 1153012775078117412) (lf 679987) (lf 679987)) (lf 8926314540)) (node (node (lf 93469629776035) (lf 112155958018094) (lf 93469629776035) (lf 93469629776035)) (node (lf 12396644407632502259728) (lf 127555966140515) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3326221) (lf 891816092660973624) (lf 3326221) (lf 3326221)) (lf 102263641784378)))) (node (node (node (node (lf 286731) (lf 112159112544332) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 8456421422) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232775721031) (lf 7969849200743446724620) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 120960239239248) (lf 3195163) (lf 3195163))) (node (node (lf 1812045835) (lf 119857371365420) (lf 1812045835) (lf 1812045835)) (node (lf 3691405347) (lf 5772001334) (lf 3691405347) (lf 3691405347)) (node (lf 53332287299617) (lf 7231862348601457147924) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490125) (lf 140753059414120) (lf 3490125) (lf 3490125))) (node (node (lf 10256632912558071889926) (lf 1008926173902405722) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228325409) (lf 1135009369135480890) (lf 4228325409) (lf 4228325409)) (node (lf 1663147) (lf 7969885237237047148570) (lf 1663147) (lf 1663147)) (lf 3441021)) (node (node (lf 990895282853200012) (lf 8456405036) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 6107553867) (lf 1026943867054456918) (lf 6107553867) (lf 6107553867)) (node (lf 1040507) (lf 1153018272770555942) (lf 1040507) (lf 1040507)) (lf 8926314542))) (node (node (node (lf 1597587) (lf 125351037140997) (lf 1597587) (lf 1597587)) (node (lf 3825606697) (lf 1135006070465806388) (lf 3825606697) (lf 3825606697)) (node (lf 12691792317210304249880) (lf 7305586271203111387150) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227943) (lf 990906279982137406) (lf 3227943) (lf 3227943))) (node (node (lf 918813498284261508) (lf 98966650339380) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101167217803412) (lf 1135026961187029046) (lf 101167217803412) (lf 101167217803412)) (node (lf 123709622460577) (lf 140752253517844) (lf 123709622460577) (lf 123709622460577)) (lf 3211609)) (node (node (lf 3825475609) (lf 5234868268) (lf 3825475609) (lf 3825475609)) (node (lf 46734412161093) (lf 981896877409255500) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523735143) (lf 7305739403486046912544) (lf 8523735143) (lf 8523735143)) (lf 10604306478)) (node (node (lf 122606218076303) (lf 138546787434540) (lf 122606218076303) (lf 122606218076303)) (node (lf 12248998395249496195084) (lf 1026943867188707424) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1720444884832075838) (lf 140752253665318) (lf 1720444884832075838) (lf 1720444884832075838)) (lf 98962892029957))) (node (node (node (lf 581639) (lf 9060728918) (lf 581639) (lf 581639)) (node (lf 3959791659) (lf 1135006070466002996) (lf 3959791659) (lf 3959791659)) (node (lf 123709890977997) (lf 1153018271159943182) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522869) (lf 990906280384790596) (lf 3522869) (lf 3522869))) (node (node (lf 5435957261) (lf 1008908581716361274) (lf 5435957261) (lf 5435957261)) (node (lf 101716906541208) (lf 918836585410691130) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108474179749) (lf 999902481436360726) (lf 128108474179749) (lf 128108474179749)) (lf 3424613)) (node (node (lf 1270064576834265098) (lf 5771804716) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 98530627489893313900199942) (lf 6845808718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248690353) (lf 990899680899006496) (lf 17248690353) (lf 17248690353)) (lf 98964972404780)) (node (node (lf 10805829777) (lf 8456159278) (lf 10805829777) (lf 10805829777)) (node (lf 61029271347279) (lf 103365233893414) (lf 61029271347279) (lf 61029271347279)) (node (lf 3547567) (lf 990899681972748336) (lf 3547567) (lf 3547567)) (lf 9060532278))) (node (node (node (lf 1253511) (lf 125353252077668) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 1026919679543509044) (lf 34637904994319) (lf 34637904994319)) (node (lf 69825498701903) (lf 1153030365788028942) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522881) (lf 1153043563685855302) (lf 3522881) (lf 3522881))) (node (node (lf 1812111379) (lf 123155906297934) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 1008908577555529786) (lf 1564735) (lf 1564735)) (node (lf 909421) (lf 8560289131788860375062) (lf 909421) (lf 909421)) (lf 3539307)) (node (node (lf 12684845197) (lf 1008918473160097836) (lf 12684845197) (lf 12684845197)) (node (lf 5973352521) (lf 1026940568519524436) (lf 5973352521) (lf 5973352521)) (node (lf 8389566517) (lf 990893084097576996) (lf 8389566517) (lf 8389566517)) (lf 8926511148)) (node (node (lf 55528894341157) (lf 112158642372654) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432081) (lf 6493893502061884063756) (lf 14027432081) (lf 14027432081)) (node (lf 3260687) (lf 140750106329144) (lf 3260687) (lf 3260687)) (lf 1026922978548154426)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401230) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92370185240710) (lf 1026943867054456878) (lf 92370185240710) (lf 92370185240710)) (node (lf 52232641372183) (lf 1153029266142167052) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 999917877149286488) (lf 3178785) (lf 3178785))) (node (node (lf 5033385995) (lf 138549069316140) (lf 5033385995) (lf 5033385995)) (node (lf 29140480991253) (lf 8456355894) (lf 29140480991253) (lf 29140480991253)) (node (lf 12986944728738332016672) (lf 855787293226024980) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211601)) (node (node (lf 711652314142883974) (lf 119857371660378) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926021652512) (lf 981896874993287244) (lf 175926021652512) (lf 175926021652512)) (node (lf 7315693645) (lf 1153035864151556122) (lf 7315693645) (lf 7315693645)) (lf 3359103)) (node (node (lf 105014166282395) (lf 138546787303468) (lf 105014166282395) (lf 105014166282395)) (node (lf 14698520779) (lf 125352782102614) (lf 14698520779) (lf 14698520779)) (node (lf 1711436586065756268) (lf 1153022670817132582) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 138546786975751))) (node (node (node (lf 106501) (lf 9060532308) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 8264979113515059462196) (lf 11879653543) (lf 11879653543)) (node (lf 1794139) (lf 6493974567954688507918) (lf 1794139) (lf 1794139)) (node (lf 3440941) (lf 8191327250706466537534) (lf 3440941) (lf 3440941))) (node (node (lf 9961593105863934074886) (lf 1008905283181477940) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34638441930775) (lf 123153758814262) (lf 34638441930775) (lf 34638441930775)) (node (lf 9445746397716005126304) (lf 990879889018322966) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359067)) (node (node (lf 10805780631) (lf 125351036829740) (lf 10805780631) (lf 10805780631)) (node (lf 97926681079912863791333380) (lf 9298185946023162839116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735087) (lf 1153022670414479392) (lf 8523735087) (lf 8523735087)) (lf 112160790339660)) (node (node (lf 122608365592727) (lf 98961684070446) (lf 122608365592727) (lf 122608365592727)) (node (lf 114912724082829) (lf 1135030259856408672) (lf 114912724082829) (lf 114912724082829)) (node (lf 2105597) (lf 8560118009296671146032) (lf 2105597) (lf 2105597)) (lf 98964502642693))) (node (node (node (lf 1630343) (lf 119853613268997) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 1026919677798547508) (lf 12550758563) (lf 12550758563)) (node (lf 16980353243) (lf 972880883135217678) (lf 16980353243) (lf 16980353243)) (node (lf 3178809) (lf 999920076709412932) (lf 3178809) (lf 3178809))) (node (node (lf 9731956877) (lf 112160789872716) (lf 9731956877) (lf 9731956877)) (node (lf 11585104751532957909018) (lf 981886979388588090) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731273252903) (lf 990899680227917846) (lf 57731273252903) (lf 57731273252903)) (lf 3408231)) (node (node (lf 14698111115) (lf 138546787041324) (lf 14698111115) (lf 14698111115)) (node (lf 109964519030918) (lf 1135026961187029070) (lf 109964519030918) (lf 109964519030918)) (node (lf 1153052362329948336) (lf 1153035864554209312) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 9060335660)) (node (node (lf 1008894837821472912) (lf 102260353220654) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100949364644900102929465414) (lf 103366441852984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 3227913) (lf 1153030368069730352) (lf 3227913) (lf 3227913)) (lf 8926511158))) (node (node (node (lf 1253509) (lf 138547525812326) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 102259816349750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 69825364418639) (lf 1153040261392826382) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195205) (lf 999920077514719312) (lf 3195205) (lf 3195205))) (node (node (lf 10403111059) (lf 10604232782) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 8265123232001670463546) (lf 4228309039) (lf 4228309039)) (node (lf 909411) (lf 846773497304055834) (lf 909411) (lf 909411)) (lf 3391859)) (node (node (lf 12684894357) (lf 5772001324) (lf 12684894357) (lf 12684894357)) (node (lf 14027399367) (lf 1026943867054456916) (lf 14027399367) (lf 14027399367)) (node (lf 2105577) (lf 1153025969217847332) (lf 2105577) (lf 2105577)) (lf 8925921326)) (node (node (lf 125905424130211) (lf 125351037091886) (lf 125905424130211) (lf 125905424130211)) (node (lf 5839167571) (lf 990874390789013516) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 1153035866164822072) (lf 3195157) (lf 3195157)) (lf 102263642112058)))) (node (node (node (node (lf 1138823) (lf 125353386082382) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1135032458745249838) (lf 1384489) (lf 1384489)) (node (lf 53332287348821) (lf 990910674673270796) (lf 53332287348821) (lf 53332287348821)) (node (lf 3359011) (lf 1044957171957956702) (lf 3359011) (lf 3359011))) (node (node (lf 10403045515) (lf 10603839534) (lf 10403045515) (lf 10403045515)) (node (lf 11363716796102272647188) (lf 125351037141046) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123710025179345) (lf 990896381558767636) (lf 123710025179345) (lf 123710025179345)) (lf 3375445)) (node (node (lf 1253401) (lf 123155906543712) (lf 1253401) (lf 1253401)) (node (lf 97322144410151951708749891) (lf 1135019264605585484) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7315497005) (lf 1153043560733065242) (lf 7315497005) (lf 7315497005)) (lf 3473791)) (node (node (lf 122606352326807) (lf 1135026961187029036) (lf 122606352326807) (lf 122606352326807)) (node (lf 1679437) (lf 9298167939321234718810) (lf 1679437) (lf 1679437)) (node (lf 1711436586065756268) (lf 1044938478783889446) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 98965106638900))) (node (node (node (lf 1155205) (lf 119852807929861) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 918833285667848244) (lf 12416524453) (lf 12416524453)) (node (lf 12765696388194831515674) (lf 7674584203072756809742) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3440943) (lf 8560289153779092930622) (lf 3440943) (lf 3440943))) (node (node (lf 86871016292486) (lf 10603905078) (lf 86871016292486) (lf 86871016292486)) (node (lf 11437260579666835947542) (lf 138546787434550) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 843875) (lf 846773497035620374) (lf 843875) (lf 843875)) (lf 3490139)) (node (node (lf 14563877013) (lf 98961818288172) (lf 14563877013) (lf 14563877013)) (node (lf 125907840311491) (lf 119852807913550) (lf 125907840311491) (lf 125907840311491)) (node (lf 17248936145) (lf 999902482107449376) (lf 17248936145) (lf 17248936145)) (lf 119857371734106)) (node (node (lf 8191210140627843104918) (lf 102258474139694) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 121509793800333) (lf 138546921832550) (lf 121509793800333) (lf 121509793800333)) (node (lf 3162371) (lf 999902483181191216) (lf 3162371) (lf 3162371)) (lf 102263641554998))) (node (node (node (lf 335889) (lf 123154362843232) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1135006070466068532) (lf 26941055082509) (lf 26941055082509)) (node (lf 16980353229) (lf 990896381156114446) (lf 16980353229) (lf 16980353229)) (node (lf 3391803) (lf 8191291226307494019142) (lf 3391803) (lf 3391803))) (node (node (lf 10805715085) (lf 1008918477321011276) (lf 10805715085) (lf 10805715085)) (node (lf 104466222637210) (lf 102263037739066) (lf 104466222637210) (lf 104466222637210)) (node (lf 13282128667113555558440) (lf 1153030366324899862) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211625)) (node (node (lf 120409073901723) (lf 981886979388424236) (lf 120409073901723) (lf 120409073901723)) (node (lf 1646665) (lf 1135032458745249870) (lf 1646665) (lf 1646665)) (node (lf 958547) (lf 140752253616160) (lf 958547) (lf 958547)) (lf 119855827861548)) (node (node (lf 3422871587) (lf 1135009369000722478) (lf 3422871587) (lf 3422871587)) (node (lf 53331750412361) (lf 114361826566224) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178765) (lf 140752253747248) (lf 3178765) (lf 3178765)) (lf 102263641718842))) (node (node (node (lf 1384593) (lf 138546921832455) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 102263037575222) (lf 3288719405) (lf 3288719405)) (node (lf 123160269373598) (lf 1153049057485979662) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342661) (lf 1153049061915164752) (lf 3342661) (lf 3342661))) (node (node (lf 10182836929063844724740) (lf 125354929586260) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216705591) (lf 8412724206189379584058) (lf 69823216705591) (lf 69823216705591)) (node (lf 811051) (lf 120958896783386) (lf 811051) (lf 811051)) (lf 3539315)) (node (node (lf 14832607393) (lf 138546787237932) (lf 14832607393) (lf 14832607393)) (node (lf 14564270277) (lf 1135032458745249876) (lf 14564270277) (lf 14564270277)) (node (lf 1908921) (lf 999920074561929252) (lf 1908921) (lf 1908921)) (lf 112159112134702)) (node (node (lf 1026913085091496068) (lf 5772050478) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 46734814781461) (lf 1153009474932572172) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326229) (lf 1153043562746331192) (lf 3326229) (lf 3326229)) (lf 112159246417996))))) (node (node (node (node (node (lf 90119) (lf 112159246565452) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 119852807929902) (lf 30239724216359) (lf 30239724216359)) (node (lf 12544308436063486623764) (lf 846777894411108364) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293463) (lf 140750643232836) (lf 3293463) (lf 3293463))) (node (node (lf 7379454317793767374980) (lf 10603839532) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187619) (lf 1026932871938015286) (lf 3557187619) (lf 3557187619)) (node (lf 53332690018385) (lf 7969714097152671875092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342663) (lf 1153043564893814872) (lf 3342663) (lf 3342663))) (node (node (lf 12147957909) (lf 125354929586262) (lf 12147957909) (lf 12147957909)) (node (lf 12819316894) (lf 1026922978078392378) (lf 12819316894) (lf 12819316894)) (node (lf 1941675) (lf 1153025968546758682) (lf 1941675) (lf 1941675)) (lf 3375485)) (node (node (lf 846764701211852940) (lf 125351037141036) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1663051) (lf 1008926169741606998) (lf 1663051) (lf 1663051)) (node (lf 15638143161) (lf 990888686185218086) (lf 15638143161) (lf 15638143161)) (lf 123154362794030))) (node (node (node (lf 1335435) (lf 9060401236) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 98961818304564) (lf 3288670245) (lf 3288670245)) (node (lf 103971162662587912732344344) (lf 8191020979543525720078) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3309861) (lf 990900782423916606) (lf 3309861) (lf 3309861))) (node (node (lf 9887652990688889487364) (lf 125354929586222) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846777897163456660) (lf 138546787303478) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123709890961569) (lf 1153035863748902932) (lf 123709890961569) (lf 123709890961569)) (lf 3473751)) (node (node (lf 2214797333) (lf 3624255532) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 1135019264605601868) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 8191147090228696973344) (lf 15906676941) (lf 15906676941)) (lf 9060401157)) (node (node (lf 105014032031895) (lf 123153758814252) (lf 105014032031895) (lf 105014032031895)) (node (lf 44535388872717) (lf 1135026961187127386) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153060608667254972) (lf 990900780813303846) (lf 1153060608667254972) (lf 1153060608667254972)) (lf 1008905279020367879))) (node (node (node (lf 122887) (lf 138546787303429) (lf 122887) (lf 122887)) (node (lf 1400875) (lf 9298077846437966217268) (lf 1400875) (lf 1400875)) (node (lf 999920078253801626) (lf 1153012773601722382) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424565) (lf 8191246189211708604484) (lf 3424565) (lf 3424565))) (node (node (lf 5435957263) (lf 102265185271866) (lf 5435957263) (lf 5435957263)) (node (lf 11511025036863824265240) (lf 918836584336949306) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 107598678076773038304280644) (lf 855787293360242710) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145)) (node (node (lf 1270046982567772170) (lf 112155286749228) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1026932878649892996) (lf 119852807929934) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17248919761) (lf 8191210140623480274976) (lf 17248919761) (lf 17248919761)) (lf 10604290174)) (node (node (lf 6509830161) (lf 123151745204270) (lf 6509830161) (lf 6509830161)) (node (lf 8707854109071898083468) (lf 103364428587034) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3416479) (lf 8191210149419573297200) (lf 3416479) (lf 3416479)) (lf 123154362794038))) (node (node (node (lf 79791760605869320014184452) (lf 125353386098788) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 8412724202890844700724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 69825498701915) (lf 8191237152325639897102) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 999920076843630662) (lf 3350935) (lf 3350935))) (node (node (lf 14027202705) (lf 10603888718) (lf 14027202705) (lf 14027202705)) (node (lf 16980091067) (lf 1135009369000935482) (lf 16980091067) (lf 16980091067)) (node (lf 15638241481) (lf 999920073622405142) (lf 15638241481) (lf 15638241481)) (lf 3391851)) (node (node (lf 10403094669) (lf 112155823800364) (lf 10403094669) (lf 10403094669)) (node (lf 5436416069) (lf 138546787303508) (lf 5436416069) (lf 5436416069)) (node (lf 13651140117477859147826) (lf 990888686051000356) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 9060532268)) (node (node (lf 1351717) (lf 981896874993221678) (lf 1351717) (lf 1351717)) (node (lf 12396644407632368042000) (lf 17181409379) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3162383) (lf 972880885953790008) (lf 3162383) (lf 3162383)) (lf 981886982408585274)))) (node (node (node (node (lf 548875) (lf 112158642372615) (lf 548875) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1008926169741606958) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232775720983) (lf 990896381021896716) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 999913479102775376) (lf 3244315) (lf 3244315))) (node (node (lf 2885787659) (lf 123155906297900) (lf 2885787659) (lf 2885787659)) (node (lf 3691405331) (lf 119852807864374) (lf 3691405331) (lf 3691405331)) (node (lf 1585320401457315920) (lf 8191102047635353419796) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359055) (lf 1153049062854688862) (lf 3359055) (lf 3359055))) (node (node (lf 10256777027746147745798) (lf 1026940572411920474) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228259873) (lf 1135019264605536332) (lf 4228259873) (lf 4228259873)) (node (lf 130857723052202) (lf 990900780007997466) (lf 130857723052202) (lf 130857723052202)) (lf 3473789)) (node (node (lf 990895282450497676) (lf 119852807929900) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 6107521091) (lf 1135030259721961558) (lf 6107521091) (lf 6107521091)) (node (lf 1007707) (lf 846777896155938854) (lf 1007707) (lf 1007707)) (lf 9060532270))) (node (node (node (lf 1597603) (lf 125353251864660) (lf 1597603) (lf 1597603)) (node (lf 7046832169) (lf 98964502659124) (lf 7046832169) (lf 7046832169)) (node (lf 15101272265) (lf 8191029986742780477454) (lf 15101272265) (lf 15101272265)) (node (lf 3260711) (lf 8191291221909447508030) (lf 3260711) (lf 3260711))) (node (node (lf 1171471) (lf 98966650388532) (lf 1171471) (lf 1171471)) (node (lf 103366241058964) (lf 119855223881782) (lf 103366241058964) (lf 103366241058964)) (node (lf 141302345375905) (lf 6789122477532624715798) (lf 141302345375905) (lf 141302345375905)) (lf 3227993)) (node (node (lf 5972959257) (lf 5771739180) (lf 5972959257) (lf 5972959257)) (node (lf 55531042054213) (lf 8412724216084984234060) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927759) (lf 7674674284960909033504) (lf 7449927759) (lf 7449927759)) (lf 102265185689658)) (node (node (lf 122608365592731) (lf 8456552492) (lf 122608365592731) (lf 122608365592731)) (node (lf 12249124497688531386380) (lf 1026943868799320160) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1720444884831944766) (lf 1153043561538371622) (lf 1720444884831944766) (lf 1720444884831944766)) (lf 98962892029959))) (node (node (node (lf 1171591) (lf 1008926172358901850) (lf 1171591) (lf 1171591)) (node (lf 3959808043) (lf 98964502855732) (lf 3959808043) (lf 3959808043)) (node (lf 15101305051) (lf 7674674275065304383502) (lf 15101305051) (lf 15101305051)) (node (lf 3408183) (lf 8191291225207982391364) (lf 3408183) (lf 3408183))) (node (node (lf 3288604689) (lf 1026922980225876026) (lf 3288604689) (lf 3288604689)) (node (lf 1531963) (lf 9298077849736501100602) (lf 1531963) (lf 1531963)) (node (lf 129757943210180) (lf 140750106050582) (lf 129757943210180) (lf 129757943210180)) (lf 3457381)) (node (node (lf 12550660251) (lf 119852807667756) (lf 12550660251) (lf 12550660251)) (node (lf 98531217785703672605851654) (lf 138546787303502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153052362330144976) (lf 1153029267484344352) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 102263507337260)) (node (node (lf 15100813471) (lf 918836583665713198) (lf 15100813471) (lf 15100813471)) (node (lf 52232238784527) (lf 103365904982064) (lf 52232238784527) (lf 52232238784527)) (node (lf 3383707) (lf 1153029268558086192) (lf 3383707) (lf 3383707)) (lf 138546787041285))) (node (node (node (lf 1384583) (lf 125353386295396) (lf 1384583) (lf 1384583)) (node (lf 25841409253391) (lf 1135006070466199604) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232909938767) (lf 990906276760911886) (lf 52232909938767) (lf 52232909938767)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567))) (node (node (lf 1812127763) (lf 125354929586254) (lf 1812127763) (lf 1812127763)) (node (lf 4228341815) (lf 102261427191866) (lf 4228341815) (lf 4228341815)) (node (lf 893027) (lf 1153043560464629782) (lf 893027) (lf 893027)) (lf 3285391)) (node (node (lf 14832328845) (lf 1026932871938015276) (lf 14832328845) (lf 14832328845)) (node (lf 7047094345) (lf 119853613269076) (lf 7047094345) (lf 7047094345)) (node (lf 7852564565) (lf 855787294299766820) (lf 7852564565) (lf 7852564565)) (lf 8456077319)) (node (node (lf 88253503491431971867082756) (lf 5772001326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15101206729) (lf 846754804666581004) (lf 15101206729) (lf 15101206729)) (node (lf 3293455) (lf 7969849224932702535736) (lf 3293455) (lf 3293455)) (lf 1135009369605242938)))) (node (node (node (node (lf 1138821) (lf 119855827861582) (lf 1138821) (lf 1138821)) (node (lf 92370185240710) (lf 123152148201518) (lf 92370185240710) (lf 92370185240710)) (node (lf 12617996333166656897094) (lf 7969885229540465754124) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211553) (lf 140751985410136) (lf 3211553) (lf 3211553))) (node (node (lf 9597722763) (lf 10604232748) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 5772050486) (lf 31339638464533) (lf 31339638464533)) (node (lf 123710025212121) (lf 999902481302142996) (lf 123710025212121) (lf 123710025212121)) (lf 3244369)) (node (node (lf 83573018345606) (lf 1026943870946803808) (lf 83573018345606) (lf 83573018345606)) (node (lf 175926021586976) (lf 1008918473160163404) (lf 175926021586976) (lf 175926021586976)) (node (lf 7315693613) (lf 1153040262198132762) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 122606352326811) (lf 8456421420) (lf 122606352326811) (lf 122606352326811)) (node (lf 14698504387) (lf 138546787434582) (lf 14698504387) (lf 14698504387)) (node (lf 1711436586065756268) (lf 855787294433984550) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 138547525812270))) (node (node (node (lf 172037) (lf 138547525812308) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 837768493582991412) (lf 12416524455) (lf 12416524455)) (node (lf 12765696389844703002698) (lf 6789122473134578204686) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457325) (lf 1153040264614051902) (lf 3457325) (lf 3457325))) (node (node (lf 711647915559436422) (lf 98966650732596) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772698647) (lf 125351171489846) (lf 31339772698647) (lf 31339772698647)) (node (lf 9445746397715736690848) (lf 846767999477399574) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391835)) (node (node (lf 12416393367) (lf 138546786975788) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115941660810297348) (lf 1026932873683042380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449731119) (lf 936852087324147744) (lf 7449731119) (lf 7449731119)) (lf 10604306510)) (node (node (lf 122608365592719) (lf 98962892029998) (lf 122608365592719) (lf 122608365592719)) (node (lf 121510062301381) (lf 1135032458745266276) (lf 121510062301381) (lf 121510062301381)) (node (lf 17249050849) (lf 1153022671488221232) (lf 17249050849) (lf 17249050849)) (lf 98964973010996))) (node (node (node (lf 204807) (lf 119855827959898) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 98964502904884) (lf 12550758539) (lf 12550758539)) (node (lf 139103322218701) (lf 120958896685070) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277113) (lf 1044956072983199812) (lf 3277113) (lf 3277113))) (node (node (lf 10805715087) (lf 112160789921868) (lf 10805715087) (lf 10805715087)) (node (lf 11585104751532957843482) (lf 1008908577555464250) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 13208364209916567371846) (lf 7969885235038023893014) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3424615)) (node (node (lf 14698373275) (lf 8456159276) (lf 14698373275) (lf 14698373275)) (node (lf 109964519030918) (lf 119855223881806) (lf 109964519030918) (lf 109964519030918)) (node (lf 1153052362061512880) (lf 990910676015448096) (lf 1153052362061512880) (lf 1153052362061512880)) (lf 8926167084)) (node (node (lf 2617548835) (lf 981886979388424238) (lf 2617548835) (lf 2617548835)) (node (lf 100949364644900102929465358) (lf 104466221916222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 3260681) (lf 1153035865627951152) (lf 3260681) (lf 3260681)) (lf 9060728886))) (node (node (node (lf 1384581) (lf 9060728934) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 981886979388424246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123710025195679) (lf 999920073085534222) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227973) (lf 1044956073788506192) (lf 3227973) (lf 3227973))) (node (node (lf 1220629) (lf 10603905108) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 8412697184591615311930) (lf 8523341879) (lf 8523341879)) (node (lf 909387) (lf 1153018271965249562) (lf 909387) (lf 909387)) (lf 3424627)) (node (node (lf 14832378005) (lf 119852807864364) (lf 14832378005) (lf 14832378005)) (node (lf 14564270279) (lf 123152148201556) (lf 14564270279) (lf 14564270279)) (node (lf 2105561) (lf 1153029267752779812) (lf 2105561) (lf 2105561)) (lf 9060139054)) (node (node (lf 125906229436579) (lf 6845743150) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107603027) (lf 6493974566855176880140) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 1153040264211398712) (lf 3227925) (lf 3227925)) (lf 112159246368844)))) (node (node (node (node (lf 1204359) (lf 9060532302) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 125352782102574) (lf 2751782949) (lf 2751782949)) (node (lf 48934106603593) (lf 1153040261258608652) (lf 48934106603593) (lf 48934106603593)) (node (lf 3506467) (lf 140752388063326) (lf 3506467) (lf 3506467))) (node (node (lf 11476787339) (lf 10603888686) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 138546787287094) (lf 103916265447589) (lf 103916265447589)) (node (lf 123710025179297) (lf 1153025968144105492) (lf 123710025179297) (lf 123710025179297)) (lf 3424597)) (node (node (lf 1677910037) (lf 125354929799268) (lf 1677910037) (lf 1677910037)) (node (lf 13356277955) (lf 112158642438220) (lf 13356277955) (lf 13356277955)) (node (lf 1941733) (lf 990882088712699936) (lf 1941733) (lf 1941733)) (lf 3506559)) (node (node (lf 105014166282383) (lf 119855223881772) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535388921925) (lf 1008926171754922074) (lf 44535388921925) (lf 44535388921925)) (node (lf 208915598835820) (lf 140750106181670) (lf 208915598835820) (lf 208915598835820)) (lf 98964972666932))) (node (node (node (lf 1220741) (lf 119855827861590) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 918833285802065972) (lf 15637749925) (lf 15637749925)) (node (lf 122610379350219) (lf 1153011674090078222) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457327) (lf 1153043563148984382) (lf 3457327) (lf 3457327))) (node (node (lf 1187857) (lf 119857371365430) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 8456552502) (lf 1515577) (lf 1515577)) (node (lf 811075) (lf 990888685111476246) (lf 811075) (lf 811075)) (lf 3539291)) (node (node (lf 12416458905) (lf 1008905279020367916) (lf 12416458905) (lf 12416458905)) (node (lf 125907840344261) (lf 123151745450062) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248936113) (lf 1044938478381236256) (lf 17248936113) (lf 17248936113)) (lf 123155906617440)) (node (node (lf 8191210140627843104910) (lf 112155286749230) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8707854109071898132676) (lf 103363489062924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3187075) (lf 1044938479454978096) (lf 3187075) (lf 3187075)) (lf 112159246352438))) (node (node (node (lf 598033) (lf 1135030260460388448) (lf 598033) (lf 598033)) (node (lf 59926403915789) (lf 98964502921268) (lf 59926403915789) (lf 59926403915789)) (node (lf 1135030266232520908) (lf 8191210130727875624974) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3440955) (lf 1153035867104346182) (lf 3440955) (lf 3440955))) (node (node (lf 11879456909) (lf 1026932875830526028) (lf 11879456909) (lf 11879456909)) (node (lf 855787295844155546) (lf 102260353433658) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1621353597059530792) (lf 990906277297782806) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3228009)) (node (node (lf 10805797013) (lf 1008908577555300396) (lf 10805797013) (lf 10805797013)) (node (lf 4899528773) (lf 125352782102606) (lf 4899528773) (lf 4899528773)) (node (lf 958515) (lf 1153043561135718432) (lf 958515) (lf 958515)) (lf 123151745122309)) (node (node (lf 87650737709102135901454371) (lf 102263037575214) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 53331750412305) (lf 118759873077336) (lf 53331750412305) (lf 53331750412305)) (node (lf 3195149) (lf 1153043562209460272) (lf 3195149) (lf 3195149)) (lf 102263507550266))) (node (node (node (lf 1646737) (lf 138547525828732) (lf 1646737) (lf 1646737)) (node (lf 11215841098488869093392) (lf 112155421147190) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123160269373598) (lf 5903633724897170210836) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162439) (lf 999920078051590232) (lf 3162439) (lf 3162439))) (node (node (lf 10182981044251920580612) (lf 138549069316180) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705583) (lf 1008908577958264890) (lf 69823216705583) (lf 69823216705583)) (node (lf 614443) (lf 999902481704796186) (lf 614443) (lf 614443)) (lf 3252619)) (node (node (lf 12684796045) (lf 8456355884) (lf 12684796045) (lf 12684796045)) (node (lf 15638012101) (lf 125352782102612) (lf 15638012101) (lf 15638012101)) (node (lf 1777849) (lf 1044956070835716132) (lf 1777849) (lf 1777849)) (lf 9060335662)) (node (node (lf 8412526037914533249156) (lf 119852807913518) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 64327403610181) (lf 8191102043237306908684) (lf 64327403610181) (lf 64327403610181)) (node (lf 3162391) (lf 120959031279678) (lf 3162391) (lf 3162391)) (lf 981896878013235276))))) (node (node (node (node (node (lf 548871) (lf 1135019265344110668) (lf 548871) (lf 548871)) (node (lf 56628003282983) (lf 123151745466414) (lf 56628003282983) (lf 56628003282983)) (node (lf 12544308434414017740820) (lf 999902480765272076) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326231) (lf 140750777450566) (lf 3326231) (lf 3326231))) (node (node (lf 1138699) (lf 10603888684) (lf 1138699) (lf 1138699)) (node (lf 3557187603) (lf 1135019264605519926) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018337) (lf 990879888884105236) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375437) (lf 1044957174105440350) (lf 3375437) (lf 3375437))) (node (node (lf 810731505810817156) (lf 138549069316182) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564830) (lf 1135009369001082938) (lf 1564830) (lf 1564830)) (node (lf 1958091) (lf 990899680496353306) (lf 1958091) (lf 1958091)) (lf 3391869)) (node (node (lf 990879889287708812) (lf 6845792300) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5302231115) (lf 1135026961187029078) (lf 5302231115) (lf 5302231115)) (node (lf 140753059381432) (lf 8191147093527231856678) (lf 140753059381432) (lf 140753059381432)) (lf 125353251864622))) (node (node (node (lf 1597579) (lf 119852807913477) (lf 1597579) (lf 1597579)) (node (lf 3825541157) (lf 1026919677798301748) (lf 3825541157) (lf 3825541157)) (node (lf 12691760790363645214744) (lf 1153002877996924942) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162407) (lf 1153030369009254462) (lf 3162407) (lf 3162407))) (node (node (lf 9887797105876965343236) (lf 138549069316142) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103366442524836) (lf 8456421430) (lf 103366442524836) (lf 103366442524836)) (node (lf 123709890896033) (lf 1153040261795479572) (lf 123709890896033) (lf 123709890896033)) (lf 3490135)) (node (node (lf 3825410069) (lf 102258474074156) (lf 3825410069) (lf 3825410069)) (node (lf 46734412128323) (lf 112158642454604) (lf 46734412128323) (lf 46734412128323)) (node (lf 16980484301) (lf 8560081971703559094304) (lf 16980484301) (lf 16980484301)) (lf 9060728837)) (node (node (lf 122606218076311) (lf 1135032458745249836) (lf 122606218076311) (lf 122606218076311)) (node (lf 59928820162573) (lf 119855223980122) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104060407996) (lf 1153030367398641702) (lf 139104060407996) (lf 139104060407996)) (lf 1008905281637974068))) (node (node (node (lf 188423) (lf 138547525812310) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 918833288486420532) (lf 3154485291) (lf 3154485291)) (node (lf 120960977551514) (lf 846773496498749454) (lf 120960977551514) (lf 120960977551514)) (node (lf 3473717) (lf 8560181070686570725444) (lf 3473717) (lf 3473717))) (node (node (lf 2214731789) (lf 102265185288250) (lf 2214731789) (lf 2214731789)) (node (lf 12416622761) (lf 8043699252721969889338) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280612) (lf 972880883672088598) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795)) (node (node (lf 1270064574753816586) (lf 5234933804) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 47834058006599) (lf 123151745466446) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248886993) (lf 1153025968949411872) (lf 17248886993) (lf 17248886993)) (lf 10604306558)) (node (node (lf 1297089471455625232) (lf 6845546542) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 52232238784583) (lf 103364831240224) (lf 52232238784583) (lf 52232238784583)) (node (lf 3482023) (lf 1153025970023153712) (lf 3482023) (lf 3482023)) (lf 125353251864630))) (node (node (node (lf 1106053) (lf 1135032459349426276) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 1008905281033994292) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332690001999) (lf 1153029266276384782) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375425) (lf 1044956073117417542) (lf 3375425) (lf 3375425))) (node (node (lf 1204243) (lf 10603905102) (lf 1204243) (lf 1204243)) (node (lf 16980091061) (lf 102263037788218) (lf 16980091061) (lf 16980091061)) (node (lf 1908937) (lf 1044956069896192022) (lf 1908937) (lf 1908937)) (lf 3457387)) (node (node (lf 12684845205) (lf 112155958018092) (lf 12684845205) (lf 12684845205)) (node (lf 5973286981) (lf 8456421460) (lf 5973286981) (lf 5973286981)) (node (lf 8389566565) (lf 1153018272636338212) (lf 8389566565) (lf 8389566565)) (lf 138547391594540)) (node (node (lf 24741763391523) (lf 1008918473160097838) (lf 24741763391523) (lf 24741763391523)) (node (lf 14027432137) (lf 17181409403) (lf 14027432137) (lf 14027432137)) (node (lf 3211535) (lf 999902483718062136) (lf 3211535) (lf 3211535)) (lf 1008908577555300357)))) (node (node (node (node (lf 286739) (lf 112159246762060) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1135026961187029038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106488855) (lf 8191210129628363997196) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 140751448539216) (lf 3277083) (lf 3277083))) (node (node (lf 1812062219) (lf 125354929586220) (lf 1812062219) (lf 1812062219)) (node (lf 3959840787) (lf 125351037091894) (lf 3959840787) (lf 3959840787)) (node (lf 1585320401457315872) (lf 1153018271562596372) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457359)) (node (node (lf 84023517546404981246148614) (lf 119857371463770) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825606689) (lf 112158642389068) (lf 3825606689) (lf 3825606689)) (node (lf 1941613) (lf 1153030366593335322) (lf 1941613) (lf 1941613)) (lf 3506557)) (node (node (lf 88521357615255) (lf 123151745466412) (lf 88521357615255) (lf 88521357615255)) (node (lf 6107521035) (lf 123153758814294) (lf 6107521035) (lf 6107521035)) (node (lf 1007675) (lf 8191183122324250886182) (lf 1007675) (lf 1007675)) (lf 138546786975749))) (node (node (node (lf 7158066364012550996100) (lf 125353386082388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 7527109350565335220276) (lf 7046897705) (lf 7046897705)) (node (lf 15101272217) (lf 1153003977508569102) (lf 15101272217) (lf 15101272217)) (node (lf 3309863) (lf 1153035866567475262) (lf 3309863) (lf 3309863))) (node (node (lf 9961448974183116652550) (lf 98966650404916) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772796951) (lf 1026943867054456886) (lf 31339772796951) (lf 31339772796951)) (node (lf 9445746397716005191888) (lf 846764700942467094) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277145)) (node (node (lf 5973155865) (lf 119852807602220) (lf 5973155865) (lf 5973155865)) (node (lf 55531042086981) (lf 9298167931624653324364) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927727) (lf 7969822190140798730272) (lf 7449927727) (lf 7449927727)) (lf 112160789856261)) (node (node (lf 105014031999119) (lf 138546921832492) (lf 105014031999119) (lf 105014031999119)) (node (lf 12249124496039062568972) (lf 1135030259722010720) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 14093884496544365527102) (lf 7969822198936891752496) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 98965107032116))) (node (node (node (lf 1237127) (lf 1026940570734198874) (lf 1237127) (lf 1237127)) (node (lf 3959775267) (lf 981883680853753908) (lf 3959775267) (lf 3959775267)) (node (lf 139103053766861) (lf 1153022669206519822) (lf 139103053766861) (lf 139103053766861)) (node (lf 3424567) (lf 990910678431367236) (lf 3424567) (lf 3424567))) (node (node (lf 5436088337) (lf 102265185419322) (lf 5436088337) (lf 5436088337)) (node (lf 34638576115739) (lf 918836587021303866) (lf 34638576115739) (lf 34638576115739)) (node (lf 129757943210148) (lf 990896381692985366) (lf 129757943210148) (lf 129757943210148)) (lf 3506533)) (node (node (lf 14698143899) (lf 123151745204268) (lf 14698143899) (lf 14698143899)) (node (lf 98531217821732469624815622) (lf 8456421454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153052362330144944) (lf 990900780410650656) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 102263641554988)) (node (node (lf 15100813465) (lf 102259816349742) (lf 15100813465) (lf 15100813465)) (node (lf 43435743043599) (lf 140749300326448) (lf 43435743043599) (lf 43435743043599)) (node (lf 3178761) (lf 7969885249331675054128) (lf 3178761) (lf 3178761)) (lf 138547391594550))) (node (node (node (lf 1646727) (lf 138546787434501) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 1135006070600597556) (lf 34637770711055) (lf 34637770711055)) (node (lf 69825364451415) (lf 1153035863346249742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490115) (lf 8191327260602071187536) (lf 3490115) (lf 3490115))) (node (node (lf 10134659219) (lf 10604036174) (lf 10134659219) (lf 10134659219)) (node (lf 4228341807) (lf 1135009369000951866) (lf 4228341807) (lf 4228341807)) (node (lf 893003) (lf 846764701210902554) (lf 893003) (lf 893003)) (lf 3482023)) (node (node (lf 14832607387) (lf 1135019264605519916) (lf 14832607387) (lf 14832607387)) (node (lf 7047159881) (lf 1135026961187029076) (lf 7047159881) (lf 7047159881)) (node (lf 7852564533) (lf 999902482375884836) (lf 7852564533) (lf 7852564533)) (lf 9060728876)) (node (node (lf 88255274378863047984037892) (lf 119852807864366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101206673) (lf 8190993956846249820172) (lf 15101206673) (lf 15101206673)) (node (lf 3326223) (lf 8191210153817619808312) (lf 3326223) (lf 3326223)) (lf 1135009369739460666)))) (node (node (node (node (lf 1204357) (lf 123154362794062) (lf 1204357) (lf 1204357)) (node (lf 11275657350) (lf 1135030259721961518) (lf 11275657350) (lf 11275657350)) (node (lf 12617996333166656897046) (lf 990906276626694156) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3244321) (lf 122060556173406) (lf 3244321) (lf 3244321))) (node (node (lf 11476770955) (lf 102265185058862) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741530148) (lf 119852807913526) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 123710025212113) (lf 140750106034196) (lf 123710025212113) (lf 123710025212113)) (lf 3260753)) (node (node (lf 86871620378758) (lf 123155906347104) (lf 86871620378758) (lf 86871620378758)) (node (lf 1597507) (lf 1026932871938080844) (lf 1597507) (lf 1597507)) (node (lf 8389501005) (lf 999920073890840602) (lf 8389501005) (lf 8389501005)) (lf 3408255)) (node (node (lf 88521357582479) (lf 1008926169741606956) (lf 88521357582479) (lf 88521357582479)) (node (lf 14698504331) (lf 138546921832534) (lf 14698504331) (lf 14698504331)) (node (lf 208915598884980) (lf 891816091453014054) (lf 208915598884980) (lf 208915598884980)) (lf 8926511150))) (node (node (node (lf 303109) (lf 8456404997) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 837768495193604148) (lf 15637749927) (lf 15637749927)) (node (lf 12765696389844703002650) (lf 990879888481452046) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522861) (lf 999920076306759742) (lf 3522861) (lf 3522861))) (node (node (lf 79174434898054) (lf 102265185058870) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638307581975) (lf 1135032458745249846) (lf 34638307581975) (lf 34638307581975)) (node (lf 9445746396616225063072) (lf 7305658333195195957270) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440987)) (node (node (lf 14563877015) (lf 8456093740) (lf 14563877015) (lf 14563877015)) (node (lf 97926681115943860034904068) (lf 1135019264605732940) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040927441) (lf 972880884343177248) (lf 16040927441) (lf 16040927441)) (lf 10604306516)) (node (node (lf 7010483411371519295630) (lf 1135006070465789998) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 114912724033677) (lf 125352782119012) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249050849) (lf 972880885416919088) (lf 17249050849) (lf 17249050849)) (lf 98964502642695))) (node (node (node (lf 335879) (lf 1135026961925505114) (lf 335879) (lf 335879)) (node (lf 102266058326154) (lf 981883680853770292) (lf 102266058326154) (lf 102266058326154)) (node (lf 15101305037) (lf 999902480899489806) (lf 15101305037) (lf 15101305037)) (node (lf 3309881) (lf 140752253911108) (lf 3309881) (lf 3309881))) (node (node (lf 11879456911) (lf 112160789938252) (lf 11879456911) (lf 11879456911)) (node (lf 11585104749883086422042) (lf 102261427126330) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 13208364209366475784230) (lf 990900779739562006) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3457383)) (node (node (lf 120407194820755) (lf 918836583665713196) (lf 120407194820755) (lf 120407194820755)) (node (lf 13423403142) (lf 1135030259721961550) (lf 13423403142) (lf 13423403142)) (node (lf 1153051262549885104) (lf 1153040262600785952) (lf 1153051262549885104) (lf 1153051262549885104)) (lf 9060384812)) (node (node (lf 2885984291) (lf 1008908577555300398) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 107764756799556) (lf 1712209) (lf 1712209)) (node (lf 3293449) (lf 1153040263674527792) (lf 3293449) (lf 3293449)) (lf 918836583665713157))) (node (node (node (lf 1646725) (lf 138546921832453) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 1026922976333217846) (lf 1450033) (lf 1450033)) (node (lf 15034212570) (lf 140752253468686) (lf 15034212570) (lf 15034212570)) (node (lf 3260741) (lf 140752254009424) (lf 3260741) (lf 3260741))) (node (node (lf 46732801122323) (lf 119857371365460) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523341871) (lf 981886980193992762) (lf 8523341871) (lf 8523341871)) (node (lf 909355) (lf 846777895350632474) (lf 909355) (lf 909355)) (lf 3473779)) (node (node (lf 12684894349) (lf 123151745400876) (lf 12684894349) (lf 12684894349)) (node (lf 15638012103) (lf 1135030259721961556) (lf 15638012103) (lf 15638012103)) (node (lf 2105529) (lf 7969885242734605287460) (lf 2105529) (lf 2105529)) (lf 102263507337262)) (node (node (lf 125906229469349) (lf 138546787237934) (lf 125906229469349) (lf 125906229469349)) (node (lf 6107619411) (lf 846764700271378444) (lf 6107619411) (lf 6107619411)) (node (lf 3277077) (lf 1044956072177893432) (lf 3277077) (lf 3277077)) (lf 112155823800325)))) (node (node (node (node (lf 1335431) (lf 138546787237893) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 138546787434542) (lf 3288670247) (lf 3288670247)) (node (lf 53332287348809) (lf 140752253452300) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178789) (lf 140753059151976) (lf 3178789) (lf 3178789))) (node (node (lf 13624270987) (lf 10603905070) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 8456405046) (lf 103916265447573) (lf 103916265447573)) (node (lf 141302345490641) (lf 1153029266679037972) (lf 141302345490641) (lf 141302345490641)) (lf 3473749)) (node (node (lf 2214797335) (lf 138549069316198) (lf 2214797335) (lf 2214797335)) (node (lf 13624713411) (lf 981896874993303628) (lf 13624713411) (lf 13624713411)) (node (lf 2072813) (lf 8191102054232423186464) (lf 2072813) (lf 2072813)) (lf 3539327)) (node (node (lf 122606352326799) (lf 1026943867054456876) (lf 122606352326799) (lf 122606352326799)) (node (lf 44535388921869) (lf 1026940568653824090) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754468831452) (lf 990896382766727206) (lf 140754468831452) (lf 140754468831452)) (lf 98961818288133))) (node (node (node (lf 1351813) (lf 123154362794070) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 8043699249423435006004) (lf 12416589993) (lf 12416589993)) (node (lf 122610379350171) (lf 7305658328797149446158) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309873) (lf 1153049060707205182) (lf 3309873) (lf 3309873))) (node (node (lf 1140973581) (lf 125354929586230) (lf 1140973581) (lf 1140973581)) (node (lf 3825655861) (lf 138546921832502) (lf 3825655861) (lf 3825655861)) (node (lf 811043) (lf 1153018271696814102) (lf 811043) (lf 811043)) (lf 3318163)) (node (node (lf 14563942553) (lf 1026919677798285356) (lf 14563942553) (lf 14563942553)) (node (lf 918844288368394372) (lf 125351037141070) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040730801) (lf 140750106132512) (lf 16040730801) (lf 16040730801)) (lf 10604036101)) (node (node (lf 8191210140627843072142) (lf 5234933806) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8117504253868195217548) (lf 103363623280654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3195139) (lf 140750106263600) (lf 3195139) (lf 3195139)) (lf 9060335670))) (node (node (node (lf 335897) (lf 123153758814213) (lf 335897) (lf 335897)) (node (lf 11068532859376786292772) (lf 8265123228703135580212) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1826911) (lf 1153025967741452302) (lf 1826911) (lf 1826911)) (node (lf 3473723) (lf 990910678565584966) (lf 3473723) (lf 3473723))) (node (node (lf 14026940557) (lf 112160790069324) (lf 14026940557) (lf 14026940557)) (node (lf 103366643761306) (lf 981886979388637242) (lf 103366643761306) (lf 103366643761306)) (node (lf 1621353596925313064) (lf 8191291199919214952470) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3309929)) (node (node (lf 10805797005) (lf 1026922976333217836) (lf 10805797005) (lf 10805797005)) (node (lf 5436416071) (lf 138546787434574) (lf 5436416071) (lf 5436416071)) (node (lf 811091) (lf 6789149506826970382372) (lf 811091) (lf 811091)) (lf 125353251864620)) (node (node (lf 11208532131) (lf 112155421147182) (lf 11208532131) (lf 11208532131)) (node (lf 101553310987325458780586000) (lf 14765490275) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 1153049059767681072) (lf 3244301) (lf 3244301)) (lf 102263641767994))) (node (node (node (lf 1384601) (lf 10603577388) (lf 1384601) (lf 1384601)) (node (lf 11879645328) (lf 112155823800374) (lf 11879645328) (lf 11879645328)) (node (lf 15034212510) (lf 6789077440436839301140) (lf 15034212510) (lf 15034212510)) (node (lf 3211591) (lf 1044956074325377112) (lf 3211591) (lf 3211591))) (node (node (lf 83418980840614172431630340) (lf 10604232788) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 69823216672815) (lf 9298167921729048674362) (lf 69823216672815) (lf 69823216672815)) (node (lf 109412288176133264657432618) (lf 140750106083354) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)) (node (node (lf 14832279693) (lf 5772050476) (lf 14832279693) (lf 14832279693)) (node (lf 14564335817) (lf 138546787434580) (lf 14564335817) (lf 14564335817)) (node (lf 17248887001) (lf 140752253648932) (lf 17248887001) (lf 17248887001)) (lf 8926167086)) (node (node (lf 1026919682362613892) (lf 123151745450030) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933972254741) (lf 846773496364531724) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 999903583498125374) (lf 3211543) (lf 3211543)) (lf 1008918475777507404))))) (node (node (node (node (node (lf 155659) (lf 112158642372613) (lf 155659) (lf 155659)) (node (lf 30239724199971) (lf 138546787303470) (lf 30239724199971) (lf 30239724199971)) (node (lf 48934106587159) (lf 140750105968652) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162395) (lf 972891881338503248) (lf 3162395) (lf 3162395))) (node (node (lf 1006739467) (lf 10603905068) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 112158642372662) (lf 3959873587) (lf 3959873587)) (node (lf 53332689952801) (lf 1153009475469443092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457357) (lf 140752388325470) (lf 3457357) (lf 3457357))) (node (node (lf 1237015) (lf 10604232790) (lf 1237015) (lf 1237015)) (node (lf 4228325425) (lf 102263037935674) (lf 4228325425) (lf 4228325425)) (node (lf 1958059) (lf 1153029267081691162) (lf 1958059) (lf 1958059)) (lf 3416479)) (node (node (lf 990895282853200020) (lf 138546787287084) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 6107537483) (lf 119855223881814) (lf 6107537483) (lf 6107537483)) (node (lf 1024123) (lf 8560081975002093977638) (lf 1024123) (lf 1024123)) (lf 6845480965))) (node (node (node (lf 1335443) (lf 119855827861588) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 98962892046388) (lf 7046766629) (lf 7046766629)) (node (lf 12691792317210438467608) (lf 5903633721598635327502) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211559) (lf 7969930293024530235454) (lf 3211559) (lf 3211559))) (node (node (lf 13758505101) (lf 98966650142772) (lf 13758505101) (lf 13758505101)) (node (lf 103366442524820) (lf 1026940568519524406) (lf 103366442524820) (lf 103366442524820)) (node (lf 141302345474209) (lf 999920073488187412) (lf 141302345474209) (lf 141302345474209)) (lf 3178841)) (node (node (lf 5972893717) (lf 112155286683692) (lf 5972893717) (lf 5972893717)) (node (lf 55531042021443) (lf 9298140910026889052236) (lf 55531042021443) (lf 55531042021443)) (node (lf 1957999) (lf 1153018272367902752) (lf 1957999) (lf 1957999)) (lf 10604306476)) (node (node (lf 105014032031887) (lf 125352782102572) (lf 105014032031887) (lf 105014032031887)) (node (lf 12249124497688531386436) (lf 1135026961321525338) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1720444884832075870) (lf 1153035864956862502) (lf 1720444884832075870) (lf 1720444884832075870)) (lf 1026919680147488820))) (node (node (node (lf 319495) (lf 8456421381) (lf 319495) (lf 319495)) (node (lf 3020251171) (lf 1026919677798498356) (lf 3020251171) (lf 3020251171)) (node (lf 122060489179290) (lf 990888684574605326) (lf 122060489179290) (lf 122060489179290)) (node (lf 3506485) (lf 1153030369411907652) (lf 3506485) (lf 3506485))) (node (node (lf 3288473613) (lf 981886983952089146) (lf 3288473613) (lf 3288473613)) (node (lf 12416622745) (lf 8265060181606887161914) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076771388835266596) (lf 120958896750614) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375461)) (node (node (lf 1270064576834265106) (lf 5637586988) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 56630687948871) (lf 125351037157454) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638077617) (lf 7969876233336327274528) (lf 15638077617) (lf 15638077617)) (lf 8925855788)) (node (node (lf 10805829785) (lf 138546787041326) (lf 10805829785) (lf 10805829785)) (node (lf 44535523106831) (lf 103365099675684) (lf 44535523106831) (lf 44535523106831)) (node (lf 3514795) (lf 7969876242132420296752) (lf 3514795) (lf 3514795)) (lf 8926314550))) (node (node (node (lf 1187975) (lf 125352782102533) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1026919677932896308) (lf 26941189316623) (lf 26941189316623)) (node (lf 69825498701911) (lf 990900779202691086) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408193) (lf 140752253927494) (lf 3408193) (lf 3408193))) (node (node (lf 1543675923) (lf 119857371365454) (lf 1543675923) (lf 1543675923)) (node (lf 138551150198964) (lf 981886979388653626) (lf 138551150198964) (lf 138551150198964)) (node (lf 1908905) (lf 140752253534230) (lf 1908905) (lf 1908905)) (lf 3506539)) (node (node (lf 14832328853) (lf 981896874993221676) (lf 14832328853) (lf 14832328853)) (node (lf 7047028805) (lf 1008926169741606996) (lf 7047028805) (lf 7047028805)) (node (lf 8389566549) (lf 7305739405685070168100) (lf 8389566549) (lf 8389566549)) (lf 8456077317)) (node (node (lf 55528894308389) (lf 1135019264605519918) (lf 55528894308389) (lf 55528894308389)) (node (lf 15101206733) (lf 5903597691702104670220) (lf 15101206733) (lf 15101206733)) (node (lf 3244303) (lf 1044938479991849016) (lf 3244303) (lf 3244303)) (lf 1008908580172857402)))) (node (node (node (node (lf 548899) (lf 9060384846) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 119855223881774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232641470487) (lf 1153025967607234572) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293467) (lf 120960776110168) (lf 3293467) (lf 3293467))) (node (node (lf 2885804043) (lf 10604036140) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 138546787237942) (lf 1482805) (lf 1482805)) (node (lf 1585320401457250336) (lf 1153022669609173012) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 10256777044238889312262) (lf 1135026963469008986) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 175926021652528) (lf 112155958083660) (lf 175926021652528) (lf 175926021652528)) (node (lf 8389501029) (lf 990906277566218266) (lf 8389501029) (lf 8389501029)) (lf 3539325)) (node (node (lf 88521357615247) (lf 125351037157420) (lf 88521357615247) (lf 88521357615247)) (node (lf 13758980291) (lf 1135032458745249878) (lf 13758980291) (lf 13758980291)) (node (lf 2072701) (lf 8560118003799113007142) (lf 2072701) (lf 2072701)) (lf 138547391594542))) (node (node (node (lf 1089541) (lf 6845792261) (lf 1089541) (lf 1089541)) (node (lf 11342766245) (lf 8043618184630142189620) (lf 11342766245) (lf 11342766245)) (node (lf 123159866572952) (lf 1153006176531857422) (lf 123159866572952) (lf 123159866572952)) (node (lf 3375405) (lf 990910678028714046) (lf 3375405) (lf 3375405))) (node (node (lf 9961593089371192508422) (lf 981883685417205812) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930791) (lf 1135030259721961526) (lf 34638441930791) (lf 34638441930791)) (node (lf 9445746397716005191840) (lf 7969714098252183502870) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3342681)) (node (node (lf 10268893333) (lf 123151745138732) (lf 10268893333) (lf 10268893333)) (node (lf 97926090784102505085681668) (lf 1008918475173527628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735119) (lf 8191183119025716002848) (lf 8523735119) (lf 8523735119)) (lf 112160789856263)) (node (node (lf 122606218043535) (lf 98959670804526) (lf 122606218043535) (lf 122606218043535)) (node (lf 12249124497688531337228) (lf 123153758863456) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 14093884496544365527102) (lf 8191183127821809025072) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1135006071204577332))) (node (node (node (lf 1368199) (lf 1026940570868416602) (lf 1368199) (lf 1368199)) (node (lf 3959775243) (lf 1008905279020630068) (lf 3959775243) (lf 3959775243)) (node (lf 14832853197) (lf 891816089842401294) (lf 14832853197) (lf 14832853197)) (node (lf 3473719) (lf 1153040265016705092) (lf 3473719) (lf 3473719))) (node (node (lf 5436219409) (lf 102265185615930) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957909034) (lf 102260353384506) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 129757741613220) (lf 1153025968278323222) (lf 129757741613220) (lf 129757741613220)) (lf 3539301)) (node (node (lf 14698111123) (lf 125351036895276) (lf 14698111123) (lf 14698111123)) (node (lf 109964519030918) (lf 1008926169741606990) (lf 109964519030918) (lf 109964519030918)) (node (lf 1071986469257216176) (lf 1153030366995988512) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 112155286667269)) (node (node (lf 15100813457) (lf 102260219002926) (lf 15100813457) (lf 15100813457)) (node (lf 52232104501263) (lf 140749300523056) (lf 52232104501263) (lf 52232104501263)) (node (lf 3211529) (lf 990900781484392496) (lf 3211529) (lf 3211529)) (lf 138547525812278))) (node (node (node (lf 1187973) (lf 138547391594598) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 918836583665713206) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 69825364451407) (lf 8191327224318187470862) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178821) (lf 1153040265822011472) (lf 3178821) (lf 3178821))) (node (node (lf 10403094675) (lf 138549069316174) (lf 10403094675) (lf 10403094675)) (node (lf 8523341883) (lf 102263037804602) (lf 8523341883) (lf 8523341883)) (node (lf 892971) (lf 1153009475872096282) (lf 892971) (lf 892971)) (lf 3359091)) (node (node (lf 10805747853) (lf 112158642372652) (lf 10805747853) (lf 10805747853)) (node (lf 13490512069) (lf 119855223881812) (lf 13490512069) (lf 13490512069)) (node (lf 7852433461) (lf 140750106165284) (lf 7852433461) (lf 7852433461)) (lf 98964972404782)) (node (node (lf 88255274414891845003001860) (lf 123151745400878) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1008921229187940496) (lf 1152999579327774732) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3178773) (lf 1153025970560024632) (lf 3178773) (lf 3178773)) (lf 102263507894330)))) (node (node (node (node (lf 1597573) (lf 125351037091845) (lf 1597573) (lf 1597573)) (node (lf 11208507526) (lf 123153758814254) (lf 11208507526) (lf 11208507526)) (node (lf 1777753) (lf 1153035863212032012) (lf 1777753) (lf 1777753)) (node (lf 3277089) (lf 17181671612) (lf 3277089) (lf 3277089))) (node (node (lf 13624254603) (lf 112160789856302) (lf 13624254603) (lf 13624254603)) (node (lf 11363716797751741530132) (lf 123151745450038) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 123710025212065) (lf 7969849205141493235732) (lf 123710025212065) (lf 123710025212065)) (lf 3342673)) (node (node (lf 86871553228934) (lf 1135030262003892320) (lf 86871553228934) (lf 86871553228934)) (node (lf 4765294659) (lf 112157031825484) (lf 4765294659) (lf 4765294659)) (node (lf 8389500973) (lf 140752253567002) (lf 8389500973) (lf 8389500973)) (lf 3441023)) (node (node (lf 105014166282391) (lf 1026940568519524396) (lf 105014166282391) (lf 105014166282391)) (node (lf 981896882577490058) (lf 8412724223781565628506) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 208915598884972) (lf 972880884745830438) (lf 208915598884972) (lf 208915598884972)) (lf 9060728878))) (node (node (node (lf 565253) (lf 9060728916) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 918833285265195060) (lf 11879653541) (lf 11879653541)) (node (lf 12765696389844702937114) (lf 1153009475066789902) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408175) (lf 140752253861950) (lf 3408175) (lf 3408175))) (node (node (lf 86871083442310) (lf 112160789856310) (lf 86871083442310) (lf 86871083442310)) (node (lf 11437260579666835947558) (lf 125352782102582) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 827491) (lf 8191102048734865047574) (lf 827491) (lf 827491)) (lf 3473755)) (node (node (lf 12416393365) (lf 918833285130780716) (lf 12416393365) (lf 12416393365)) (node (lf 125907571876035) (lf 1135019264740130892) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040927409) (lf 120958896832544) (lf 16040927409) (lf 16040927409)) (lf 10604306518)) (node (node (lf 8191075032088930599054) (lf 98964502642734) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 121510062301325) (lf 1135032458879664228) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105569) (lf 120958896963632) (lf 2105569) (lf 2105569)) (lf 98965107228724))) (node (node (node (lf 204805) (lf 119855828156506) (lf 204805) (lf 204805)) (node (lf 24741897609229) (lf 1008905279020646452) (lf 24741897609229) (lf 24741897609229)) (node (lf 16980386013) (lf 140750105985038) (lf 16980386013) (lf 16980386013)) (node (lf 3359035) (lf 990906280519008326) (lf 3359035) (lf 3359035))) (node (node (lf 14026940559) (lf 981896879556739148) (lf 14026940559) (lf 14026940559)) (node (lf 104466222637226) (lf 1135009369000886330) (lf 104466222637226) (lf 104466222637226)) (node (lf 1908841) (lf 8191246163922941165590) (lf 1908841) (lf 1908841)) (lf 3178857)) (node (node (lf 120407194820747) (lf 102260353220652) (lf 120407194820747) (lf 120407194820747)) (node (lf 13356253318) (lf 123153758814286) (lf 13356253318) (lf 13356253318)) (node (lf 958563) (lf 1044956070567280672) (lf 958563) (lf 958563)) (lf 9060401196)) (node (node (lf 2886000675) (lf 102261426962478) (lf 2886000675) (lf 2886000675)) (node (lf 53331750412365) (lf 108864268427334) (lf 53331750412365) (lf 53331750412365)) (node (lf 3326217) (lf 1044956071641022512) (lf 3326217) (lf 3326217)) (lf 918836583665713159))) (node (node (node (lf 1253521) (lf 138547391611004) (lf 1253521) (lf 1253521)) (node (lf 26941189365801) (lf 1135009369000722486) (lf 26941189365801) (lf 26941189365801)) (node (lf 123160269373598) (lf 1153043559927758862) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293509) (lf 1153043564356943952) (lf 3293509) (lf 3293509))) (node (node (lf 46732801155093) (lf 123155906297940) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576148527) (lf 981886981804605498) (lf 34638576148527) (lf 34638576148527)) (node (lf 811083) (lf 972880883940524058) (lf 811083) (lf 811083)) (lf 3506547)) (node (node (lf 14832377997) (lf 125351037091884) (lf 14832377997) (lf 14832377997)) (node (lf 14027399365) (lf 123153758814292) (lf 14027399365) (lf 14027399365)) (node (lf 1908953) (lf 1153030367264423972) (lf 1908953) (lf 1908953)) (lf 102263641554990)) (node (node (lf 810740302977712260) (lf 8456355886) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 48933972369477) (lf 990879888347234316) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293461) (lf 140752253812792) (lf 3293461) (lf 3293461)) (lf 112159112200268)))) (node (node (node (node (lf 1597575) (lf 138547525812302) (lf 1597575) (lf 1597575)) (node (lf 3825541159) (lf 138546921832494) (lf 3825541159) (lf 3825541159)) (node (lf 53332287348761) (lf 1153043559793541132) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195173) (lf 8191237178713918963774) (lf 3195173) (lf 3195173))) (node (node (lf 1155085) (lf 119857371365422) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 125351037157430) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025113761) (lf 8191246162823429537812) (lf 123710025113761) (lf 123710025113761)) (lf 3490133)) (node (node (lf 3825410071) (lf 138549069332604) (lf 3825410071) (lf 3825410071)) (node (lf 13624729795) (lf 1008918473160179788) (lf 13624729795) (lf 13624729795)) (node (lf 1941709) (lf 7969786161343779700768) (lf 1941709) (lf 1941709)) (lf 9060139013)) (node (node (lf 122608365609119) (lf 123152148201516) (lf 122608365609119) (lf 122608365609119)) (node (lf 42336231399437) (lf 9298185953719744233562) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754468831420) (lf 8191210143922015158310) (lf 140754468831420) (lf 140754468831420)) (lf 981883683873701940))) (node (node (node (lf 1613957) (lf 125353386082390) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 8265060178308352278580) (lf 15637815465) (lf 15637815465)) (node (lf 122060556427466) (lf 990883187016384526) (lf 122060556427466) (lf 122060556427466)) (node (lf 3375413) (lf 7674737355146901635140) (lf 3375413) (lf 3375413))) (node (node (lf 2214731791) (lf 138549069316150) (lf 2214731791) (lf 2214731791)) (node (lf 31339772813353) (lf 918836583800078394) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 846777895082197014) (lf 1876069) (lf 1876069)) (lf 3375457)) (node (node (lf 14564139161) (lf 98964502642732) (lf 14564139161) (lf 14564139161)) (node (lf 1026930679425286276) (lf 138546787287118) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709713) (lf 7969849211738563002400) (lf 15906709713) (lf 15906709713)) (lf 10604306534)) (node (node (lf 1318945) (lf 5637586990) (lf 1318945) (lf 1318945)) (node (lf 8707854109071898132620) (lf 103364025933844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3227907) (lf 7969849220534656024624) (lf 3227907) (lf 3227907)) (lf 9060401206))) (node (node (node (lf 598041) (lf 123153758814215) (lf 598041) (lf 598041)) (node (lf 90673421184014633310388236) (lf 8412697181293080428596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 53332690034775) (lf 7305793436785970806798) (lf 53332690034775) (lf 53332690034775)) (node (lf 3506491) (lf 8191327255104513048646) (lf 3506491) (lf 3506491))) (node (node (lf 11879587985) (lf 1135019266887614540) (lf 11879587985) (lf 11879587985)) (node (lf 104466155389082) (lf 1008908577555513402) (lf 104466155389082) (lf 104466155389082)) (node (lf 1908965) (lf 1153035863883120662) (lf 1908965) (lf 1908965)) (lf 3342697)) (node (node (lf 12684894363) (lf 102261426962476) (lf 12684894363) (lf 12684894363)) (node (lf 5973286983) (lf 8456552526) (lf 5973286983) (lf 5973286983)) (node (lf 811059) (lf 7674593222366639472676) (lf 811059) (lf 811059)) (lf 6845464581)) (node (node (lf 11476967587) (lf 112155823800366) (lf 11476967587) (lf 11476967587)) (node (lf 12396576851988690042896) (lf 122058407960670) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 855787295641944120) (lf 3260685) (lf 3260685)) (lf 102260353220613))) (node (node (node (lf 1646745) (lf 10603642924) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 112155958018102) (lf 3691421747) (lf 3691421747)) (node (lf 14967062686) (lf 7969669061156398088212) (lf 14967062686) (lf 14967062686)) (node (lf 3227975) (lf 140752254074968) (lf 3227975) (lf 3227975))) (node (node (lf 10182981059645284720644) (lf 119857371365462) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1564858) (lf 1008908579568877626) (lf 1564858) (lf 1564858)) (node (lf 1958125) (lf 7969849208440028119066) (lf 1958125) (lf 1958125)) (lf 3187075)) (node (node (lf 14832607381) (lf 119852807913516) (lf 14832607381) (lf 14832607381)) (node (lf 15638077641) (lf 8456552532) (lf 15638077641) (lf 15638077641)) (node (lf 17248886969) (lf 1153049058962374692) (lf 17248886969) (lf 17248886969)) (lf 8926183470)) (node (node (lf 1368103) (lf 138546787287086) (lf 1368103) (lf 1368103)) (node (lf 64327135043605) (lf 990888684440387596) (lf 64327135043605) (lf 64327135043605)) (node (lf 3227927) (lf 140750240579646) (lf 3227927) (lf 3227927)) (lf 1026932871938015237))))))
set_option maxRecDepth 524288 in
private def p25707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99c6d04e859d0a11a42338b4a9d0b2d542388b8a9af33a146bc84c11ca1346e6a484c11a353d7e25a8ca188563d7a64fc06b003a07ea611cca118460f1c64f46618cc219ac7d745998b0e1662799ce8f0d8d3bc62b282fb1de11c1679987049de314c432bc5871de1172e2e586569f83159428785938b0e164a319c6ed0c653efe6b78c95052637a27ddc3891d291f1e170803b007a0aaa3e2c7c50aca1f1a748c5651f750c4674883109f7b181c0a147c78f8a1f1c7ddc50f1e393ee61258f368b2b161c2ca4ea384963a8a7dbc3f508da10d2778c5930e233bc4388468d8dda1a327dac2f505de1dd27d9c46d0b4d16662cc86569f631c3c2e4830e9f170ff47c54fab83d23eaa7d7c71d1e353eb617082aa9f57144c25b856d04fe0af426286cb852a191636586ed0c893ea61248f369f4f1b2437e86309f3709e47cd4fa584fe0af415b45518a0e15427d1c2790ec93e86777865c9d933b242b14f9f868e390a7c3cf8700c53e7676286649f3709141374f9989be132a7cbc06f00e609f27cac6ed0d9516ee02185ba89a714a426945d18df617440314f9387c23d667ac80629f231b2437e87089f1f04cc0414f6d9eda109a7c6c6a70bf71bfc2fd4f5f885a020a383c13b1ebd1bc638386f10ac5174e2e980629ed707147b585fe9f173e2c07d86a98d5217c638085f09f170d942144f8980c6028c7c3cf630b9d3e16073810a9f073e0c22f846108c62d327c1cf8316ae11ac5c64f8388da11bc5a24f81969e11c45c14f7f970e11945a94f7d88ce11a45a145db826a04420a4c1490bb53dee48e834711dd3de61f680829eef0bac55e4f7585723dce38b864d8dfa19327b8c56d0de71bf437985628c831c1c32046ab8df61aaa7b7c6110bc71bfc2f14f6d8d563dae37d86149ed30bbc1798a769ecf092477b46a388261a8c2694f6588d62d827b1c7010bb53d367b1846d1e993d8e5c2847116a13d8609e8f5f81be020a7aec0e101053d6e1a38818909f176c38085fc909b213c42680828ba7174c07d86eb0be93ba621480631dd21ab27acc5d10df61a4a7abc23d04f9188637d86209eab21a443580829ea7035c0414f519d220c3a7a7c13f01053d362378b4a9e97092416945919d2a159c27685909e93198433586ba9e8f092412681ea9e8b037c0e846a18dfa1a827a1c4191cfd3d0607180829e7f19ac3304f3d8c9e1b5637686d48b8b13f42e2865c9def163417c8ef69e7709e413847118e223c0279ccec50e053cde2c682eb1ded3cd61fa845f08653cce38386c09df312e477c4f318a52169a797c34709a53cb613c83129e570dec0414f298caa0b72303c6ff0c0d3c9e77480628cab1424222462f8d7a19522e5c5cb0c5d1b9637284fc8b57161c2d545c38b861c12781c58b070e145478146b18e261ac22d6c5890b593c9629785ac9d83161c28b82790b2e0c4c361c7050e0e199a345cec10d151ace2c387110e2a172c2e187030d663c922e3c5c70d853c9621b843509da15642c8411781e2045a791c41908293c5e28b8f170b4d3c8611f827c9e3f18bc13045a98a62162417e85a89e3b16242c88efd1e37162429485a889ab12e426a4f198a2a166e2b3859a9e2f3bf42cb46e18b961b8427e46e389fa09bc37187070c6d3c5627e87030e261b8235cc5c70d713c4e28a8f1188de162478785910e06172c3888eb09e1f11bc1c4852f0b1215642d38ebf08653c3638386b29e17169c75fcebf0d653c2636987169e0f11c42d346878dda1a1a2ddc5bb0bc602ba782c2e30b493c0e38a85c30d661c442e587030b2215642194f018b1216a277fc52109993bf677887108b5f16242d746d38dfa1b4a77dc24b04dd3be61a384d48d471b5437686a28b5f091417a85ae8c7713f435b85c58dda1b922d7c5af0e32171431d827904dd3bde14382ce9deb0fc420945a78b12169a342c6b10e261a12779c6b11de31c4c3814eef8dda18ea776c63b0dda1c62775c0ed0209084602782109dd31bac2e9435186360d42773c04f04620842772c5f102931c0430941478292001c0a34ee3807604dc041421386ea084a770c1dd03f13b7e09f83811db9084e02782129dbb013c119808286a70e442854213842600ac1a94edb80a20dd40414ed985360b2276bc16f02ea0aaa30fc7010c3d3b561178ed3809e07741094ed1809e08c410a467b8dfe19ea2ccc5cb0e061662767c5210b3d3b361bf80829d973b2c2cc87030b96195c37782cf09f2158a765c4eb09de158c1678ec98de61bf432d4ec780ee10ba373c68909fa171c373415787e21064209415582aa055c0164ec58e26195a761ceaf09153b0638986be9d7f170c38a4ebd87ae123a750c4b70ada144c7504ebb857a0c4275cc41909153ade2ff86fb0bcd3ad60f1827504b93ace1c884449d63162429785a68cd31c7418985c98b9219a2757ce8f0d7d3ab62cb84ef059d3aae2b485170b253a962c485aa8cb3162475285cb0e063a7c32c85c30e2a16aa74fc2d10ab63a7a754c7151d4f1c1c32c4ea58b121c442d54ea385020b3a750c1e9098d3a7e16984ef0b253a762c486b10d66172c2e187030e2a164427485a69d37162429882451d3316a474bc4fd0e2a1c1c3714e958b160fcc2194e9384f214c417a830f0b523a463328e8f8e261c421abc5170b2d0c7e18f83569d1b11941c2834707a1) (q (ReplayFast.packedGroup 6 0x429e04480a3028a429630385d8a147024c06880b2a1433a3c7804e998b1a3a6484fc55f213b3c0484dcea9059d426611c81f8a12f09fc15e8294a12b047484280eb2127179c2ff810a9e5700fc795509189920d0a847c0930151381e1fa83f116d934d67088e07090e34d2846c4e91e01422e76486eea1133e44261508781d60422842c08d015d371e1b483631b8d32260198037006a3222840c23d2101420e2e7867109b9134e78d8f0909a509c6125827086a30dbc1a8508181aa09f283fc07b04f941f677e8596a0f70fc420150798262045205bc0d3016d41de07c90758be217f2839c27f209141c61138f26a0df159c7f850578a22415a836c5df0be941ae1c383aca0d33c9c3568424a0cf14542cb42b9857a09fc15c506583d215b426250638a6216b2830c6b90e1a417e2b38594a0bb13bc2c9505b83d20a5282cc3f30869415e19684c6a0ab0c14828505385c20b5a828c2e105b1413e2c98efd1d49413627b8432a09708241374f3d9e7a0ada824c4b90de53a362998e8ca08f15a42ca504584123682791c3f11e45410e09a8114a08319242b1503f8466085281ec4f10b4d40ee13c830ea073159c7e98ef30e0d40de0a98f28a06b054c818503387e21002818c391089e1112817c56708321654382848c9eb33d641ef502d8d7240ae38d8ea4a053170c2c9502787e6406a810c567083240842464e9d9d3a10cc27684f3204b164c77e85a6a04715bc379501b8ace164474e84330e2a406a335c66b0d25408636086bf0b863a3c80fc59309d2169a80ece8f0866406e27985a6a0331ae421a50178d3e1c327c2cf850e19405679c82d0a027144420c856b07e23f861968401074e1a1c34e445388a63f82808c1cf0969403e22b859c9a9f35446a783c7186d403609b82c8a0173c34219500988ae12b2803c32f0cc6018a802c5210b390cee291833b0995186e35c861aa00714842655001865a3ac27ffc0f11ffb04cc0884ffb85c20b727fcc23d05913fde20986a10d693fd611085d09bf337e46ed4e9f8a223a7a758ceb10e0d3fce38a8f0d0e0d3fc628b85929fdf115425a4fed889e0eea2c8cf0d0b8616427f5c32d08320fc42b584009fd316f42f24fe7821a3f962fd85c09fc7115c2d04fe18a4a16727efc09901653f761c386dc9cb30f5c72c4fdb89863f662008fd78d3e1b327eac4510b393f4e28a8592889b1494226859c8deb0f5c37a4f478a2a3d1c7e8cef30b253f3e06b80b69f9b1a3435b4fb788b214942d14f858b8e122a7a5c52508b216727a3c3f51e6b0e1c2194f178e16164a76cc23703f93b2e1c484329d63100434d86b49d5b03c40884ea38a2a3c7274fc32d09853a4e06a80b69d1b091436447138d7210ca383c3871d291c062c38f168dff161c76546fd8b0e3ab2351c4b90d4516462c385908df7161c74f46f98b123a4a2d7c5310b5d1bde2378eb08deb14ac74646ef8b1a3a8a376c0451f09134e25c84d28dd708f438346e98b123eda372c0351e8d1b7e2c68f4a8dbb162c79a43578b0e0d5a36dc13305911b1611c8ed885a7163416944c3896e130a07cc03301f107b601a81ec83df00d40f741eb806a07aa198c03706610cbe01b832e866700dc19940a38062028a052c03101490436022810c82170114085410f808a043a084c045021103f601980fc815b010c05640af808602ba058c04301610836023820c841f011c107420b808e082a07fc03301fd0cd601b833481f700cc07d434b80920d2a1a6c04906990d2602483488baf1c4c2eb45d58e261752008c6eb002119d637586748c571bac31545df8dd6177a2f4c6eb0bd11a5637586948d031bac34045bf8df616fa33fc6fb0db519ce37d86728c531bec31445ff8df617fa2f9c6fb0be519ae37d867e8c9319ac32446358cd618d218cc6c506311a9636286a48d3f1b1434f46898d8a1a22364c6ed0dc9190e37e86428d371bf434d46798dfa1b22331c6630cf11af633186de8d5f198c35746978cc61a5a341c6630d0519c635e86dc8c7b1af431e462d8d7a18b2311c6bd0c4516f638085bc8cdb1c0433846098e0218222dcc6ff0b71189637f86248ac71be42b1461b8dee158a30cc6f50ac5175e377856289fb1ba427e43198cda0c620edc61b03b5175630c81da80c7175c03145cf8baa018a2e6c5cf00c517062e680628023170400845bf8b7e00422dec5bd00213c962c48f24859f163416742d18b1a0b4216ac58d05a9165e2c38596886f162c21b44338b1610ca21ac58b086910e62c58438898b12dc26244c7896e131a2edc04d0bb53bae01d8eea86a301441a84117809a045a783c52f1e0d3b861178ee0842708d41094217809e085a1a7c051069d0d560288354863f014418f4215809e08520fcc03d03f102d602580b48173012c05c4113809a044a08ac04d022902de02580b68167012c05940a9807202a2082c03b02090446026811083ef00f40fb41fd807a07f20fdc03d03f50cf601f833c868300fc1a0433f807e0cfa1a1c03f06853aae2c38eaa9f8b161c7e24c9f807a327a7ccc51b1f3116e62dc80109f97126c2174fc9813a142a7d5cd3d1c1a12247094f8b824e00dc7c54d679a7a37a41868dbc9abb0af47d581e91ace13446ae4fc78a2607a412e4fc58b1616245d34fc3896e12e45d943d3870a0f5c1e94df99bf20c346ad4faf98ba) (ReplayFast.packedGroup 6 0x40028fbc35f23ed3d760268f5ca2eb04948ba5181818646028c2c0c3230945de0909176a41704748ab5209824603ea854c0bd215143ae1af90ea83b712f40ed45d5897a175218cc4bb06310dd61ba834e8b4b0b942d2520789324622902c235042143be09b90ee9e5f14ac797515d846e07e2376c11b0dd9114e2d98452a173035485c513f808644fa88ec0d122b93b8601e8ee09def0be488e8ef69d2f12e474b8f1a8847049c2114f9d85da3e748bd52039e7e1c3c2ca52018392071c04144e19d8a0b3a19dc4e1067547fe1c8844f088510de237843696e3260428b8b750b6226042898b710a2e2dd428c8b1308b240128fec4e909de42727a7c23d1e9d451e11b81f6884b048418b840d0666451c212464b8de2192c15b51fb86e20d528fcc1a11fbd47de20483c5069147d6040807f0422009c08951f3808a04842e851f1899607e283fc08120fd3f2606a80b521723f228f7c0d723db06a47ef509186f642428f5c22d23d304b42e851e7806e19cc2e88005065d16ee30880070b7547961339168a3c70c3465f4ecd847e3b328f0c3992351477e1da91a8a3bb0c6c85e51db81ae0fba8ecc515070e0e9a7aec1311eb9169622c85a4a3af0e141d34eb7920e23c423589109cdb42140758eb69cbf1c2c7ca84c698df31bc73683c71cbd47560a286070bdd42de07390b6a3a70d8c18b83c52325431e08d90c6a3a33d8c8d050f58a361332328c2c321ea19428e7d15109b1472e04391caa39b02f45fe51cb817a02928cfc317233d472601080b4a38f074c10551c5806e0d8c79351c386e6020a8c0c08d230146ee0448031019a047402285c10b9a46ec2fd86071ec6042408581450286458405283f51f523d2479a4149829202928e0c1af214546fe0ce90a2a37b3c9c3568426a3770334243804523733c9c8dbc617038946d606b80b29f970dcc09e8fcaa36717740528399067946c604480c91f0e468a8d7d0ed06993ade75b8108a28345040e251ad86e20d3a8d5c37b067d46a618d836f0679469e1da83eea34b0de421751a381920e8c05251a1811202928cfc35d0691467608e8f6b0215466e1208082a2c710c423b50b7823642dc8b1418d831a3ab28ccc19303a1465e04380bd015d46561b9834ea32710441a4519184763b6a3a1c7450e86020a869c04921a5463e0098019010546360d29170a317012418b9006812f048c85d4095812a025c285518986fa461e09a842ea30b0f2c05750c186f643028c1c26d015944f6117913ca3030f1c057517f80f2020405480250679174e01985d2a2fb069c7ef517b85da1bba7a8c2f3057a3d447805179834a3ab28bbc40d02150ec606e83b1012e02a28bac0e9052603e20fdc02b03f545ce01a8121008a0db483846a9823a03ac7b58108884703ec3548422a2e303c42ed4ec780f63b1a8b7c21b03a607ba859c11b21650f0628f83c09dcb071477280fa9d9b038c766516d804602d28b5c03706ca3c9a85ec377217945a604680aca12b02fc84a48b5916a233c17588c0916b0bbc17988b4a2cf19ec1a551658236458e0738108a2c303148afc0890145457604980b4a2b71804085515981d23e2a8abc0c50112028c0a4c1490389455608e810a9fb714441968fdaa2a7117c21ac3f50869454633885cea29f3a9c167514d81ba0fba8a5c47111d13e067c18f80829f05440a7802ca27f011489f8c2ca29304d408951478cea1ab289fc04918d244fc8a2c13506e6044c014834ea2870844040834ea283184c2f880f8a27f011c621804918d2084c89f81330b0944fe0898213004e161411982109dd704bc775513d83ba07da89dc25105ad44e6267823b099535b66028d6d04b236e2794c153089e3ca289bc0d31fbd142628482dca26b0e442248442a2670564898c2df0a13142422344c3865a130a80dc3f308de406a897c391087d44b601381faa25717a4306512987ea3a722aac1e92221154e2aa84ff0aa5449e28f83e70a953cbe25c8f2ea24b164c7798ecaa24709fc2eb5121804e084288fc1330229447679f871d1e01446e1798f00a23308dc13e511781c609f288acf0109ea0b3a889c6c90c31444684b827f2081443e7ca86b68987130c1d3910d8d121b32885c23b03f944261bd834287a30d1c78384710e321a341e851079d961ae438685969f3b3e74187510584920b3a881c13d220303840e850ff82020a9a87ec26d041543ee34185eca1f3065405943c381ce03f21dec3c30a020ef287bc615038943d62fd8108a1e700c406485c0a1e314fc29a850aa1df0a7c08250ed8d061812875c3fd062e0cba31ec049008a335a13dc63d04f543a617a82ed05e229e2865c4891d051876865861ca1cf0cbc33185e0a1cb020403e842ea1c70424006820aa1c3053422050df89fe14141df50dd8cc617e2853c0e9214d436e04685baa1b3349c86bcdd921ab05e46de50d386c21742868c5690b25433e1128035008a047c79350cd87660fba865c6250419423e068908ea193035c05a50c781ce03ea862c4a1085d430e31085dd01454306264833ea17f077c0fc50bd87660cf285dc0e901f542e604d80b4a16f17f485ac5f101f542ce07380fb0bde17ec37645f78c4617da858c2b303a6083a854c087215142be7b185e4a15b03e483a810aa15302bc85485e4a15703ac0a2810b0bfe182a854cf630149))) (q (q (ReplayFast.packedGroup 6 0x409a378c27f0ade1bc2982c463260716b42c8871493af4a844eb495f86ae257a980c53113ad438e2ff862921c54bfe04380aca5fb375464683fd1b9537be1858dee81fb17d407e52ed9d3e0cb488652e5882e0ff4972461b8b163f741fa861aa5034bb42289280a5f700443068142a5f312cc0b984aca5ef0fd42358ecaa5eb13147c88fc0a5e711ac7a352f181ce174a933d2671f514bbe1c386c8a0bb3a9c2e1905d1e6d187610d861ca253118c894524f8896493a82bc56b20ad3a7e2b58e9ea0cb144c83252ed85c6054c16e46cb8a2641940f486caa5d7281c50e834713e9026604c80d503794ba628892e8a153115c927504d86fa0fba275c3f3209a164c27584ed0de61ad474a43bd87ce0efc1de90df071e46ac8934271a15209c291fc3f307e22e1a290c521247d4ba619691d6a5cf1c2c34391d68dcf0e1437351d787ae475a79ccf391f714b961d383d5096542b608d90aca5c705340db50ad81ce42b2970c24b059d405680a85948b47115c2d14ebd88d23af296fc3d509154b762348f249fe73fcc2d6509fa5aa11bc84f52db86da174296ccf011e3614bc5ae52d788c63cd230ec1d30c3a07ba96ac52f08de16b2969c52f08e216b2967c531259d4a4614382f925214b4628085050a994b3e29789f4a59b0f9c2a952cb825e044a805c51b20154b268fe865686730fcc19c52c784961662962c01b258916662cc82ce86730ce427584f10cad4b160348104a58708f477152c1809a012c0da4ef784923bda5c1c3f307e22e0a826c7090e061bcc358904ca57f3f4c95ecefd1e0d4aee0998112a5730dfc1f752b7849241bc79c82cea4730e1491c43398b0e1bc437987150e120ce2949c58b0b4e1c5c9498714a56b3e9c7e352b383d241943228298a13b0bec298824b21394ac637986b50865444e2c484b90a52444a957cec50d8d4ab6172859ea25f14cc1c286e0a11b113c89743958a36132a19cd08d0b250c8619c832082a305441ca844689ab14a426a490188da2402955c0d30165479606091e4a55302fc0e2465985de1962953d10906860ddc2a74e998a323a626f5cd1f1bd5402e91f900aa54b10fc0b68446a097091413c904a9d3314bc1c28e9899e3145c90c46c38d8633c2951cec5220948960979224a5430bd49434e978a523a5a94fcff31d491b8e25c852d04121b8a785cf0b0e0d4a76884834306ee152a94dc6b90e0d4a666548e7f07fa395294bc2f305ea270a94ac46f1f754a4e3798f0d2099158e2c48562a52347f490c527d8b1a3a9c93e528f88da409a374c46d205a1ba2943c5311e01452e8a58900a22b14c494747118a621c4284fcebf1d95158e84f85630de63cfc38b9114a13f13e484f41b9a50e2bfc17a89d4813306f40dc809901694a3e29789eea407480c377528d9c26380c1fe8c94a517145c32b52899ab237dc1868dd8a50f0bbc1768a16a50b08c413e528382a64142794c2e11e514a060a98654a4ff029c13e527d8abe1bc293dc14d23fd49e61bb834296571454595525d81ce046c92e4fe59fca042a93bc13d03a1492e1bc83428dcf1b9c8eb523f807e00f4267500ba01648fa81dc4611f7540061f990009d6b145c7f88279048a492c3854cf58a36153c75a84cc99e30bc481d4ced99da33c41868cf4a4eb052c828527392de09e44f446ff850e159c37f524782b2491a89ac449226949c60798184a2af04ac8ab504987e241222afc4f90abe0b3a37fc3f10dfd49be2608330a4db10b4089526b95560bc450750db865a475a1eec0c307ba436c3474273808e010c1395255865a4952934c46b1f75499e79c8ff0a4cb0af414b462b841618ac30052638c12050a90bc2e1242d49860578f6f9ede071292fc6110389052604480c50291497683b8108a4b703a407c514181d2048c8a05259806600dc202525787aa0e9a323c69f0c8d3f5e7eb84c6a4ab101483580f3013e060a764c58d050e3b247d4525385da092c169525187fa354a886d10d20d5493e0a684730881493621c84fb05a5169629285a49a770c3469d524b8c66098289ac473226a487c0aa524988e6053489a524788e647fa922d08f030903be0778104a4870de419e52418cce0c3a91fc4cf099a0dec19e43538a3e0d4a91ec07d00ee09f291dc0db015148e628c86c8923b247445f8209114948de25c82090c9548c62b5832d246248d61f98387087148ce2eb86c6a463443c26344ff89fe14141dd431d863a0d02805c1f300593ece7d9900b067948be18282d8a45b018c34b83dc8c831904333522b86d6473a6d6c1390209347e6d683070612347a6d6cdad061634b2914c3f3087144e6026804b0379402e7d9808106f607dc2664fb3899e44e40fb464f9f660fd4236900b0e290ade15b826f1dde193a913c1590a1148960768110a4473a3c7628f0109ea3cda262c50f0aca1312910c44b243e053c220521f872610fa90ec279048a3f1a90dc24b1f823ce479b52198b261c0c76282ef1e6e13d432b44e18e0613d42705217889640da90ac14d088d484e31a870ea423161425485529ef30fac7bc51058502441274bc5891d2d483e1be8354a3170d6c8c54651823e1942772c1231dc9441e2309106884b0d7c21251eb86da47aa819c56720654676075919ca37703ac8dd520d823a07121e8c52f07a1427e278909e9d630fcc75850018ad6) (ReplayFast.packedGroup 6 0x1e142b6877505021df47da85630efd005e17d8770802b00fc7cc87470efa1d1c3a980150e8e1f1441582450a621d743a385891f820ebc3858f951d6a0e7c750879a802b1d741cc874700261f1c3be875310563bc43ed401380ca0054009801720151f162b4879a8f13119c812475d8eba1d1c3a947718496426a3aec7470eba1fdc267882b0efa09e417a8fb105764ca23aec5170e8e1df43cd85310ad20bd432b47478e8e1dc417a803f1f321f123a3c75d0ace1e2429482f325161d1a3aec5a90e2a170c01f8f990ace1d742c9539b84124cfa9ccc27f1ee14e5e1969390a72b16c498544cf807a00fc29184cea71314749c4539388c64b2496b4599850e16629c8ceab1f223a82364c56b0d91219601f8f9910c947a602291e8a71f0e1c3274fe7808a3f9a9c6c51b099d3dc625b8f70a20f0fd488352518746472a642cd4924a232129c5c3471de91fa63f485210fd51d7628785170eb94bfe04380bd215e4bfa7edc56b1fb54e262d8859ca56b4ad48325387865a3a82330c6612209450e39b84710e6541ee399846f0e7118f631e8079008e085465b463d808630ac0238cb70c7a3bf605a80250046450a725c5f722e9390e7988efd20f5130e28884c29c7f38fc72583c71c8538fe1e783cb1c7d4e161fe90b6a35f46bc37653838816042a9c0c05b00b219c426c537f835a02ca315c62b021141b683691a0a6fb03a4772537b86ba3c9a9bcc3611e4d45f606a917ca3a347442e6537781d2174a795c2411e554ace2b692b2a6eb3dbc8b45373851e3baa771c2411dc54dc60ca9224a5e3126c93b4ef18a263bc28f4c11b25e117ae31685ea9f030d7c8f4440587e210127becf7d1f0142262b29088831b04c40c650afa15e028a9b7c10b0c0a4db63578426a6d703148ce535581da4d5287cc09321f14da604480c701454d76074935ca6cf12642175365817a4bfa9b1c047044217329b0c19902294d7e04980bb01654d7609180f893730bcc4dc535b8ada15a44d2532da65a3f0203fc07f01020b2272fc50f0aca397c7e0534d826e4d329acc1ab05b94abe83292af22093ec67d88fc0a6af3fc4909921ca6ab06bc2ed53538502175a9a8cb65168211ac5b7454d8a06141c2a64f5781be3d5a7a9c37d1ea54d3e6ac8e7f091239d29a6c29d059139c627284e7010531ce7388c73078e398a9a5cc6d079e396a9a4c4a11d0d4d1e73b8e69078e31da9a2cf310705487e034806d085d055690f81550881464601e9190a6870bd43888356a6833a3c9434f3b848a3cea99fc2f31f493fa67f480aea67b10242068ceaa4c3021c930533b824242aa99cc30b1bfd470e159820e9f7301448e146d184123be43688ea71f7145e60999178a66f0bbc88245cba2f6172c90e464b84fe15bc15e864aa14314b4850533584920bec84dc531213549c604f9270a667156c2c9456387e2158a2d0c2e50b414cc675492d2a0470fcc811532f85da37121d7c4b70a1e3c547e043a9875e13b41d45317a62e1c0a996c70b1f2a419290cc56524314cae12482ef2137195c780855b21354c2e28e92aca5931ae438d930aa1430bdc7dc82091f4209ba796c25105bd19962988f2d21421992371c24504f21b8a77cc52b1df13a761fa846d1d3910de1c4843689c315842ac82ef23fa4b242708592a65300f401d82a8a133052c7fd4101a1fe040484c82aa9eff3e0c7bf4e27890e389a993c51904b92b5628783d715a94c3e25b930ea64b077c12a50898a1e42247e05319a6323a7a991cdcb09823592990c0d5250944de0c79136a63f11a42338acea63b0cb478c901720654c6e501847113d94c667c88f18a62f3a3c2d4531591ea11b44794eb382b23aca989c263018e0972988c22509894076358901c9d7f40ec75f86f6a61f144c746530d85e63a92985c2ef1d494c2629882f50b5941ee287859aa05b106483d425789f6095a74ad02d1d291b9e19686e69fdf0f9c7f7530180fe074257ac3f115e94b960a69030a5bf0fcc1968404a0ef039c08d907695eb106420046c9870e0fcc288832d0b1212dc466870720021adc35a8f950d0e1b2434d8e9f075a0e9c2948405044e0dac064812715e94436196910d20ad495692a8400a24b0fcc892525583964b928cdc4191ba945461f992548d871b0c7f850a9a46a3bcc78c50138a0e414a7eac5410a151356024804709a93c0e7de85ee889311247594cdf85de3c0477e905e960f0e247ea4b0589be154a12bc25707592bee1eb838520252bd68a884da919b1c1c887905687070e0c4664aeb9e063a9256ac5650b261c142474ac9878e337a4afc37f23350e0e4af838315f62b542298ac895ab2bac5828af5070e2c1c56a8fd58a5e193a582c38315f642a44af438387062b52570c51d0b623f52519c3d708ca3ae21c1c38307ae2bac2328ae10832122c35f8e8f16091136763904c87070e0c358895f15922bac57085b1089a2bd49348ad487070e0c56449d787160e3497d438395d62b8420c83f10d7e1a644af852513ae1004191845914662bd422f848b07aa0eec1c186dd15aa1ae438d8b059e0e2c1a519c95f08b214945758391160e0eec23392de93af257c2b785a51465257e58289d70e06257a4ebcb0513ae2bec5838aeb08ce3a3c98085a693af2c1c5758ae113ae4a3c57a49d795c249245648f190e063a3c4eb530788c6)) (q (ReplayFast.packedGroup 6 0x1584168475f88c640aa3a7c5290b591c8e93185e48e43494c79f87470e1e15642ca469da32e021c85745eb812a02a2262c46108c627da202cdef0bd6082a19dc58b25dd029e26f854a807b1f2c202833b007a135c05384c520363e4441444c5806e422440b40a7906a00d42b3875f0d3a3e542628866807b191c19d80350b6e00f422a83e70a3e133c89387210a0a437c1dd80a706a24a146bf8d7709a2358201ec03d0ffe143c2b2905b0d9a1a7c3af87f48e4316dc22a83e7099e449c86f823724fd0cee01e874f0e461c8419d84df0b6e3fbc26786eb0b091c8e03984df0f521c863908725251e1c8a3d4c42b085a11542db83e7099e449c11b90df014e020a3a7c7f50f521d3a3efc23905911e761f690108dfb0bbc78087151d4e170c2ca855b0df9101620288250b6e112c0188033183a32a40bd8e16880b1f2c4368567006e00cc3ce905f0e121a6c92c84050fbe1384423479d8ace00dc019879d080a1a6c428479d9072485c3ce486d8ace214401a803320e12146384905e8f53159c3af901720dd00f628a803d0f511f2e13987ca90870bcc84f481d85e63c6a3e5c647103a210c3e588510e3221d417992d290a31b5477c82090f191a8e294834708e21a8a417c2fd1e111ea6018803720d51cf61408f8c8c8f191c428873d10da114439e938910d91e1e1248281006200d499b82ef0cba18cc8fe82628c8f1e1c1c1909b0f520a0401a8033105e0fcc2b792590c8e0a6284dc73d272a21b23c3c73d0e9221b23afc3f324b11cf641787870f521d7c28b8031006a41bc385863304c6090c124838321321cf23c3c75f0a2e00c401a8eab0e1618cc13182450f0d41c634d864324b2158414c4f918a1e3f047c8905a807b1a1c01e505b806a00dc2b284c6a07f03ac0a1502384d237ba7a9c2b324b9004e0098f529ce3004c7385021802648027dcc0131f7105560098154a017004c89a5007802648827bcc0131ef13d760098f5c9e9f004c7a7414f8026053a766c0131d993d7e0098f5e9943004c6504f6180263d82375c0130dd53b760098edc9dbf004c76f4edb80263b6a016c0130059020e009808297e30e8c5f84fe393c209e44b24fd383220c127a3cb650aca3d1a784c2091e113f4660382591add3c2677c8f0925a53f3610a903f1f6f08d42c24fb585c20a92757c52f08ca169c7578a329f6307748ae851b23e13d06009837d1e813eb608f810889d7161c2754c3f809230fa038c36900e13e8e2c590229f0301247c043af8b0e0eba7bfc51121b513be2408f7e84af13bc12b4101804e04027cbc46315d53e3e2b391249f1b144c95947d180921f427b6c50f24313d562b592de9e7714449764ef18a224432724c511246139162339020802b046c00a4e3f81aa4dfa714c21b238d37be05f91688c7b011431e43bd8a3e0ef219cc567067136762b492029a570bcc9114d298b6e484266ec0372315318e18d91ac98c3004c1c0823f1ec1317e8c284871edd005607380f880170e8c8f385dd014a000c0058014987f03349bd4c3387461dfa340c11b01ce1044340915a80e3120c038495f9a7a0c246f44877a62e3f4a437c4df10d51d16033801901511cee39d874490130cb4724472985ea1ca239dc73b0e6611a423e880890d307dc039486599ae0f1c66e482b80d2019c0e8480980a2012c63947f78e0e443c74f47ef9fba3f3437a47eb811a02fc2f785f10bc6181c3099085028a11840e247e98026257a3edc41123391f461b0875c8f9b00c48e847c7817e4df23e2c0bf26e91a062f48681015e002c1a447b3806203242e7479b84720a7c89690ee8f2b04e48d2478f9c4631641e38e288f0b11c447f477f818a46823bec36306d639123bcc26904ce36723bacc47187e099462c477196f6172c50046cb8ada092495a86cb060e4aba3b7c7691a8a0c1c6984769861a37ba3b2c365065d1d860d18ffe8ebb00d483847538242042a3a3c65f1e7e1ae438784390a4313b42cb44cf8b6e4b3203acd2b18660f1c69440738a36137c2664071824e102c2138f8d0dd901be009804d1f1d00fe15891648077159c7e89228802b00dc1d18363200d004e01f801500de0e6401d801310d101be00a807100de01cc03a8809099e3d5401dc03b0a4200543f7879524361f42290c7c7007d00f63858596807700fc01d803d1f5a1d4c29087eb0f9a1e3c3a3886e8ea714847d1878e8e9705b46ec403f802a1ecc290801510ee00fc7cc801500e201bc03980750f2a3d543b4856926ad1d1e12590a08d0b15b482d45218b3e00543b4852110d21e5417282e30f66172c3f745b3a5d21a1481d42738b661474807425b84123be207fce3f18c2318c1e28c5e80cb16cc7f140399eda0712017c2812139005600a80650e960bd43a382450a6209e495087191dde09bc3a982731e763e5c01d8039005e00f401f85b11aca32346e58c01179a1be4112825b017a021c0928e9b073e02942ee85f30c42174407f832b22dd1d4e43782090f991d2e032874705ea005495087190e2a18cc753921d0dde1fa4432874985c6167a3a3c747002a167c3b24747802a1d94172874900ca0bd43b08f1b0e2a3a9c37782e30e95019600a878f00ca167e28e85b10b3d019600a878f05ca00543c785210f0a00fc032877d0b62380c1968fb70ef1019600a878f05c61dbc00a878f0a42) (ReplayFast.packedGroup 6 0x348e6918daf1bda0c2c6975193817e03145f54fdf81ae3f7a635cc6b1cad42be857934b268d463e06180cf189140461e2901097d32d741c48ba297cf2f9c5f44fbd8c223ef41734c6b879e31aa8c5c13f085d461605f80c517dd11de21e84769f7b0b2c7de514b857a17cc9ae4f9d9f3a3772275c56709d52f9e0658be69f3b36242688dd09b33087c6cc4dc1857a3e7212cc2592415323e9918ddc990f321c1868c8e8ef33e8477d47758ef21dd48a58dc0800f047c003515b887a116a8abc04519a9452e1368d82a14b03b496540078566001a6fac13d233130a60228c289bcf04d40784d3b847e2402601c30d18051de63bc8774990334ec6f34c7d98fa32026c5c37306a9348e6918307061a350a691cdc30612348a6c0c4b709722ed265fccbf1bbe0ad46c54d7b82464dda61ec049008e010c61e4c29809230a2640d14b18f6047c6404d69843208546c04cb59ad208941168d7a98970334022811d238a46da3bec0cd038a185430b85d1187e1df261cc0451969308606680bf184230e46254c7d824631f26ddd0a5028534ee69d8dba996b01240238cb49ad335a41138df4984f01146134f87809e08c4041497580863e1a4b5c96b12e9309e0218c26a25b0334896514b824a048c08d8caa9203012c480513599e630046198dca9cd7463c0544c3185660b0a5f9cbf31cf20d8472d4bf386d60d7473542a3846e08f41514be997d230c405e8bf298fb04a408e8c7ca263012c0688082a25b02fc6364be9818a02fc5f45127839a073c04151259b66349c1848dc48f8f31246938c8d0f8e33ca886c123221939f6028836f010539ce73984891cf930a60218c2897cf03040638be6821b039c086510f86da47a2886c127023632ba63fc11d025631fa4c7c04926f103c60788112865f048c04b93770bea001433a832e9307263c4c1510b827a4692262c4c5141d43ee87d8a7305fa274a87dc2f905f62702877caf705d62aaa6d8c363236121461b1831710a1363e1b9842e9b0f03242e085d10bc617748cb83d7014936066c38d81045608746c74d819b0e36041108db09b0f087c11682291b0d36466c8821d1b65439e0ee8ee6a1c704d47dc4c39851e0a4c8a38c38916f22dc17e8896906b0fcc41a400784ce001a340c3cf0d01437e1ae83c50d01436e73a8c1d07463952865cc49078e3742857d34707960f1463450a1844a08a46b2400b86c6002a7e8cfd11b7913c627892929fef0fd47fb92f6a137092428b9333059d41c62b48ea2a0b704ec07087e8a0574164779906ea033145c99a501788ce3a92009c04b002540461ae91929fb303ac1b4886c9f2308b4019812521a53e0e1e3918121f60d2a7bec0dd06ee469a782c48922ad3af62648ee09cef039c8aa4e6f827a10ba700c1e91f8e3e9c82b4df388da1c1a382cd6b0e0937c6140828714551c1638289949ad735ac2318467131535ae4cd845f132534462448d109a630bdc17d8a86994b2bbc22f8af69203035404148ff91fe240448c4ca39a6237cc2448df094f3328c64384891949269e264910a934b1afc246499d809e08d404149979c0649e4706498f931e118c2338a54931f29742368a5693072994530845f14b525de2b5856f14d12406480890892eb432c73b49119c02324c1fe8e108c8b1a143228ea08ee3294c4c4877115c923fe47f891108be241a47fc46708c623fa4b5c487090a39ba3d5c1a1030513563d584d50f6925768a5846908ce23924a7c4a1209913be7c184ee9263118c382c46f12e913be7be84ef173517de260836721050ce653c827f1469019619c899d0e0a25742fb89a505c60192446c4ed0ab210ca2fbc9a70bee265c4c1901b12ed17de382895d1262260c446856706722674382895d134e491c2fb894e927b1c6c2e38ebc8673260c4d3833905d224f44cb862b12d61c144ae83f308c61d7c35c843309e64c144d285258a4a1164782493d934e24f44c789a4927b1c147ec4931a502269241ccd6b1bbe0a4c64847058e0a26944c18567134e0bbc2ca8703268224c22fbc93110ee25aa19cc94f1f2224f438289a526b6269c948895d1f2224f41798339132e20e422e90111d490ce613f82bd134e0bcc19c90170e2e190c3268297212e4cfc15c81d3043607b60f685f7218d405e4d392d512ed1c163a4870512b93e467c8927511193e464d3895d0e0a26947c892909fb34a044ae464b87e6192a169c24b05f60b4a4c7c98f1fb2404638a85c320be260a7ecc467261224c2382d3890e0a115c4ce470595c2265c4d3938908c64b2422c89830e0e25aa247c48f0e0a165a7c8c56713053e3603b82c88d970a043654f7183f20a92784c1e305760a926bfc3f3070e0cb482b88cd1a561b342418689074d34ae1968fd920ad158e17982871a5647f4381859689b715bc1408562801f134426d86d70cf618941a5800f041d352e5fc8d4b074635426bbc2811ee13586233846d173121d606991ec90db04849b7486781924682188c2f306224c32278c4f309e24ac2428d1a30746439a423c0eb028920e60a99130906b1d7c23190188c571d7c231929a801308b49884007843a438c2f380ad000e0024315482983324892412c0eb270502c61e580b0902f0bec83147ff846e0a923fac75f0d72118c2c483f3086613cc27b85ad0de21c523e5c4631d491ea61b891da85a3)))) (q (q (ReplayFast.packedGroup 6 0x34ce6738da91bee37640038c7499670d7c1b28e4693df08b46cc42af997e0ac41578cb2898b27bc2628a0b08de285a1c7cd351a6634e2090c38f0241351e1b683671a8d34fe6a184831a7d320e1e5908498f7354c4368cb098d731ac1e283cb18cd04868868c83024231ea10bc217042a008c03c80b4995704ac6554c5198a236d26cbc2f31eea446a628cde3198a31440038d968e8f0bbc3a34fd989123f62699c485090634ca999c6b125ed3e3603c8f8c99eb137c67a52cb88ea4b2a345ca330d161bd24d7c2f505e626ba995c2ff1c7524f649e8f06934b40744d24d399c16122469c41db8d72076a535c82f14d54ca61ae8f58814f146c0535325941e2e941048aaaa6373e6403249eba63611b423789ea9ddb0bd49438eed1f354c8e17a82f31381412e178852d20954c5e13c824504b9493628b8e8c877f0f9c28f83bea1170d5c833896294e30bcc5384f7785de136a373c4b70dcd3bce2368ff293733da47bb41bd837a03c40dd474785ea26e237dc3f121151386355842685a3138417787470df63bcc168508b8b1a0a042b7908a9e7b14bc37e4b3d8aca2cf2168c2d124993be610482f11e7a3be217dc38b25f50b4e17d82d2a6234bbc7cc84df00564c1619e807f0b0918ee1c4863b25ed4bbe26f80731a22161237cc2bd0df144ce22e82e922654bb67098ccb0816386a96fc07300c948de7e085930a2e019290dc567243546c615e827f05e248da377c2fb23621bba966c95f1bfd37966f28d3885a74a1c75482d2a59713bc70d43c187220f02003c0c1000d4b2628085050a9547f62778e869bcb37941868db899070e3c8868c82a30b087c1148d889aab461405e8c36801f08840074d51823642ec8fe925a9a2308e40fb496b92d63552677cd1119dd305e5fc8489182d25ae4b58d509aab25ac6aa52b583be4572958c089011a2fba6f5ccef090a34626dfc37b1339347e6f58d1f1a7e0c346df51b5a36a00948d64c41808e010c620454f8a06141c2a74d519ab6120c6a851d581d2475492d523ba476008c8a34c03a67236f25fecc0317f948ce07491d526b944ae423912b21092fb61588fac9657031405f8bec91d310241af84268687143c595434191d223220fdc343068202040fd511386da0d8472e4cab824204b46554cc18252047466050379cfe339c2068e669edf03ac8bb4ec98b8e28ca60ac5690ace294a5fbcc1517ed39ce7398d569c1f378c6cb82b3198937ee5518419153532be08f8cae94a3159c2b2856914a135de59f8d7713fd36de28b9112812b142c04a93249aef2d8c54d882f16f935362d38f310a5e14c44f94cf9896e163414092331d41331e6588d4d081a354a629c58d1aed256e0a684448763167c1d844438b863c621d8cf6f206e4ac44ad92b1256a3dbc7078d3702562f740a681890762110c5c68bb113462ddc2b383f11d922ac2221ccc71b6d0ec60a68cf91c2a49ec221908f0762314c8d38e089b6f2e2c9648b54998f0bbc6fd845d0362196466385631c2e1aa406680cb1c1215246db4afd8a522b4e28b932a92b72ba457f8afd12b6145c5698adf08e214bc2b3902493cb279480c8968a593268417792d30e2a3a9c7d48aaea56b4ac446492b111d3222c48c89170a2e4cac29788e8a56716ac38a909b9d4e170c84d51e7858e479a958d2b11c1e34dc2428e14a5634ac47078d3709123822958cf6f256211f21f4c3e907ca020a958c14d03120ec422252afa2d244ac423529b85fe06d22fbc2270bed30562448c14a52708ac793472381d61c8a2f5c0dd0bd54a46298938e9edf13bc7b74f0f9e1e44a2942c1e300e549fe20c8c6e9fcb3f7435c875e9edf11d470a4e95817e3dbc84245438a72150a698c9e91a622b3227fc53909fd13c623183f309e1150e2a1850a9d1739a474584d11b5539061b083671c812ffe5ff8d21018e2fda5ffc0cb018a2ffa486c38106fa154a485c0eb1fc922be74a859109e61c542d648899216243445788891aba22ea931d01913f54986035827ca48f01ac033827c9f7741847dd52318ace499a914d17b1e9240ea911c3231f31488622c9388911b165c4468594a43715a4527521985e616a478d8a12a423146437152038a2a195a900c6e3131147f62b78eb0a3e32dc43e5c01713f9148627082ef08c61f2c96487150866170c29051ed85da4b828f3c2c501051bde78785950e063a3c37b4311857a0c4235fd01d0d7d474675487caa38f0bcc3fa51b78e2a1f2a8d8cea9102d444e287806490bb4c6403247e58a320e1c1f991128f43145c7c74787a47606123adc85d0fca1d6c3c387a097e72fcc8dc4faf96ba2d646ae897893df13144f742659f5e09941348c42a35f0d748d74f8386ba3e0a8d3c08d18bd469618b835b069946661b1922ca2af121c0e25151877246a2892c0eb22a942c64e08463139137d60108dac801703240054c5f819a317a6f6c1231bd937c624d8df4867337c419c40b1818602c2412c12b10491e16237878498ff086c858466585ea1992080c2e102010f0e08d83c2821b046c086438f824631fa190c38f064141b628891508f9b03143e64ded818a4982371c2f10dc536be024915699d3068c3b7c76f22491316262846908c627b266bccd719d2134465b4847811a211a6b5c0c920d9311e05f80cb188d1c163828d6b134534be17a82ef1395) (q (ReplayFast.packedGroup 6 0x52c768842d0856105c2c38db7113206dc93680270202457444448999b6e3b442c390b91202426411b888994a2164c38587090e063a3c44c8ea511123c5c81c8f4691331a6c5288db70b0e26fc6c09351247e10044448f17065a0e1c0328b5b1d1a286a444cd5f165115561828d8b111205b489d855500e6029c80991468aab22fc2c388bb0aaa2262444c8bf060a3b442c390551e5a3fe48a38073111238ec2aac555252240e445b49dd8b3212842db85770aa526fe94389ea91cf0d1c7fb40998b32124c2db844b11ce0bfc216809905fe22d471d88bf917e3ada473c599094216dc2a9858305fe1dba45fc78511cd02660de809901aa472493647859d6e1e1423688e4908714a43a7c5152049166622b85990e9e247c22b844b0b321d3c5d3845510862d8445f8b81157a2cdc35b86b50d0e1a6c4df8b0902960b848368b15176d26fe35d8f3f1f5226b2421c4570b321d3c5c08a6d0ade112c5d383f31f8a2d8442186b5117f4bdc5ca484394da2af48398bb88e9f166422b874f1536112c5b68b3f1086381c5b1474f8b32115c3a789bf117d1d3e2cc844b08aa115c4df8aa9151e11bc94a86b70d761ae47ca8f3f0e36277455c874f05d249d47b449dd950a28a44ee8951162a4e1c55a49dd94ee45ec4e349bf88ae11542258599137e0fcc179909f16162d742948f4d1fe526fe2cc844b08aa115c5938fc516a20e144cc8a0d24222e8a4b0c2f305ea26fa47ac2ef14e1234e4e482eb13b51b8e01582108b331b8c22584571f8a11542cc88f526ea29cc22a84570dc6112c2cc88f526ea16dc7e2856712c212cc1ea83ed07d6234c83f496188ba258481c8d3092c340e45668a870dfe2c9247ac5b70e8e23d453e896109660fb41f588d31679258622e8aea91eb1d1c2db83f30ace23d425983d507da0fac469909f13e2258247ac45d204d166647a926b0b3123d69c787470ace23d479e8ad092c3258455f8cf114f5220e5558b53141e2e9477c8b868dc7277444185b70896115c7e284550dc62c544b393231622159c2c9870b0e061a1c7478b3907aa27b454585a915012a2e2b38877154e3dfc54549ed93824d2c4f64b39896611742d54b158b6e3e64815837707da234a588d32312ce2c4454a897f167227ec1c288770aae3a6a371c9671652266c5a983851556283c3718ba493bb16dc22a8b1516860f541f683eb11a62cf41f9856713e2277429882f5260611bc945896093e33c4c78c870b0d0e47641968065268627c25a1cb15110616dc22a84b3205611748138b3da7063a745838b3c962b16dc22584571f8a115458a8b4307da0fac46983d50ace4dd483fd07f1e2f4dd44b78b33161a27a41c4930f1e2d41fe1c3907f1e321c2c34391d9065a286c5ad8d811d1941fe032897b1efe1a1c3858f1896874dd42db84b308ba2d0a815c0a709be2c14283907f0b0a42647c688d2962b4dd4539cb1b070e2dfa47acac514e621dc4e9459996522dbc5558af70b32283a469cf9900e6137c19e85850056479c68848839106112c22a8967060a16dc7e688f5247a159c4739323209d220e81588829133155444c83f3213e4a3c4724899a62a2bac58a455591fa3adc81c8554910716dc22584571f8a115490088d3264a11bc441934311314c961829039116e38ea900c44b08aa23f44708eb7207122ee4b3920111ea159c82782f3117548065948b6f13362e849cb8f1914c21c2c82a82e11f2a059c9ab9056a057480422e85b7089611541828fcd205648f42b39323209e259e28b851512cd48f693593251b41411691e8ff8a0572dbc54a89fb16d64c8c82245558ace0fcc6c08a87166625bc8158555028241545224f479e8e2dea900c45d0896115c7e2845511a60fcc81c88e1116e4df44eec9bb10862772469d20111a52dfe5bf8a00a523480458d88b71629480644d8515070e2dfc948938296ff2a749008b7e8b3314542b3824b0b314e3e54a856315b94e0e4be934313f10a2e14592fa94fb29f42b18ac0968740e47c78b0c95a32a2c5a186ff15a14dfe17082a6a6fb14c4981537b8ad222aa9bcd36b18014dde0f48d2a83e3137c03992ef0b0a07c403f8cae910711bc44148e78f0a239a9bac5170a2a25ba9b7c2f525154d6e28185070a9521f6950887ca6b30e4c223535783c60aaa9a5c52f22354d1e950911b138d357e28a85871b022e945d08a611336283c99281e927223f0429682451abe0e6c78a53418aea0a9a7b6cf6d159d3bb62988eec99f315b467c4d55813e355234ec0bd0d3930c608f8c30a20712a48814d878086361a836c56b20d900e609580389b6300cc6d845f7806a17da6bfc56b1afd3ec61188fb0990306fc6404ff788d63fda618c21f186134ae2b58d2a801f0d840074b15962a3a4458b533981c60df47a7533584921b22994c59f08b539ae06d8e6aa53706c488f5185853a4b12886c1b70e6d02a606e80a897fb447494d4bf597fa2fd283ac1b12449400e17793449a5f34bc6984fd581d619427bac3c726513bfe71684891c65391e83a83c29b6b14dc7ea4d91a30a3642335c35d069619ac1f04cef99de344a696c37119830edc8a64caf9dfe400c0fb802b067932ae6558cc1195e34b26ccc221131d10961fe84249a7306c43b74d35819a471265fd35905ad0abe1578cbf19860acc6c94c17982e306a2a8c5030aa1) (ReplayFast.packedGroup 6 0x48c07489bf030230040628089228207141478fbc93e3050c16582e6937f0e9465e8619114f06b460147c7874a32f430c81ad0d3b05fc6014619837e0e9465e804d1892186467987c70d3a27c46e9469d82fa30041d28cbd1dd605fc04688a70926376c62f83cb02521a744df8db2914f0f5460084811baa04ac78285530292229c7e847c79892186467980bf037e11542408c8d0f8e048c0e286110bc642144fe8dd30796432c6ed91a909264bf24fec3a5197a01344f8c4a10b3118661d28cbd02da068c601440f8246469a1d2d0d71bb20e946e984a11baa12546ed840b1a4e047424083e3191a039c73b85fb0c22071402d886c87c7059c0be937919e50e961d28dd902fa30041d290d71a4e033408e8dd90902071430886130bf63d8c20791a3014a372c1cc91a91ba218646ed87db07c518666ec8167092633cc7b78dd4881f376404483e382ce33ca1d2d0d71a4e03346ec811d09022f3c5e68c8d01ce103c60081c51dca184430986170bc617ec7b185f10d2a45548b2801507e209fc2b785d70c321a641d28c490096166420b840106c60e8c1f143a5a3964d948cb8087073a0e9474680a2881f323407390d71a4e03346ec8481179e2f344fe8dd50926376c513920d228218448ce87db0d523b942f1840f1ba209fc2b783730bae1a642008c4b04320afc6d9813f226227c2513ca271bb127f686b8d271bb212044fe8a2782d633ca4fec417191a039c066919d1dca10344ee92fc93e3320c62449eda352372a4f5c1611bb127860bd8c0293bb0d446e849bf853e3f424ddced31ac922ee06680bf1ba6004c62448a787320e8c8488dca9107089c1108d651daa3622432c35d06c620e66e8878586a2372a3b0c11d024632f49128c8c899f05ac6ec44cd9ace1d8460140fd81ce433c14980fc895b463c641445384823b6a224c86518550ef660f8bf9090a306a1ddcd151a1e127468b42db85b60eec1de80751f320c8c1f985670b6e4dd4988841708020efe34d87090b250ef603a83bd11762ccc7e0870326662c321dec5670b6e145481c8f190e161c2434383bd17224bcc5ad43bd8d3611741c383f3065a49547aa43bb80ea238416d878520710b6e2b3858700ea48fc5948a610a2a164c3848ba520e62aaa157cf570aa505d628a8a510b2501d62db807502ea15dc0e58fee82eb05d403a85b70aee0f9c22a8fef02ba12b4224847e82eb01d426f85b708aa0ef207fc0ff18460ff4637407580ea133c2db83e7259211541df851f0a9605d428389bb02ba126c22281cb117e0c1416d82a38dfe37f20b4c0db223101d626785b707ce4b2422a83bf01b6498426783e708aa16dc25a842d08564b241df851f0776036c6508237099a0cfc01580291e9e08647c384b106a20c8c2a585270a0e00f4229848124da0a8c805807521322ff40b482a480eb447422e810518fa0abc17488391f8a30f444188a7137e3ebc03a8c2117e5220e6db8a510cae277415e827f110627844bd8b5b1aba2d7a4f0cf8f07122dfa4eeca4b14c23e3c52949bf857a229e52c8a6d136a29ac52442af836a0abc0a581690dfe330a41cc45d05d220e44538951156a271c90e8fa71d41229e6db8a510cae2a745488f8f155520e65148a2514563a4451342af836a052c0b486ff1bbe20e46c98f5319210a8e11b847f060a40d422486ff02c605a415182af1072229a4ddc5851eae12d24c0c05b03891bee04680e70c22184c2f185fb0c0e17c48b486ed0286005437d90c6926f03ac15a810891ef021c02180c50062361c8dc488998860acc61647cb8b3212ba352c3cb1bd916be72386ec8b3b161c92644fd8a2e3fc4909825c89e32ddc26dc4db13fa2a5c4c085af04122dca26dc45d09b62d9c2378b3a89b723dc4fe853109b62b7c5b89281244e2dd44b082e12436195a26dcb7723e2136c527939516e9136e278858d16e2136c28e8b7713024cdc1248f3f0b3a2dcc25c85291e96114427e8b13070e2d9a278cb7116ee16c43e58b7489b70a045b88b7521a21c0c76291ed13f90bee23e91fe812305fc154402f8e9202449ca802f137625949c4845708a2290451c8a3f147a14a478d89370ebe3bdc38a82490d3e1a9475388890ab60b3a017c9bb12ca136c01789de812325944e58091272a28b2048c09104e62b1a048c46726121c5c38a86a11e1a4e2423387d50fae16242288ac1158a0fc42b78f2320b213c4219809101d60a0c17d49bb85e60bd44dd496591762c8c46ac2730fe9234e15e85691ea20c3c27490290ccd22ee53f8b2505e627844b2853111a64a2a3fac8d5164a1fd445d9395164522ee2c789e1137e0bd484c82e1048625947f18517116e22ea469c567161d1fd659287f5164628ec4b28eab0e063a3c53f85a913c11fd651d8b1f0fea234c56147f5a5022c7453f89e105e22c943fa8b0e934b0fcc23189a491a70b2c4df89e105da167c59288d322f60b9451d49bf96462b0c4f08b2520322592469cf3f0e3a3c6c59048bba0be2c3a45bc70f0b921c2c319825d1e120c3a444c45f07ea3c8c20c925d08051bfe87486fe84cb09946e246ff8e8e234a2aad2250305040617586fe81331664249842d094216dc04c8455089627742aa8889020122664f48a45166648744b74101829610b408082e9037a42e416f48899f3201cc05392430a0e00ac84c91468203))) (q (q (ReplayFast.packedGroup 6 0x44f2310c621074a00d437285d1059e107432d8dd50d421e54209835b1b951b16166865d853a36f2320c40521ae349c6f78c8d0246179c2f9925b051e003408786db1b6645d4301ced51ac9082e1af803883b30acc107400da1ae349c0468def001a36240ec8d65041610165148dbc859b04dc08782c88417179430485e70be6435c6938bcf179a323409180e9012e496c8ba8143028a0fcc37882eb2481076686b8d271bde179430485e70be602340f181d9191a048c074809724b6050c140856f057a0bac1878641052907660ec82a11b7907667758cbd056636cc0ebc1370fbd00366c490d71a4e37bc2f386290bfe38a46b2820f197a0b340eb800d01d2082c64681d91b210b3686b8d271bde179c2ff820f197a18a47148d65024604a46468db303b30a7c77541d7a1ae349c6f785e50c1202342f386291b1238a46b28145028617fc1078cbd1ec617cc0a080ab03ae0ba40dd845d0ede0c2460182cd05363bac646809724b60fcc2b78dd9052a060431f8c010d623cd43bf41d7a1ae349c6f785e70bfe083c65e86291b1238a46b286031b2210140eb81d91b7a435c6938def0bca18247b1808d0286376416781810cba3004319877f264e4582301c1330d8a36f2107c11d210d043e107810e865f3dac73b420f841e27aa087c20f19e6043c15d822f8e96359a107c20f074a4392107c20f0732043c15d82191baa04b41178cbd21ae349c1978c01046a3762197d0d71a4e05242428936846b0e641db83b902fa374c6e592fd191a03346e3832e845f043c6ea812d041e0e6410c804521ae349c1178f630efe300411a86010c06376211ac10f01d60aec7d682b31f6e3622117c10f21ae349c0758045025a08642fe882517da3eb46ed8dc5056606cc6c48c49046a08bc05f8ddd1aca0db401a85cc8c070edc1dc8dd31a6a372a107c20f021e01e404083a521ae349c094860318021e146ed89fd0f52374c2438149074627b24fecd2701120e946248c5f147d1e164fe87851bb127f63018c0121ae349c1078219074a1ea40d78dd3197a21948dd4785a1ae349c3018c01021e04a410782bb227e359c0bf8c8d043201e404083a507de374c6d887848c07043c86b8d2714723762107d0d913fa33cc1078dd1021e0aec10c8079010206fc51d8c01147a31245278dd306ba46ec3018cbc949f020403c8219021e37441078a3b180228f462483a523b528f609483a5147a28fe1f78dd2947b0d7447b4a39837e28e251dcdd9037e043c51cc2bb0302359a4fecdd913fa37440b590d9180228ec6ed81ab147128ee65e84111472069c62483cf232e179c2ff8e7702ce323251cc1bf021e0aec3b749fd821e0aec86b8ce8926f34e46ed4603835a1dba107cdd921b2083c60083991ba201240878219074a04a406286031ba60ecc6e5835b19ba1f34679816721ca4bf2301c0c500623744024835d0f9a43cc67985e30c0648b48cb8487147a3122301cdd121960f1451e420f8732374408783b70772374c6e590d71a4e04a4066820f00920d8c01b82190b8219ec66e807d01020e948cf922d085e466a107d11d2195043e6d98241021e180c11c8d65006a01e4040807d1dba362402390d71a4e24dc6e980cd0432083c1d291b90912462c6ea4937821e02041d28cc11bb120e61d28f7c8c0737741d2836b06ce374c7be8dca821f36cc86b8d2700f2020403e8edd1b12011c1208ddd1802043c30189371bb606c40d58cbd19e627f41b38361107127f610c807901020e948dd87cd1ba60e641f74937843236cc1208ddd00f2020403e8edd1b12011c11c8d65006a435c6938c01018a24dc6ea83a5085d180e693820f823a048c65e90a51919043e86b8d271802031411c8d65006a01e4040807d1dba36240e980470482377410c83a51b8a27f46248603021e32f40d781a11bb633cc49b8dd51476083c0918c8d0f2a323c51c85dd0c424dcc8b74a3b86ce0d846e58dd106364652107c9fd189203146c48047074a17043e691b90c4a0e6424382f1041e374c3d48f9c926f04ac1b684852371043e10c8079010201f476e8241047235946c481d3006a435c6938c011b8a27f462480c51bba047415a8a3b1baa45cc300810f126e102c6798a3d8352376a51dc081144f0e948c546039b8a435c6938c01018a08e46b2803500f2020403e8edd1b12074c02382411bba08641d28a27197a047415a820b0c4a18b42e0860306da0d9c8b28dd51b961e546464a27a1ae349c6008a270256048c6ea8c8d01da452251ccc0122c23f44514c17f1bb1289e10c8079010201f476e8241047235946c481d3006a435c6938dc513fa31240d08cf3035e376c0628ddd074a289c30a85dd038a1dfc2428487073237548268dd2944f011c2e890d306da37448a28dd493fb03146c480471bba021c13691830bce18a487e820d056a3e7465e91451baa27c609592da8cfb32341ac837d06ee0dc46ea8dcb25fa37440938317079e10241a490b50cf927ae4f58cf2937f4c8c935437f86fe26721d2cdd9074a263e86a8d268f8f08b44c743a5874a33cc0b68dbc874b0e94646861982fe36f21d2c4550f8e0e943b08457090218648a047c7818a02fc600908f1891186630c8c01030236f230cc1c50c22181c074828f01e605040df809f011227c40c143a588ae0e9465e84810c32068467987c7191a) (ReplayFast.packedGroup 6 0x43c0e284851bb606a40d98cf31b8a300c107808905d64d341564013a1ae349c1038cbd023a0034624803f0026374c2438dd91bb606a40d98cf31b8a03ac0d385fd0212041c600808918060bac0bf82ada07e0ab430541a79bb2069c0be81a71ec60034624803f21ae349c0098dd3090e376c0d483a50f2a44d20d3c6090be23d8c1038cbd001a312401f90d71a4e004c6e984871bb606a467980eb082e323404b935d0ade041c600808910ce30cc7588144820f435c693800d189200fc0098dd3090e376c0d98dd90302300a009c03f21ae0034624810f002604e409f8db30ede32341038cbd001a312486b8d27074a069c0d98cf31bb6376408387a907320edc600877f055a1772083c00d1892035c1038cbd021e374420890ad051e0a4c6b2916d03ed00fe1038cbd001a312408781071ba6004c09c813f191a36cc15b803f22ca37141598d89059a1bb40d98dd10822376a166c0d71df90ade86b8d270bf618446de82b7018a084460042b7840e32f486b920d1a4d041e86b8d27040e32f408e80cd020e32341978207197a435c693800d18920b340d38dc5061236cc09f82b71bb60e942088d8f1ba10b3615b8ddb040e32f40838c8d21ae349c06683a519e6450435487db1ba20dcc8c582bd1b650ade1038cbd21ae349c066811d008a0034624810f035206cc4328cf31b8a483418486a90c2e36cc15a85831b1237743ae89ba820f435c69380cd040e32f408e800d18920e940838ddb035206cc3ca81c50c263d8c4f09134820f003462490d71a4e0adc67981a7020d0ade09c90d71a4e081c65e811d074a0adc600814907461e546e542b7840e32f40068c4921ae349c08780d122623ee41bc8dd11b9610448e990ed2249081e0068c4921ae06b41038c8d1bb21a74693426f881200e2103c00d189206bc6ed90d71a4e0e940798207019a03146e98c01107209bc6ea92fd090a13c2137d0d71a4e043c09a88ba840f081c0068c4921ae349c09181af1bb606b408781c50ede121424381331baa004c6e94207a1ae349c09180f3001a31240d78ddb034233cc30986150be21aac04b82071baa4bf42428dd911d237448d48399077205246004207801a31240d090d71a4e3d8c08783a5026a004c6e98207085e0de489a821183023762103d0d71a4e00344538c48801b0034679874b1b79041e0b28c0281571bb4646400d84de192c65e80eb21ae349c08e8107001a023405f8043021e02ac305860d0bfe17a4892820f015e08446d9829f1aca00d410382151b11084686b810f05760acc6b38d89054208446b2802b219e0d641a2834e815709bc14781410156435c32581b708ba32f40758d27023a19041748107011a02fc021884702860adc0e282cd212a421473683f50bce0a1c32e8db31ace0b0415086211ac90b363258cbd01d602340a1826f020e0b3432e8db2859b0034299826f051e192c65e80eb21ae190417481070576359c15090a10ca2092c15987791e6d0ade006864b197a03ac0468143049609bc86b8d27023a19041748107017e010c30886170bc617ec0579125041e14cc14386030a6636cc15b829f040e00d46b2426f801a0b3429990d71a4e19043258cbd01d604741748107011a02fc087900d1b6619f442381430496180c2fd8611038a1b1431b826f0566087c328917b0cbe1ae481d92f715251b161258f0d1d4e40ec79b917b144119f686b8d27023a043c305860d0c1217fc309912503b207146c482111daa009c6b28dad219e10746ea4603841e0a1c0ec8efb1f424b82166d0d71a4e19043258cbd028202ac0db845d01d604741748107001a023405f8043212a4214736912b07ea179c2f285e30bfe18243088143038a0b346e082871b6607641608d890c42180a325c10701da4aec0838dd902fe435c6b34641820e050405590d70b8b42940da4107801a023486b8d27191a048c0748107197a17142f787eb0c0e376c0a181b1265d17160838cbd191a03a486b8d27024602fc1d2925b051e171484286410bc606c43088ddb038a103c2428dd31baa19f48c345c5a1ae349c646812324b60a3c0838cbd017e0e942e281c50c8206c46ed840f079e12146e98dd11baa0dc48c34641a1ae043c36d876e8b8b323486b8d270246050492d80e9011a02ac3088607028a10c42e282e903760e9423a45c5a1ae023464680e90c22181c0a28389001a050c12586131ec614cc0838cbd1a4e0e945e78bcd1b8a06c46ed840f079e374c6e88dd91a5a30043bf91610a3217148824107991a435c6938141017e02ac5e68107036a0ba437d8c8d01d2435c6938123001a023405f81c5055a179c30580af0286051432085fd0be2025c914925a8c8300341258533028202ac86b8107036a0ba40748d27024600cc04680bf0086449410782871b824d742fa82071df6453c31b42078406081c793801106b20d1418a834f869e3742156d0d71a4e323409183a50be617fc04b925b224a083c20c828f057a37546d981ff827e01fc217400d8282435c69380ab179e2f346f785e70bca17cc2ff8609001a07fc3208cbd036a047410782e9055a323404b925b0c96211a156c6c51b66435c6938def0bca00346de86e5214235943208cbd0bce17fc10782ad224a050405581b505d206dc22e80eb023a182404680bf00861f144238143057a0fd431046e58542)) (q (ReplayFast.packedGroup 6 0x3fc1a785b708921334787928f09b51336235886100d20144025806d085e49fc41b4449909216c407f834f080a406c411434f880a16dc419887b1d7e216a07fc5b1089221542028051009620cc266885b01fe0d3a266c4cf0e81112626685b1089213c441384cf0e691126202805100960d3c240806900a2012c026806d106e209c411842f08d2113c63784490ff2103472c44cd8b6210140348051009601b42668481069e03fc42b8469107610bc93f40ff803e01b4227833d01fe11a4232884881ff01b40348481085e0144025804d18de03fc20c817302ce4432266c5b1080a1334430884b107a3c1c38a85c31e321ff493d844f0e7513362d884050096013426688570e72072c0db814102961f8c41d84710cb1133e025804d03964b8a266c0510096112c1a74405880a16dc40a442383961cca202c81f10421014407440b86ae1d42202c04b009a20449478e45102606fc971873287c73e142cb43db8a2a4b9c2cd43d988c23b2a1d2c52309950d3e6358c72868b3ce42ca409181220a921a0c56f20910cbe29784690e9d0ca66a0815d18150b361f983871fc10b2617185a2856f3bfc6a2422f845e232415b859f27120b9422c8451122a22c444584f111b22424140856f04921f9448c42b7845e0d02156c279048a13f211ac279116d08be48c8749122e228429884f10ace0bd4945888a84230dcc249842e840f160c25a41a781da044a086cc57021a05e463a410d98ae04346268c37034e081c8c28c24840f0134616811d00660434626805118d2013c621804d185a01a403582c9051e005485685f5081a3664638858318f1069e065924700050436027804d185a22241038211034e043461241a7845e2fbc018805118d2007c11a8d55034e0d841ad8c7918ca430403991aa834f081c027804d188630b408f81a701d630bc0b28c56846b05cc63a422f82f6315a103c20704230a3c00e806b258a309414981f71875081e0268c2d009e310c10382110ca630c2108c05118d231b41ae804f009a222438f8c2d082231dc2068c711886087c08f913f187e3c9c61b849b0f860f6c3de420b833e20aa103c05118d20134616840d18e201b4034841126ce31da086d0770219069e10f82b31fcd043e14f913c820f01242fb40ab808e3fd2001cdd90006263a01fc0d924ed000e6de80030e9633ca001cdbd0422000a006c3d91e4d000e20281071802050401f8dd5001a1d8464680e9021e32f400180ab06b20df46e99135237617742ff8207021102ae01f8a271ba9000e6d98c8d01d23004044800d0ec202ac018810f197a000c0838dcb04164684194822f0c1605142f3832d028244d46e983a51f32244c48181a708be376a117c04501d217cc2ff85d126ba0afc084420b8bba082c2ff820e821f3234083803f1baa0e9409a857b1b6610bc0558141007e37541be838106e6374c6ee8dd1226a3e442ee4107980200fc6ea83a506f2041c8c38cbc820f03ac01f8dd506f20c8c0558003001a1d841d290e523161e546d98c8d0612041c087810903b2362410591a107321b8c19e420ba2961772087c0eb011217f42fd8f630be2182430891a1028a071422f8d50820f03ac044810b215642b42fe83f30ade3d8c304840122c2050c9518698800700340838dd90c3200343b08c8d01d2025c77280031bb61fac2438c491f9e374a001c1bf191a03a477280970bde178c3038dd9007e37540d38dd3021e000c044808d18023124068804b10ca06046bd8d67043204fc441808307023772087c00d074a043a103c2c11b66220c2c18ddc834f117401f800d07aa122c7e786c118923c34753808d015e37bc0a181451d960bb42b092e081570314600800d017e4d7c624403f815600fa087d163028902ae00683a508f900fe006803f1bb6102c65e9225081237442428417037e043c60080ab19e63ffc117410f9bb612140068761007e10246e8810f038a184c2f8840b197a48946468417099e33cc04b92fd22a23762087c00d019a02fc6e991b5189100fe6ed8485001a00fc6e8835f0072041e06280bf1802428c624403f9bb612140068dd90ec206fc009803f197a041c679816d0999041e30c8c8d082e03a40558c01020e016c06684231ba620e497e4107882e18640558c01191a03a401c8ee500c24bf411a91a881573234074800d0ec203140a48ee5073246a497e403f87c602aa009c6050bf61abc3088981084d00361d290d71a4e00346248207197a004c6ea8107180203140878dd3007e33cc0d48dd91bb6121420581a70f520ecc6e583650071069e0098dd5040e32f40068c49007e33cc0d48ddb0816435c6938485020e3004062820b1ba100fe0068c49021e374c06b90d71a4e041c60080c5006200fc3048f63002637541038cbd023a01141d280eb01121dfc0a183990f5237441af840d22ee4dac30084851e4e376c0d991db1806371495c837705d637746e593850eba08846468d650dca3622087c107007e3d8c0098dd5040e32f486b8d27021e33cc89a8fd9081a2772087c0131baa0da486b8d270912041c60080c5040e32f40068c490352376c2058038807f00fc083c00d223a312201fc61321ae349c60080c5007e004c6ea90d71a4e081c65e811d001a31240e2876f090a06cc6ed403fa1ae349c60080c50bfa184c0098dd5040e32f408e800d1892) (ReplayFast.packedGroup 6 0x424c05742d3803e1ca40a582f50685086e3ec8b070fc1023e00f808f0e52023c10d873902a60d1c18182d2868f0034033806d0896113c1f742d380a2012c71a8e2318b20f3c399421b811e1cdc00f83f5213e1cca047c01f227205340a582e9011e1f8c3f083f5213e1f62047d139029a050410d816d0b3e0ba400f82d30dd2023a169c2d30f01086e89c801f04364e241cd8347109621541a7865887374e2479f870f0cbe1ae400f800d07ce0b3442a90670ff50b3621b82cc869f11a4409421ba2720ba410d833e868f0ba4168885b106a20ca19fc6df0eb10b36168881e8437007c37486df0ead023e1688844803f007c2db800d10e6218400f806700da20841f785b110f6023c410885708c21862047c44f011d08266cd82b31bd1007e00f8273001a007c1048499092a0104424420990f6082441b801f00d2019c028804b009a01ac036810d0e86133c0db8857028242a440684551042399c1e78e868413007c034806700d601b40e5874281ff1444166408f906e21840288849243e0d1c20c8e5c808301440269036803f218400f808f01fe0104006820908b60ecc1d2420989be03fe430804110ae023c43d886b1f821c0c358883720762082047c00d00ce01b4047845907dd023e00e806b0b4240143b681f70f6e21ac0f48d7c80830034033806d07de113c430801f909220dc90f8f4280371e4c43882090f9d00361a783af069e20841a7800d01fe014400f804b00da04347168e2506ba006c64d833f07320e6c19e8e208037023c147800d01fe38b40288e2506ba012c08680c3009e36840268ccf00360d3c0348067008201ac03680330d02046c00a8e3b0bde17d42f186951b323c9c84283e107be38f410e821b1a063e5c0018e3725ea14dc21e80a71099023e00680ff1c5a0144712804b021a030c0278da1009a333c00d834f0082007403592c5193600cc08d808f1eea086c0fb8d70811f0144712804d199e0d74025810d01861a0471d808f079a179c349908507c2340c7cb8e37087a214c838879e879b0134667811b0066013c6d080ab09be38f219fc0c307be1a3c34885e31ec642148e58d0302c6303a047c01f00da327c6b8808f067e3882047c04f1b42086c01a80511c4a012c086804d199e010418b808f258a326a1cdc3a31c6e05f4607408f86ba030c08d91e900c63dd42b386831d460d2a00dc34f001a03fc0348051009e010400d801f00960134036810d103e14749568405020a327c19f8c89075e333c7168da11c4a326c6b88e2101860d74073811b03a6086c18b85d300c617347ba85bd0d060e6c19683a1011e0d2c74b886a875f0ebc17a877a875f1e5c17887d2869f014407f800d00960434135840b069e0ad41368772869f012c0868051009a2b2466c43438f2e0bbc3bb426b9c5a0f1c712400d81fe0144025800d08ba42bc410826b102a119c408426b88ba2084408914308da133c409400d8686003407f887b1042147420288371e961d24139886b10e620343f888610a2214ac3b6858d04920f5c373400d868601a4033806b00da1d0c1a1882101fe102c0258051215e067c6a7912d035621cc392810d008201343cb820504d608241a78cd91cb6343408e820f0d520034300434f90e614ac025810d009e0f1c1e6834f075e21bc73c440b80960434028804f1b4a0f1c6d34405a55a007400f900508b23eca1a7c3c709a2369a1a1c2e901fe0144027804b068642bc7348dab09b6206c26887190e2a3a2c7ca85c309be20641a78fc1103d0d3e7a587f31d3e203a1a1c0ff069e3d2c03a840500ea0d0a1a7c34f081610149c4845108e9102e1a78273103e0d3c139880505d203fc00f806d0816112c3a2833d21b5102e29788551fe620ca1a7c2e909b61c542e18f0d01fe01a4033801f00d601b41a1834f1f820cf47cc884d10324a54416434f80a20ba426d87150b86007c036844b067a3e647e08e67107e3d6c43140ff81fe16dc224840b06870d0c174845d0c320d3c38a84db9e623c9440d434f8b860d3c1ab8754869f170c2b38591069d0d0e1a1844f25ca1cea1a1c2e9003e01b419e8f990686117429184db10362104418880315f6218a291c821109220dc4068afb10d5136e7988e910e3620b440088191d9220fa1a1c86110b213c41a185671e39102e07f85b70892148c034806703a214cc07f85b70892148c26d806900ce074422e86030b46206c79887150b86102a2d1c05100961e3c17782f50b461c0c7478f311e0e21022d1cfc106ae168c3bb460381fe01a42db80670892148c0e8843109b6064c028804f00960134439884910420d1c3c78da319aa319c72b8d0b04da030c95744db80d2019c0e881bf08ba007c0368533089e0cf47cc84db10c220344108ad510d5136e30184db101e208c49e87f88c07159c301885910861ff2301ce4510221fd456a883e8a67117429986030c33215c4108fbb106d180e2948f310dfa1c542e18fc106ae168c3f190270fb9168e00e806b24ea07dc96f453390a6206c41887a10ec5148e22e852300d2019c035806d0e861cfc79887150b860d5c393452388ba4b040a0814d0296148c43986590705148e0a0845d099a215c3f887210f2d133632c8f310d661f8a224c5b701fe16c4202c83310f621c442d845d108a3cc438b86a108324e2c40f434f9fe21d6207fc5b1080a))))) (q (q (q (ReplayFast.packedGroup 6 0xf5425f8eab03fa03fc0ea86e10a4e07ac2db8d7283d744240f58b6083ab48d4124814281ff1ac491a83870b1603fa051c0c900621a542ef83e101460f241e286e10632091c008408b897e12dc2c58a4514a60e1c288897707e60e9424083af01163cec74f8fdb0986032436386cd06d21ac434f92351eaa0f3404480e924b617bc2fa86070d2a177c05183e101ff0f240a182490dc1022e52283a514a6022c25f89770e1614444598f1901fe29b2045c4d714a6144419683871f2a1a1c82b83a720d6089c064836b0676022c12b90c303a90cee529832d0a221a1c8358387074e03241ea83af090212fc4bb87b10f6a12dc19d852707923e4c0f58a6d077e0f361f9832d1eaa049c20043af8a22294c19683870f621ed425b87070fee400446686b70d6a1ae426b822706da1a1c34d870d074e41ac7aa83d50192049c2e6861f03aa0cec29381eb1f8229b20f5c5b50a3a152a0eac1d504ae07aa1d2ca4514a629942d98a4a81ff294c196838708ae16dc0e580ff08ba1c1c80086b7082e1a1c92b84b481ff12bc258841707aa03fa183c24905020cb49c38e010c8a1b1c18392a285ab0fcc124828105aa197c35c84388737125c24982d2870740e4461428593a20a142d889d9139e0e944ea89db0736119c3818e8f26890a1649283a513aa276c233828513b20e944ea89db08ce1c042948382850b276c7a59389261611441c189cf13a614a414243a5874a09cc4ec43a5912a27444e689db1e0e1c542e189cf251e3c644e9924913950e6e2b38ff112490d4e2b58fd708010d3e0178b2e868f1c4c3af428587e612e47988f0b0e2e1c543ea87d7145a3e8c7868283050a41644eb843280370f5c297801a867f04c4880430385de0bd44e742e593be2c6c1728b170a5a0bd458c8f010e2a170c1ab896285cb00bc58d42ad85ca2dbc5b6897f055a498c56e42e5855a2b745b782ef06060b94526897f220a3cfc38e8f1b16d50c0e19f897f0a2e0ab456e830316dd0cfe2cf8b6c855b0cfc2cf897f16da0ab44fd82790a2e091419f8b6f05ea0d0e45b8356855b29341a18b6d0ad20ab44fd434383c607a40398b68867f27ec5b7853105c229344bf82791ea22a52194c56924050c0e00b89fa801b00343e542d3801a166204cc00d01310b460069338859b003482d42b9801a4b0a14bc00d23cd099600683e884ab0034893421b801a3caa105c00d1e8107b60068c6083a700343f441d1801a3b8a0aac00d1ce1053e0069020821b00340aa40af801a401a047c00d1ef1020e0068f4e80db00340a7406b801a3b32034c00d1ebd019e0068ca080a300347b0404f801a1baa016c00d0059013600680828097012c71884891c55012e2428e268083107c0e0848c803f0bb417589bc803b04740958ce080331afc245400d803a0064034800d003e072c39b401f80960134886400d801a01a400c801d00822114411801f0096013422e849f0e6e11cc0da883b05d2204429793028083006400e8069001a0104025804d0956127488640418a3a403c00c401d801a006400e801f008211c400c800d00a24d240274051803e010400c804d00d2012c02881b71e0e1c542e18735001a16d41f387411e321cc2028c01f008211c400c800d095212ac027c051009a3a0c99e8e688083006403480410846012c02681b70e65010600c800d003b127424c84950081006e76185a680330064006806700da48841f74019803a007c3e782f300321ebc4388f1b0e2e193400d933e803b0064035801f003a013c3d6879905e63a4443487a6809f007c00c804f001a0f542b4808f0f9214a43de8469204a13b41e887be811f007c17988d3015e023c88d852f1035023e15e827f0ad21c5c38a86430c9a170c84b829705723e94755905f1f82023a057c2f311a60af413f85690a523c6c748928b1b2e1c5c38a86430c9a170c84b82971f4a417c047c22303a607b2027c7a50f8621643c192191ee64e6a00cc08f00321d1c00f40198032023c00680af0a7a14140068051009e012c878853905fe38946d08e3d04ca13443c540af8032023c00f810d0fda1ee43bb85a90e2a02bc3a6410d821a0a1c84e85630f2504363e787c30ee6148400b87c10a2a0d4c3dd4019811e006400e8254815f170c1ab408f80d2023c033800d00da40c41f7408f80d2007c025804d011e117483d84c5036e06fc33289310eb1023e033800d00da0fbc1cc806920a201ac13e82e105960a3c917808f041602bc2a281d11b72043467d41d180963152086c051009e01340868cb719ae099c3c5410d811a03ac0a1860b0c1a17cc2f485df002a47948e58c8b02de2fea057c04f009601340868d19000636ac675808d0e464792047c04b009a11d40db406980d202bc0e88473011d07460a0801f03a21ce40a588130fc620ec1779331067d07460068069015e126424a849d0606003403480af092a12740d5814b003e086c00f82ef1c6d02be057814b029a01a422e8141003e074416882cd0fc6196442a42cd88ba0b343f684cd07050b36177875f0d720b32168c84b0fce0b4442d41d1a71205b42cf40af80d211ec047c45d0282007c21e81530e5619649c4874080d300340348067011e06fc0ad816105a602bc0c8910303a212ac181c0410e6d02be028804b009a0ca464c8e35199a388c62c8087017a039c08d8411079e) (q (ReplayFast.packedGroup 6 0xa0e1bb8f5d01c241e40c68bc3043204c402e8bcb097a12e40cb819517a62ef4060826922d2179c314867f041a2f241198dbf17a20a0c5f042938ae62f8a02ec05d04df15245f14093847a0b5202ec05d177a010c8528bbf00660a4c5e28bd906322f6c2448369019a09bc5e8805321ee014c8f585d117c2089410f8bc71d7a2f2202ec37b17760a4c5e2826f17a2024c71f805c86f742941498bd90632027c1bd8bbd0712045c0c14389a14a1eaa1bdcbc5214a2efc5ed84891bda0d4e1e38326867712f425d811301ca16e492f431984de2f445ec837906320cce2bb8be0863304d402984bd097608b41b58319178e08dc026890101b62ef45dd8043006243cc04385b901ca044a18cc22d1bce42945e18bbf1c9607ba149c26f17a212e425b831917b60de40288119046e2f245e39043214a065c0ca8bbf17a62ef4149826d0c390c6606f813104de2f445ec805306d20c647c3804d1792086411f8237008e2f845e38283006a1af433880630f66030c5dd90f917790c6609884bb06f60dbc5f08bd705061b5c33d91f726c22f7a137cbd9097612e4099823d063201bc73e837917ae09bc5e2818d1786447c7c18195177909be137832ba14a2efa137cbdb17b21224066823d00de0d6425d84b906562eec1378bbd078e19aa137d0a317b62f6424480cd035e09bc5ef432b81e62f6c5ec8489037e027c1958bbd0f5606fc0998ead03050cae1e38dec86332f6406f80d501b62f145de8bbb06560c645ed432b810e014c25d84b918be2f7c8c68bc31f060c9e1a88bd68633036c5dd80d5177a037c5e280bb02662f6424490a5177e1a945ef8ff9051e447c0d2914117850b561bb80e300dd0b2626c8be085330d9413141ef897a12dc14981ee850712e425b822d06da1362131c4bb096e0ff4199424d97a208c62c18be0823f0df4862411984620142059c0cd01962f645e582310415017e10e8221179607b45f0405d86122f4a02bc0cd22ad014e0298bc5023a2f040918bbf0232069a029c053031a2f0408d815b177d014e0298bd1024a047c5df90a51781014e5e181e7177e046c5e0812717b603a402b8053097a12ec1268bbb01b2017436b85b9011a2ef40ca80b280bb160c5f0805f00ba097e25c84b709b109365e181e7177e049c5ed858317c203a402b805300be017425e84bb097212dc04485bd0db21362123c08903fb05bc5dd41eb82b62f0a0f3c17317b902ce05980210bb503d607a8b7a83ab3c0489985a681ff0bbc1248e988117022c03a80f78116488407a80f701fe292c5b08eab12f503fe07a80f71f820e2407a83f3096e162c5d883d90d6e26b42898e8d143d03de1f987030d6203dc5d883d916c103de07b897b0e061ac481d89a281ef1c0c358870b096e03dc1c4903b0b3a285a07bc70b0c66292c90e89f681eb12fc05180f515ca294c2b6850f0502280417692c681eb079c52940a381ea2e02045c0a3011615b425f84b70b1603fc3b883f303aa202c403896f159a144c0f48281049207f41238fc7262608ac0f580f720820a62123c3f3048d07ae12481e90a260fcc2e885dd03d6098c123cc530c6107ae0f580a483fb0fcc1b6836706a507ae044838d05a9075625f80ff0ee20fcc04583870a220cb40f581d503d24e5c9c388cd1a561b3422e84170d120e9c12383d503f9091e67c8b0883ab12fc07f8771065a14441c380a3011615b43b3876b048e07544d6424781fe022c25f877104e607ae0f589a30b6625ea0f5c51103d235fc1838afe81ff03fc0f58749166d07ae4b7808b097e3aac3858633113103fe04580ff03cf26243a48b811d561c2c319921d140103fe051808b01fe1d9c3b581e70e9226b20f3c32d0a220e1c2b681d58b2642a438587091f2a1a1c34d9057075a47641e681e701120dac0648f8881ff1444045856d272e07a49c38d7f1c923bc436686cf0282027c34f86350c923d5490e909701e6287c171818b08ae2ac2051c08b014603fc5c0932d131103fe05184bf01eb1d243b840a381ea028c045843101fe0b6c59b40ff8a3a16d416481d481eb028c04580f501fe0ff48448b370e9207564b786cb159903fe04580ff0e9225bc39e8acc81eb028c0ea8b2f0116201c40583f30ada25bc28981e920ca0d4c36386cd0d9e0cac19386b10b8e1a7c31a903b0866100c27d838d01ee03d4246848b019a0f7c7ac86930d2216fc7b182830baa468c10e825e83ab2cbc2308b0c81ff2cdc97a81e912dd028e1f9808b0ada12dc2c58387065a144479d87f71d3e3f6c26186c70d9a0da424186b10d3e48d47aa808901ea03fc42f80a30c1a4d4c0a140ff81163a7c366869f1eaa03d479d86c70d6248d4044832d07e615b41e686790e121fdc7ed83870986120c1ea8369082e117406480310a2212dc2c581d503d63aac0fe887901463e4c30680fe83fb16d480441eb9d3e1b3434f8f3b0d8e1ac491a83f30ada0f347ed838709860da4064803122be17743b585d083ab022c74f86cd0d3e3d5407a8f3b0d8e1ac491a8089065a0fcc3fb8fdb070e15b4261848306d203240188511096e162c02a80a30c1a07548af85dd0bc21a5c1f083c9078a050c3708319049a16fa0eac58b096e0fcc1c3832d0a223cec3fb808b0ada130c74f86c70d9a3f6c1b484830d3e1ac491a80891eaa03d402a80a30c1a079c10c86790e12) (ReplayFast.packedGroup 6 0x17342ec936904ee4d92031c043097612dc0598bd9021e2f14070806306620e644a78bdc80c702cc5ec837d021e2f1409e80e1009a08640318bbf06ce0d6c0788be117ae189c16691910c3e2f440f78bc6821f043c5e8858117c5043e0598bd9061a09bc5e540b3808600dc0008bc1008a014c25d84b9096e0d8c19883a317ba2eec0598bd102ee2f140668be30afa2f84116922a816712ec25b804306c60cc41d18bbb17ba02cc0bb8bc4816708c406684b7006e0c8c0008bc1008a014c25c84d724560884115822717922f2c7d88bc680c7010c01b84bb096e01645f083670662079c5e2806317a2020c0008bc1008a014c25c84b705a22f2c11580cb239d018e0f38bc5097612dc021805917c20d9c198830d1796018c1378bd8815b059c5e1408397b2018e1d1805d977605f45ee40598afa2f8a021c6770cde198c31685e30bf2010c1ac806106ca0d8c1b3835b17b62f645f08bd700b22f2c02e8bbf00c6035c06e8bbd17764d941338213179101762fd805c80c700045e084bd097204e40e8899d17a2470c5e4405d80022f048b28015057a160c5e8405980860d9c5f083630a8e2f62021c043178a19bc2fd8001178201745ed8059177e04e403180cb019a02cc0568bcb17b22f245e182d103b22f42031c0370cc601745ed80011782011402980630106043c5e5408380022f0402280530cc600dc031821900ba2f6c02c8bbf027219b41058bd901062ef4480838117c24d8c11383a51791020e02e8bdb00b22efc09c86730bba19bc33d803701062f5c08b80db24a22eea041c4bb097205ba02cc0370cc6010c5e2805d17b619b4309866f0bf619ec0008bc1008a014c25e84bb0972039c2dc805900c604bc0878bbd1796021c5dd80db02c62f44168808317b20dcc5eb816f878e0d2a0b1c225043e2f1c8738bc880b3010c5e286630bf219dc31180011782016406580c5019a2f2c5dd8bd905a200545e8828f17ba07bc1db923b178d04be0008bc122ca17e4022805300c6043c5e5812f17a645f45e1935d241a0a3c15f848103fe2f42097c0d500022f048b280e717da0ad45e88bc91dbe3b545f08227178d043e114822b049901760218bc50cc617e40008bc100ba2efc07383fd2411036620691a4815b03140b18bba80bb00dc337805d1786017e0b38bdc80bb00045e08045097a12ec07585b9010a02340448bbd1776034405a40438cde00dc056804317b60ff402e8bbe808719dc31680f10cc619bc01b80011782011402984bd0976010c05d80df01a603640318bcb177a2eec02f82290446021c5e48bd1178e16e408780e7177d010e08a8bd9027a19dc31680f10cde19ec01b80011782045c5eb91d317be010c97841178cc619dc0008bc1008a014c25c84b706e63ee410c80630186033c5de8bcb1a764e045f0411586fa12a473740f180022f0425c836506c60d9c1ad8bdb17b22f845eb813d01c20dfc166919101632f245e88c7f178d02b633185f900022f0405690c7177d02b6337803700bb00045e08045097a12ec0b7815b17762f0c04480eb0b71010e0008bc1008a12f425d8193033a2f0c5de80eb05a90006195805d031a2f0c098800117aa00dc25e84bb01d202b40ca8bbd008602342dc85bd0cde179414c8bdb17ba128c737811f06e62f648c08bd6815b41e402ec00117aa00dc25e84bb178a01748528bbf015a2f7c0d781b1034a2ef45e98bc3008602fc04680e925f616f42f282ed22d102b60568bc5090a0452056c32b00ba02c45e181a1177a00045ea80ad17b60d945e2805304c619b430992a8816300045ea80ad17b60d945e290a5177e0ff413190dd012d02b602e8bc500022f5401b8053026a03c45e180ad17be06bc5de8043017e023419d40ad826a2f140008bd50482014c25d84b906b62f7408f8bd900ae0f148b3861080bb2f149128bbf00022f541498bdb06ca0ff413186630bf2025c08b8bc28003000483c805d17962f141868bd10aea2f8a000c05d179600040c681a30159000602e8bcb00022f7c0cc81b1015b02b45e24001978600045ec80b117b60da4241812f17ae08340ca8bbd079647841ee420d978600045ec805d178a08340d68bbd081e0caa106c0ad179504be0008bd901622f6c241836900a612ec8fb84090cf61a9c21340b1826a379c5e180b1034e2efa058c0b1178a01745e5812f011a0832097c0e901622f14019800117b2014c25e84bb025e2ef40d78bdf00ae18442dc8049048345145eb412f80022f6402e8bcb081e0dd2058c00117b201745e584bd097606340cb8199032a2f0c5e98bdf177a09a4021808d016245242f280e501da16f40198bbe8003000408ac29317b500061bb805d17960a0c5e28115025e0004120813306310906912804d1d5a03740c1412f806600c45df8bbb025e0374026400180022f841b6805d179608ac1418bc506f608ce6318bd680030a0c5e2805d179609040008bc904662f5c1c4837b04460e9676a8bc6871312e4323437b8092032c02984bb0972170433d834d08120dd65ef81b10159000610e800084830d7c5eb823386360dd208ac05d17960a0c5e2811504662f841208318846708641b68001179208cc18cc30d17a100060658053000208365de81ad015b0c2c5e94001808e12f425c8267041a189431485c10bce0004056411580fa045216ac08d0b71))) (q (q (ReplayFast.packedGroup 6 0x451469e800b22f233f494d8dff010e384c09581c50c22178c02a8c57011a408c8c18dbd1b3608f489092ba80ab06bc8518554801703647028d3d010e37a4094810f1c26014408b81af06a246d485192251c064a347068c0701620154005411781b238140878e1300a234f4043913f016241d4966410f81b204268a28e0481e30c3400140d981e237a406c918d19fa429464a8d3d024604d40439141038a3efc30886150bc63e449038e1d1c1a0e0411d9181009a0c3462b80d51b7903c606c918d19fa429464a8d3d024600cc09a8087038a184430b85e3240e160c7068e1d230230fc6cc822b18ae08646cd8dbd23ea240206cd0a51c260d7c69e8049010e3254058917919fa03a494d8ee5251a34f40438e13025645e467e81c50c22178c6ff911f035e315c8c090231c1a024c6de40b1992a384c058928d01b2017e6f4822500bd03667098c95006634f4059c12b237102c669e80331bd20c346de812b1dd237a410f82251b36439c6b7405f80be35ba056cde9192a00cc70985471c3a08b42e790690ce24a3493c84bf09b9021e06280bf180e470462b408383624b32028c36900a246b4706407186be01448d68e0480c734f46f48129006617342f885c10bf604d466580e7002a332c69e8de902520af4084405f9bd2087c1168d9b1d7a387202dc04900af0d4470240059c1a301c09d80df0cea001470e8453043607b47028e031c260e8c8758c9500a705cc70b40058cea17a47068c070192013c0028d6f00a6015c7098c9522e6332c0ad8cfd0112016c701836f1c0a46049b88c5680b7177c8d14005980e3834027805b000a017614f81d680b7177c7068c070192013c02e83791c060e8c02d405d9c0a08f402e8c95053e403202ece131c1a301c0648031024e36646cd8e1700ba058467e405d8bd246049908c5680b7468467e805982c2385a002c675019232541ac837306de384c701928d024e0e8c19a8765097e00148b58ee10442366a02bc6750192013c1ac80531c26049c3ae80471da2366a029c35906e60de47028e03062e0e8c937405186be0d94702831b1c05010e6b590ba802308dc028400180ba0a4c5ed80d900022f0402c8bbf01ce00440218bd509021d4c2fe860500a62eec8ef80f106be2f5a029c05300022f0402c8bbf01ce015c0088045097a12ec2de8089010e2f0c7ef8bbc80a70174240829317b600045e080d900b22efc07387530bf61844302805303962f140e2805b01e101760008bc100b22efc073829317b603643a985fd097612f40008bc100b22efc0738057008a16f40218bd500220ddc7be8bbb010e2f745de83b323b501660218bd500220ddc02e813900b22eec1da80dd22fe013202cc05f00862f54008805917c20d84119405980b2017202fc05f00ba015c0008bc1008a014c031862500e22f2c06385cf0ce20ccc02f825e80e3017409c804317aa00441bb8001178212e416880e304163e1c11b80b080c7017c02e805700022f040228053097212dc36b85c1018a031c5e28bcb03da0b2202fc04317aa017409c80110432082c5e582290456088c5e88be1178e13243cd405d8022010c5ea800117822f6c06c8bdd23ba2f5c1af806302e61a0c5e28605224a02b2008c01100af00cc018805d177d00465ec810f178a03340218bd500022f0402984bb00222f7c24381c50c2219ec8088326802301c45ed801109262f72008c057002206a423b8bdc80af00445ec800117822ef402f8bbf01ce02cc0438bbb02d62f72008cbc3002202245dd80570be218240878bc500022f045ec804317aa01c45ed837909ee155c2ae8bdd077205f48d48bbf17ae025c041840108221a645ef86b11d8a124c219918b028e2f44184855e80af043c5e2800117822f64066807117b6010c5ea804500a617f4107835117c62f5c2c0835d17a20b042e64011821e2f140008bc101d6011425e84bb0b7a004430985fd0c1a083c0878bc500022f040758bd900a613dc2ae84f900ae050c0a28f371e9210ca087c04317aa01c45ed837917b200045e0804500a612f425d813d021e2f0c0758117177600c406480890b7a16e42ec812f177a034c02682190b9a0d748d091e117ad04be0008bc101d602ca08bc17717b9043e0218bd500e22f6c1bc80011782043c737849b17be1044193410f80022f040ad8bbf01ce00cc02284bd09761bb42fe85bd02ba2eec04391371779020e25d84b9235d01c60418bc517b201c45df80011782043c07581ea821f2f640418bc500e22efc06c810f02b6091c5e1410f80022f0402284bd09761d4c2fe85bd006207f2059c0c300862f540008bc1008a0d4c087407180862f540008bc1016601c2087c4bd09763fa2038c07117be00045e080e70066011425e84bb0dda17f42de8bdd02ee2eec0438089177a21d45e14071800201c45e040f180a64db206cc04317aa00045e080b3881a0c9a041cbd9091203341b4804317aa00045e08053038a184433d832700c712ec25c840d0699010e25d84b70086018c5ed836505320cc45df808300c62f6c0218bdd05322efc0008bc10972059c5e180eb02e603645eb82d3016503668bb90ed01b102ce021806317b60a645df84bb096e0d94198839917ba05cc5e280011782059c5e180eb006e011402984bd0f520dc46968bbd07de2eec8c9808d01c616f42dc8bcb0bca) (ReplayFast.packedGroup 6 0xcc0228de91f7e004400180cf04523c9c8e2836b1c06269c70e405b9d8e43948c5827d1acd015e009837d00ae385c02d81bf1982060a02dc1151a79015e02d805701c237c202bc37d085e462c02b8e1d0a8e359a02bcde91a7a021c0098c950016332c022822d0126018c701836100ad016e70b816b180e386c0b0805b241e3812049cde9002632540058ccb008a0d9c116806280b734f4062800b19960df40098c9501ce046c019841122aa18048c58de91ace1f1c2a38e1c80a7084c6cd401380a6004a013c3511c05004e00980270736385a013cd3d0026117402d802719fa385c0be8c070126384c7d5800b199602ac20680ec815702240058ccb023a449485585fd08623d8c3bf83992651024e04480c50062002c66580eb1c26047402284f10292482c9b586a9038a101c20d80930c2246e47018607073e0c940a281430b7210cc1248287040207940ed40939c26002c665840d00ad016e009805b0926385a02dce171a7a021c09c80130016332c08e8167042233f4702842f0f2a047c1ac83811c06383470e81071ade15ec6f4822d061a46ec6de8169180d004e69e8e1b0026120424384851c1a384c1be8049827210ba009cd3d1c36004c70b800b19960474022816719fa05f46038031018a07143ed86a90c2a381402485d1007e3874116805a809300fc70e836706d6380c6318e0c807f002c665858304260822009c00b25da384c69e800b19960474009912519fa009e0b38e168017429407c8c95007e34f40558e130256012401380930016315c95485bb1dc9002e005803f004e01240558109096613c2084c0ab007e002c06b8109095e115484791f903050426024802709e103e601f80bf810e34f2055c049004e024c01f8d3d026a410c8528de70226325467e80e502463a547728c57019a032c0d68e0d1b7a37fc168895e809300fc69e800b0092386a013c03f1a7a002c70d80270093121c2428e0d1c2e384c09a811e804f00fc69e80f91c2604d405f8ec721ca10bc871837906fa0e047028e031c1a38740248037022602ac013877d045608846de8ee71b3502fe07c8e13228a00fc69e808701f2384c0498e05017e38341ae80ab038a185c34a83e0817f03e470984a101f2384c8528de7017d03e601f8d3d0256105c049800b1c3642949468e1706a238141af840911d21a9c356867b0d2a0d2418a90bd1c1a03341f040ab826a00fc69e8123034e3252049c093007e002c70d80ab001a176c07c80291c1a46541e28e0481f3429401f80ab012645c425081868157002c70d80ab0342315c1e583cf1c1a03b68fd8e0481a3128470b40ab8126120401f8d3d214a32540058e1b19fa03a405580871dca02fc250928d030611541a8908f1c0a0f3c62b40bf807e061a055c03f0126002c70d8e0d09660f140844093a14a325401f8d3d0016386c055809319fa060c0c380e9017e383406683c507963b947028c5706a2034494690e521c502fe64a80871efa3304772837d2519024e049814d259502ae01f8d3d0016386c24384851c1a46247094093a14a00fc69e800b1c3608bc24384851c1a385c709837d198245c40c14087818a02fc603911d18ad00e60668369007101c60ca80b6807f41e40c68cfd007e384c0058e1b032a065c62b8dff00a6385c0e580871c1a03840588c9501d2384c09380fb0be601c460380ab012502c694680ad86ee4332055c08d0bce182c8cb84610289024e05e8c9501d2023404985e70c1645a417681428127384c64a81270be61aac07d928d076623a48d48e04810f120c1b480c3079642142f6869707c100fe01f806f8946385a028c177180d00fe09881132086063467e8071180e03b464a8131032a44fc62b80bd00a242142f3803f00b715ec6f440518016386c1e78108807f00cc15d8125012617441ac842e8017002c0cc80871bd201bc67e8051093620a464a81251f96381402492071c1a024c02d803f180d024e6f4821f044a366c76a8d6e80b736c48858e0280a3002c0cc805100b6301c0648e0d093e0cfa028c051180e016e038800a80a3021c6f48e13025a01bc67e800b026206640498e0500a20444414802901ca32548d68e0d014a010c1d18e0300b6017c2e940a586a24a32049c06f19fa022401880871bd2384c096800b033201241af80931f023c9c2e785dd0bea19c405283990156489464a928d22ea496c6b7828f212207ec89e8e1d097e366c26884d88157021c6f48e13025a0d7c018804901263c9c2fa806f19fa002c0cc90bb244a3252049c06f19fa02240438de9001604c40cc8229045a489402f8dbd1c3a01540358e0c810f002c0cc911e8107301c038c1771c2d01be02c800a80ab380c9468850801734f4043800b0162384c7d58071010645e494d8cfd1bfe0154099812b227e315c1858dbd047a024c071806b00de380c70e8037015a45a42f380ab13e2366c1138ed31add02b613691f51b35020e04180f919fa37a469e800b01623eac7098e1700e204ac0439225192a060c8e083b7227e0c346de80ad0a8e106470e822d1af503e60058e170902069423b40b1a31a02c49aa81af01b3428c0c140b1a31a33f409a8d3d18ae02c470290a5192a048c07480d9253637fc1858dbd05a238348c085e70be603e41478ff881b3257c6ff81b1208502c609a800b0902363a005c0d91c0a)) (q (ReplayFast.packedGroup 6 0x4e20b8013055a2df44738b3e8027381c20b80830066016c5988b2712da279c25b85130a6209140098b0a8067029c0398507046e00cc480909905fe06f202dc41724960d5402d806320020cb47cf8b5080c7018c5cf4083960a154c26b805b0d462c2c5ac900116a101be5c2896516c640045c7406391ce2d62030c05f0946026420b8075120a237c47d890f0e0e1ad43508f7b1de9017e02f84a30132112c7a6405f894602645ca844b1eca2e9a02dcba31766400459a4059896a0e6c259405787ea4074381859709d213b4327405585020d02029c2e70001014688492790aa5013e6598e4f06b6398201fc03f0182473201fcc45018e2faa01ccdb70e22165a019c1f71db200ac19e8f98804f0b2c4dc40258a2235fa00ad05f2115004e2c5863a80172edc0458ba6800b061414e81888003001405f80010016004c976802518ae06748df8014804b001405e8082802b001460380c91f9e3832009c005017600040058ccb002632548598e17251a05dc60380c91c1a129405640058002384c0058ccb002632540738015004a315c01c8e0d1f56385c002841902c205dc67e8c070ea617f43008f630bd2219c1eb9196800b002c6658013192a039c08d80fb0002384c0058ccb007238341b48013192a046c01980450bea3c9c0028de901fa087c1168d6f1b3638740ee9204800b002c665804500263254019811b0002384c01c8e0d06d217d47938027081a381400a8e171f560014001822b043a014c70e403981da009462b801509020004709800b1996004c64a835f081a1a0470d802707aa00047098013192a4a341fe83771efa385c1d983ef132e0384767915b030500960008e13002a009470d84831c1a035c2428d3d00164bb46658013192a039c08d8033008a1d4c2fe86010be200e4793803f251a03ea01fc37700ad00e60008e130016332c0098c9501ce046c21080fa804b00540008e13002632540058ccb004a107421090b2804b005400080391c0a00fc7068fab033a034c0008e130016332c0098c952556428c0128085180e0154027805100af086402f813b0099014601991f32365013e069801509024c0201fc0011c26002c665840d01ae12040008013192a002c6658e17016242ca01cc015090200040098c950016332c01c803f1f56035c1b883ef1c2e0ecc94690b2807f067405b403989020004709800b1996004c64a80e7023610641a88e0301f617d42ef8675007238347d591bf033a4aac6038085234500e606b8371235a0fbc18a83990ec900560008e13007238141af8013192a00540058ccb01ce21b201cc0011c26004c64a8015004e385c946800b199646a41cc83b3077238346038369007200fc67e804f0bba472c89b8c56809f0004709800b1996004c64a811b09c100fe07391a1109e1d4a01cc0130002009c9468e131c2e46a41d98e0d007234f2013c00b1996004c8598c94802b0004709800b1996004c64a80e7023601142068e05002a03ec2fa803f22d6009a01fc00b1996004c64a80e70236005407d85f90d5e00047098061085100560008e130016332c2068e0500260292000c00b1996004c64a80e702362f94000804f0902014469e8087007e3b940e286110c2617ec2f886ed22ca00541f8856f04fe0afc8918de90c7e160c14a82271c3900fe02780511a7a021c240800b1996004c64a811b006601148dc803f01a2383201fc04f00a234f404384810016332c0098c9502360d741b58e051c3a071430885fb007e4592028c06f009f002c6658013192a039c08d805101f6015c706805b1c36002c6658059045e121c69e8093002632542f785f50bf61bb420884651c0a0dcc0278063115101660058ccb00b6386c02c8cfd00a2015c7068013192a039c08d808d1a7a03ec85990b70bde17d420885e30bf638141b9804f1bd22fb41598dff1b36066c08c84ad18ad024e0058ccb00b6386c02880571c1a004c64a828f078616bc2fa84111c0a0dcc02782a680b3004c64a800b1996015c706805900a2016c70d808d1a7a063c62b80c321be38141b981911bfe039c08d80fb216e17d4158804f1bd1023607380cd090e3b9202cc05b1c36015c706822f090e016469e405b80b601440058ccb0026325485b8e1708ee06ac6ff82f105d6052c142405b80a2015c70684170016332c0098c9519fa016c69e8097216617bc2f18607011a315c06c8d3d036637fc601908112bd02360669181108e3fdc842405b80a2015c706841719fa002c6658013192a039c08d80fb216e17bc2f18607012606740cf8c571bfe023402d82f7207d024e0058ccb00263254073811b01f617bc3038cfd08ba08bc049818b2146315c8b188468127002c6658013192a039c08d80fb0bde181c85981bf02ee123460386c100860224786839d0dba051202dc0c322d1014602b8e0d0016332c0098c9500b602041ac837906e60e047018e0507f20ffc70b809322ca014470e8e051c06002c6658013192a046c5f280010156366c76981071add02ae08d803326c617c408391110029024e70e8e0d0016332c0098c95023600cc2fe86010be201446cc87d10f8e366c6b78de903ba00541478d10800b05dc0024051819a03240288d3c80b739bc02d404f8016332c0098c95023600cc022804f0b06000c70e80cf06d64a4a031c28f0016332c0098c950236) (ReplayFast.packedGroup 6 0xbe00c805508ce0bbc75287151e1a00bc049c3f51e6a024a017c46705de3a9438b869b15c214742d88f4b255a00bc52f8feb0559006602a801901261d2457082ad08ce0fd479a86b90e8e1d7a00cc0190127488401740199eee0fc420c8467012615bc80089a51d624a7c7858019203a019418583a1074613d478f40938e922b844ac937715e50156570827309e24e5406080c70b621d247a580bf069e033402a8995172e0c1c578405584e613c49ca80c1018e1d2405f85b11e960d3c066858908da37cc04986b515f201545d440cd95c209cc3d1893b14ba298c4c193351461031e57082731736022c5d540c1a72a02aa05fc2730eb502f6377892a817726244bd89930d1626aa05bce331c7612146a240b3a1f643ba058cea70b8647b42ad8594815b145c176824b06ae3b0438587030e1e07043198ec50b92098412e925323da3ea41878089051a08940a282c30c5e183a055d38908b2029e13985b109be3e640f890e506f232ba052c2f91ece3aa475240a18b123a3c81e85d6812f4a84142409387e6162c38388cd0d6a07a49cc8c531281023e2e58a0e810f4264182408585de198202cc5b700b1020e2c383851e2a3c6201dc38707e6159c01d859302821c2c38486870d360eac938840280a30594028408180ca022c4cd404d83d20092025ca9f01022ad4026804b156d020655984b9271216c428e804d255a114422c8749153228945538a8314ea15bc140861a809b2ab40268aa7156e02041398ab481034a3c54c404d955a493c45e404b951a012c5538db71e21012e546804d14ea12040a9804b01022a0c97282fa81034afc54f404d81022a0c025804c810322f49728521154d01361978a8c8097159c54c4049800e01242a882dd00960b5a024c00700920b74283935b014e4ad42bc82a480930134003814b02ce012426f830505ae4ad41528583040e0142024c14b000e4d6c024404d855601340b48182809b0aac003804b05ae141c05392b48097052c1824049860a0b5a003c00700630b1c08182a6800f00c481a8007058a0124273808700b60a9c23a84ef1bca05cc70a4031800e0124273805b010201e41f74007a22e023c132859f0092001c880804b245d001e0418007011e09942cf8049244e00c403984ef08b60ec484c8ed70a06141c6b68065059a4a9c6bc4031800e020c132829f010a01340aa83771f3200c42a69098810b038406e814b0305020e003808f04ca167c02482a7010603841d88085244e116a042c16720a9020e15282a7000e023c1328049009a05541bb85851f3200c48808051245d00c691381f90056008c0ef83970a85001e0478265000e01341bb8f9908fa32fc13e825101063dc2003c59f009201ec05d80e101ba035c07184750862020c15382a508fa0d548528ed5197e056412881f9097e3e6426f8323010a2fd46b48031195630a40498c51012e10346278d95000e3782049c09319023492049d08306da0d846e64085995625940428bf50126025e65691e31971024e05090ab19d90216042898c811b0db4841408592e225f41ed8990810715e42ba854d197e11f2024c08300920c12041c2d70af615dc2b982a501061532024c08d06fa052c024808501ba07240c1408d895212841f390990296062428185070bd5021e11e87fe810b0a5c153408381c64462037c1550aa5018e0af82de80c31a6434d8e8f0e12407a02dc5b7001a1612028c1670761007600e88e080970ec40a9845a807b0f540258d3e803b259423688d6801b16dc006813b039e055400e82c5011e018200ec5b7001a04ec0e781550396007403a807f1ff21f7c83c855325a201cc252849f06aa49e421f88bf1ca2398c6718ca71cf635e4212400d8af216dc02c83ed07d60a5c82285b700b2003422e82d3003a016c8f7803d035e447a01ec5b7007a01d424081211952018c6a98d211aae32c411580e71f163524028911d17fd018e2db8e7f0b6e01641ea807509020eec074915900c633946eb8e53019646a48ce840d1cc9018e1b680631976372443691a9081a373a031c22b0196014472a405b8b6e153400e803d00b616dc02c83ed07d60b4c006801d090245e4099929b1dba1dd416f86ff193231646a08d011c5e049c3e2405b85a616dc74482d300b608ac11382211ac63b546c1405b85a604842db805900ea120402d8c4700a247ec1698c47024212046d78e411cfe4a647744051a35201446d784bf2226420a02dc1211aa6309c6908c3506da03048de8ee9198e46a4642401d8b6e04dc031805907da0fac0e9829705a6003402d847f026e16dc031805907da0fac14b810501ca008415c808f047201cc03a805101de074c1698edd007a47ec2a690a50432120405a81b505fe0b740bd8be71d1200746a38cc718f5018e2db813702e61e740aa81710396056c03192f92592111423f4063826e05542db83eb093e0a5c02d88bf1c29007661c801d00c60db405940639826334c6ba8dcd04b2342200ec361003a46e2008c42b0b6e126c254801103da0464057935b03c1016e09b82b901de016a030c2af00b1017e1358c5c80b74b44222401384e6004a019c6ff2655004e2518099082e01d402f844b00262e9c5c08b37172a0fcc79a86b50d422d849c58bb8802701d42db8417085a10ac24984a10946026402f844b00c2004c03780331609)))) (q (q (ReplayFast.packedGroup 6 0x37dc0948069018a135c26f84e500d634ec88488db11ba39d48968e5500123cbc8cc40698b6e01f403b842d00d108a60bc809880c716dc114823100c601f403b842d039a01a6034854700b5018e2db82290462419c38785c900ea018c6ac80c509be1394273806b0a6e1504735929d21b503162db8df7025208c402d8e89045a03141f680db01aa39d460e8c7506d623da062c42b042601d42db80671f0e08dc6d480731afa011c9258e55098217dc47c88a3018a159c75a406384ea16dc0df81cf06260554174805b2206018c45a42318b6e37dc001830d1ab207340e781551a5108a62bd800c844f16dc74342258b0600320c7d03b11ca238c112822f11e22574113818f00c22bd41918f9911d6390c4764227831e159c471422591c6239403a88d1031e159c78c83f10e121a6c112805b082e4c74200922311d508960c784d709be4c644754221a612227a10fd05f06ae221210ec1f9236d07b676381ec843742f41d99359022d084e10d80750425086e10d86f700ae25c210dc08505e6082403a85630436493c4b38973257a165a10dc98b12ca25c44ab852f242e0ca449c4213931225bc4c98f190e121a6c109805b082e40cc191832d2635084e26b84df10b908460369030841f0b84000420b8d761c3c446420991260824440820b00ea08ba106c15320a9082e449888708ce223c79887150b86417c44242098a2a165c3818e8f10f9081e2b384f08403021417882f3126907fe27183370995015e236805683fb159c030840283f714c437e41f99e1a170c44640df8aa23c849ad406381be09f411f935b00c60b5a024c2e1009104165378acd050a0bf455f852f020a3c0438a85c305ca159c7f88954823b429415340b383f22bdc5558287016604744cd92b7055907e64df81f914c20b84507899b04f2047428b8087048622dc83782ac83f3266c0fd870b0c6607e44cd41fb9d5604720fcca0f023a145c13c921d048a2e84942825c83e309fc93241ef99b62fc466841eda1ca09f202ac13100aa0492028c79500a107ae0748f0324b5021e043905283cf0b842844005829a0012086c4730219038e2b18a888033021409080ef01c620bc076400b8032002a0f2c019268d078600c92d8804f006401341df803235da0eec0191bf5076e00c8be883b300646b041d780324baa0e9c019259d074600c8fc2838b00647e241c180323a120dec0191ed106ce00c8f4c836300643c641af80321e420d5c019157106a600c8aa2834f006450641a5803228720d0c0191369065600c8a068327006456b419180322d2a0c7c01911dd063600c8a4883170064452418980322e620c3c01915d905be00c8b8482d700645d14169803227fa0b1c019155d057e00c8bac82bb00645d841498032271a0a3c019151d050e00c8abc828300645c5413d80322cb209dc01916a904e600c8a14826f00644fa41358032287a099c019172504c600c8b94825f0064584412d80322ee2092c01916c1048e00c8b36824300644d6411f80322d4208ec019174d046600c8a58822f006422d411380322c2a088c01913cd043e00c8b268213006454241078032290a082c0191595040e00c8b3481fb00644b640fb803224ca07cc019133103be00c899081db00644bc40eb80322242072c0191341038e00c89a881c3006450c40dd80322d6206cc019171d034e00c8b0081a300645bc40cf80322df2066c01916c5030e00c89868183006457140bf80322cfa03fcf8d00fe0fba05ec65505bd02ae62e80c31c59029e23a91fc814712bc10584b0811f006448e4085928a0064491895305ea2544298808f129a21fc042894b12924b4c92487151286110c4a340858032254c4a8846f0109023e4a4801912a62544051808f12a5028e4a59307128d023e4a2894700322544783871b0b8e1c542e187170d36119c2b38eaf0b363ae457a89430a1a0f5419183911fd90216981894680a7006402940818032247a02ac019143e2af412d8bb8809b2a9422f8aaa804b0f1c7fb4019804a00649ca8939009a09cc57087050b3e0b8c05e8956809b0094570938908b24e540538080804b4e54012804d0b1e02ac051404d80320094026805515c20ab417791d105de092457082ad059e15849c4939308b20b9202ac74915b50136012827309e10096910802500321d242d88ae10a3a4ab40538a5504e6013402a83070fe901565708ba1010a2e72026cae115cd00969ca808f00aa02fc012804d238e02ac0254025811e02fc02a862b004a02ac060402587e64b5c35a869b0d6e1b5434384630ad60cb4012925904ae135436440c185e6012a05fc0bf0156031a05fc055011e01342b783f30b161d24055804b16062ed47d490730cb5023e02a9395003209cc52b874901562ba41838b8880ab235400cc055003202fc060828f0116023a060c28f018248840558b328183023c2c58fdd0d6a0a3c0558bb50e922c0c140834116f502fe9ca80bf2442015400c808f01560302063c08b14d1030620c80c11482239c51b40c18832117c8008a670fde291a05fc019272a294a047cae1018202fc2d28a6115c214944cd8ba1011e2bda05fc5b101822b849858a6115c22ca4570899b051e2e843a48af7060e1dc2049c089246500669ca80ab003100be3348ea480331d2400c8055005e025c9ca87151e1a119c5708093145d) (q (ReplayFast.packedGroup 6 0x279205ec0c505ca159c0828ea50e2a426c05e8968818b03f408480c5020a044c77b40c5820e043409e810902064c3422e8463018a043a081c7191dde0444084904b0205041e083811102120bcc94387170c9a4e6c081410d821a0422089c52f02250436004924f021e0bcc08992d512ca1c5478692f70225042e0f990f481ef4ad42a740eb921a10ba05bc6ff05fe02da074ca8715762a9437a8a9081bf4b2422340d3a56a36d2057d0f100b5028e2b885770969025e18e84448047008c23980088047025c05180af0046034c86492e30011028e05180d3889616dc25840a38896002408680232192028c00481a3088102fe05f84190321028608280d3065a030204dc0712192026c2a1409783960022040c1cd02aa016a038c09d2191018e00a800880630b84003402581d2178c2fd8607210a042c01288468013037c0048063012d002606f8081001208bc01888ab115a417c1f8841908ce1c2438181fd0d423a3c20a930d24b9018e06f8129006203ac0408009045e051410f870b0e1218cc34d806300e2145c7cc80730646078c98b889b15ea2272038c081043e1c0c74787090d361c2c31980631b6e03dc3c484670b5613d4298889b07e240b403880a1052209720a2c15305f5037e094803101d60204004822f01be233c47e890720be1064384869b15ea0c8c0a98f9912364c7417d88e082530204004822f043e1c0c358812911fa063c059412981020024117821f0e063a3c01880eb11fe4c2444e9129044103de040896512064e5c479403181be00c4467809781ee1c0c74780df012d03de04080df20be230a018c08100120b840038001045e083407b803108f2385470484871a6d00c601882e11e8a48bc17080071fa6056c829937f0afe153a07bc08101ee04a40a2845502b20b8400084a70131056606f8081118e0e0c0824145825203dc14780df010208bc0a288c5118e07e43608041043e230c38487030ace1a6c358902d086a1b740a4c38d03d50516170800108f2001c82a816702c24dfc2c0838e8253112c227822f041a020410f87090d36037c46281051186159c7f58af52446232a07bc12901ee05e40b99341000104a6227845511fd03de22e80df0102018c28b83570e161c24319869b01ee031422588c5020a230c1178feb0ace232c57a828506464c5c0f1938c81ef020404c811681973b1479b824f20ba199c17582bd1d7607c484b830f019603a4111814504f6183a05ec467017a337a075c0810ace4dea06fc0630102037c11782cb116a426c38a80f701d6159c9339017117103de04088fd24622302075c08111fa23cc17784672565037e0048080811f09242898e96810303ac040818b011e3bb200ac01d00d2005406f892f0a2e285c84c82e124ea090c283800705d2270c50992191d221c64508863319e9037e2db820e802b007400a893506ae005403480df14121c342e38f2913d227dc5198a0081bf0054507801d126a145c504910713ed005600e801501ee037a00ac01d00d20314794845d002a1c0c7478d4c81bf037c00e40f788c607e438a80f681bf12044e0892d06ae1c0c74784c5261901a600e8069082e04a406f413388c60872094c1cb001a016402d809901f7151c11840f788c61bdc98689bc81c32814278928f141501a603480df81be24d449080df125e037c07080f708c624b207bc01d125a080410e40e1803a15a4494832f25ca249a06fc01d01c226dc4e485691d561c24321909703c601cc06f40e1803a145c07089af136603dc78e40e1803a145c75587031d1e038494b82f3138a14a479881d52161038600e85691e3a284c96e89f281bf286c0f489b681ab07b40014069829612042db81cb00ea004468b8e7f1ab215ec1188df702521f1463a80d5016a37d49224049a13201240e480de803b03ec00e9275029204d4174801d032a42640d281d705c2001c40e87170d42134c26b935b0b6e04e4233815702d1007609a8195026604e400e81a702d23afc09b401d82b206540d081330272119c0d881af00d20ba40a4813703a63a9413f82bd06223d4438c87170daa190c350868501c201cc0f181a503ae425c797801d0ab2104a0acc195026604e409b8f07160e1c6c0d385c7089e04445198168826701d4088924f034e0fd42368f350d721c6c783813681ef159c4d840f597ee3062028c15b00a1028e0e580a2818b054c0f3403185c200c2023c047188102f6274904e814711cc05140b982ce1712051c14d037501c6185902e801702cc0458b7b05b6002a023c2170c7a01c4023863d1a3a02e40d680a31b3d02e60238d1d1d2602e46c28021008e18f47fe830d1b19028e18583091b0a42046c6408d838a02cc00580f507e603dc0638a51156e286c8d88bb48023072c008406b832a04c40d4853103ca1c6477780ef209604ca034c1590179018e10480ea803b04ac065822b0119004600982d2801316dc03a80010452018c00481cd039e055402d91030936154c11380110039002603a85b7000208a4031872f0e5a25942408d5905ca159c82f83f10e121a6c00480030462032c0068225223e105c7448ce708061004115811b06ce46e2004c0750b6e0004114806305ca417c3818e8f0012003409f823d0146117444b930911c1002603a85b7000208a4031896505ca417c38586d51f2a3564397872d0902) (ReplayFast.packedGroup 6 0x17ac73f814d1a2e10c460e8005011206646739037267501960338009029a0194818804880cb00cc20b845d003a0044029c51507320f8c83383d70e161c0c029868d1d1e400c07482eb15b1014e38587030d1a3a3c75280e916822d340808ad88057014c033800900ee012400480150066117400e8011073201947cc84df011e00ac921930480cb01bc3818e8f2612019405d408f80e64bbc87281f680cb091428a85871b0244bc5ad8a4b272e2d02010c065017600841968f311309020e5499397144501e6058800880bf01540b581db01050076033800900661174008805500be007401882f520c61c5c34d80791f320c8c03592e503be012403dceaf15ea15bc0c640798022015402f801d05ea00cc22e90630e2e1a6c972804900aa01ac0ef8feb1d5e037203bc44f1d65017e02982ff00aa00cc0a680110862009c0f08d030e36171c03b84170af6362c02f876901a9017e22e84911a8a0f540ce81990156317402f912b199d01de013814d1a060a3c218808f002201ec03c80770392351415b80d704ca453471b92b1017248cc64d408f8022009c02a8e3303ba02fc0f0871525ca01241eb83851c5a0fbc95c8377072a388404780a107ee0fec143927c811f030406780c3011e0342046c0290265020e08180ce80ff053c0044071a5ca11f202ac121028604d4096904b0c721b4c02a406788ea00ca021d2e50011005e4fc801715b500fe0638a60804b072c27781cb00ce067c0cd8117002205dc0bc816102e6065c01f8399180a33ec6498e0b18aa332443380c9023617742ec80430bfe01c4012403f8396019c0cf819b022e071c0e4819702e605840bc817704ca086c10c80330a92055427781151c32324c7088cc9007e2444887406780fe019c0bc81cb09de0a8a03fc1cb08e901be528923680cf05e4033817902c205cc0bb81cb033e065c0cd811707320b2c277806e80e31064376406f9992301462a8cfb1926039c0448dbb2395019e0b082d8804f06f4013812e809f1204023c47509de38d201cc147031a1be4076403380120274018801502960044041803312d6019c03884ef00de0e641db83b307ca3f341aa83bd1f32011c0468d5b1d06013c0568dab025600a43e68039040608140d5406f813a01c4277800900620044041803312d601fc037407180120274018801502960044041803312d6019c218927b244e01fc0c0817f0b0a48542a3807117ce004400182790145007e17782eb003e119455240a3877a000c05690a7190d02760088083016e00ce04e800b09de00ca04ec00924f60534226857701bd020e033808182f20002037c5850a8e37e2033c00921c2029a031c54701e10046033801100c6267c5d782f50a6201ba031c06700c60a1450b892f222a2b4a008c0090022285c03380b115fa24ba008c00900ce004404081b90a5a020c78087150b86417c278408381022bfc5c68b570da22ac2040c52d097202049418f2921320ba4024824309e214542b380831e3a2d5a040c52d0102299449d82f524364a2a040c52d0ad202045c6936f1319020627885690a5a161c1f891b115620bd42b4928b0109019e0ae813905ea057c78d87191dde03948258162802300240338081002203944c68057132902060048067010207ec07040818282076409c881704961c547538f3702c5004603380b10a6202f4008818900df145c10386568023019c05e84f11706019c84f801080cf05745cd84f1018a145c837870b0c66019c57f8015048a09e498b81e300e62eac045927505c20ba445b406789e205745c68101156100a605e80088043341c64e90a7182100660e7808080232d145a78b57251e04ea005c009001607b4008400b8b6e002a008c0110ae62432008c01109de11d473785731bf100462c0813f01d5002e0e580750296004400590a5030a006402d80590a7e14d42f54019830a01d493680210aee1e1c05485528017072c00880310296002c3ce83ed1f1a00a400c80a326b500a60c280db251100660e584b100ea01246d68cbf005205ec92190da8017072c00880750062052c005908f016a06140108253013a36b40578058801700440e5814b036a06dc005805b001a01642738547042a34ca005c45d05d201d40248031002a07142168067093201bc11b8073001614c42d687190e2a170c0ba81d100d6077c00c8ef3048a48e408f410589ca10ac02d40f981da40ec07c410387e6118c1a340fd83660494098846b0165031610989a2817b03f43a3403b87aa00ea058c015050902b66f58d12809301240918049015a29144b78eab0e1618cc02489e9015a25bc9ba80c5113102b605681050162054c02482e125063fec4b7937524e60ba41218342816302f402480b1150d031694293168163040c4b28049165e2ca4056880710161c0c35891530dba0e2c1c680b105120a2a058c049165e2ca422f84eb05c902b64b28049017a2cbc1658d2f13d202b4594845f020602c410587030c6e3cfc35891ed0dba4bdc4b792730ab613cc1388eb4815b012405e8b2f13d20b2c69784311b3a25bc93980ac817b0024024924f165225941728b0d20c249a2024c009017a1c542e18103018900c601880488207417c17240bd817a4a8400a40fd85ea005205ec00912ca02f49278105018a0b9494781fb13c502f608282ef12ca041406280bd08ce))) (q (q (ReplayFast.packedGroup 6 0x1d1c00284750022003c00484ef0a3e005c715804f00020044012803d0b02348c29d8fc9037605b46fe400f800215cc00380030e8e005c0038009002a00042a4800509de11d41cc8571001e38e46e18e311a860ecc1db809b06da08ac0958b2b1c3e303462d803712ea472a00bc00705fd00560028003004a1d1c17f800f800a011a003c00509de000c003800f005222bc82f87031d1e418c0158a02801f000c0e9800509de002c00880290b5a1c5478680f9001e069c81d8136801f00142778003000216b438b86a10e323bbc23a857100223e6c02f904b001e05bc75f8190801f10640ab8e812716003a003c00500060044156808d03bd0016002804900e24232002c015000e145400290670e063a3c0018017060600aa00ac009000e14540028003002a258483e802b0b522a4a003c00503be000a002c009003a006c0038f9906460014001801125ca012400f8ea50e321c54343868d0b863c64010852f07ae3abc8eb83d30752061c08c85190dde4bfa00ec01b000e3e6419180050006004481a80490012005494387170e2a1a6c2e18f1900f601aa00dc0030022006c16582f500f1006e45a802725ca159c47a832f0091001e0028003000e00249728049003600740108f190e063a3c0158b471eda2a22015d017002100860c981911eee063200ec0111d5e4b7438c87150d0e170c9748f1901b1006e0018011004e159c19788f4800f002400890350092001400180150a62001c2b3851510ee1e2402580830109001e001801100d63abc01c4005800215d4002801b05c2021c7da8571000e03da00dc0110006006c23484670382038c98f401b803a001402180490006006c2b58511065a00840f18049065a004400085750ae615c415282a9012232d40b8817b02ca42942228e7301ea025c0f7831f1c82346c40491bb1a0900760008011000a010c0248575000615142a49279089a007c00d856b0a220cb400e814d0042078c01a82a9054a024465a90a502e205ec5ff84451ca639346828cd119560c7c7208419008a242a010ce5f098e009c79981e0803b22d4180847d1c3d006e00880030036106406c8b470ace0cba00dc0030022006c02980dc8037006c00840058002137c0858575003a084403680490042047487f802d000a0542010c01109be042c00e821100923e64191800305c2008400f802b1d5e00bc2b38061206500be0c98147014a03b2015c02b030e03bc07f8190805700442b3851507b640942948b48803f000c008846908ce007c0e040218006004420c802108d202fc00fcacf1692007c2b38ea2803b01cc0fa851b03fe01fc7cc8351064201241c98073003a014485282a1088e001622e8011000201cc76a857303c63e6419184df051e15d4001802b08320084043800700d6090c2a78275000900ae67b8de31c1e33144f78fd4803b00047cc8351064201241c98573064601cc28d828f0aea000c9bf82a7254a1174010801d001206044ad40218022106401087151e624c34550402188323a9c2e18f1903ba061c7b380ee803b11740f182ff000600240a680010aea10c468f82750a76142c1218005004e00bc64b8c09012633fa002c0110ace0f6c03084fd15ea25c2001c00900aa0044001856720be1c2c38486330d361a840028aa508320fc48168af506463e640258feb00920074147925d082a117493d804c803b28ac042921d1391001602a80030ace001400e814b00d2008452d82bd0d86264a010c2f100aa004482f87090d36159c1f8902d15ea03cc1918f99004209fc01f8a69127e3fac7608eb5009206fc04f844f0309008602a85871b021bca00ec0550022417c38486430d361c0c2b385870672007408083f115ea28d49cc83231f322c0a00ecec500aa296c577909705d6499c80a917b03c6032c039808b1721001602a800320be159c002801d15de0d14504401d80aa426493a82e11412264c12182e90a2e08d2002c00100aa004482f87090d36159c080902d01e600141709340800b0004008805520be1c2434d856715ea0c8c7cc902d01e60a3c38685c70e061ac45818feb0092001400880b3194a1b748a980410291001628f8575089e0e4415483c109fe0252001ca9d0006015400283571311001602a80050aca2dec00e8072800b1c0c7628a9d000a00760f189890e063b143858633153a015428b93171f5202c2002c05513123ea45728fb5002a0aec361400380aa3054529827f057a000c84b81e300e62dec34289888007294c02a86430e12411a000c009005600c40198067005600240a6845d08620074008806520620014001806f00ba018c1ea80011f32012428a829d20ce123c38587030e1a1a347478ec50b8e070c010807701d23ea456c8aef14662b9203bd0031d490176037802b00ca000c16280670012053481892791efa0ddc039814f053601740c1406f805601940018067006600140088009003a0534818804908ba10c40378081051e33bc60b808900020a7453c8053024e4752037c065000a018e0c080008007019c0198005087600240a6802b2062012400885850122137c27384e52212053c0318ca300ee01bc069800280ef05f40c082a680df0c346a5406389ce137c85f90f0800b004400480050b0a37dc27384e5029e4d3c0318d58800b00cc033800900560534222831f0a0a140481885790a96) (ReplayFast.packedGroup 3 0x36000800d00ea0122006c00d00ae4e0a006d0670e061ac41c38b6526a2003a003c00100b6001c1f68154800f000400c8058800700042168001039a01f42db8059001a016c00880230a8e0e6c00180068023000402c800d01f6016a007c3f50865001e07e8df8800b01d400040038002041412a80988003001c00080490006004483387031d1e001423380290b55001600380030022023400380050002012483387031d1e000c27793091405001e0008049000a000c008800702de0334014862a800f000402480050006004400780070559003e0018005002200040248eaf023e000c008800780523f92000c0070006)) (q (ReplayFast.packedGroup 1 0xc00340058002000c0028055000f16dc003800b002600a417f8e36800b00040068005009240e422e8515000600240e585b7000e026425884170075) (ReplayFast.packedGroup 0 0x2008c00080050166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25707 : (runProg 6 (evenMask 217) (s25707,get4 s25707 0) p25707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h86 h87 h96 h103 h106 h120 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25707 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4492,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,(R (R (R Z5276 u87 87) u106 106) u127 127),Z919,Z919⟩,⟨(R Z2157 u46 46),(R Z6828 u64 64),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3427,(R Z7745 u30 30),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4909 u15 15) u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z5446 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z7071,Z2454,Z2454⟩,⟨Z3647,Z7846,Z3647,Z3647⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5022 u15 15) u107 107),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5575,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2740 117),(R Z7366 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩,⟨⟨(R u78 Z698 78),(R (R Z5150 u86 86) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u68 Z1864 68),(R (R Z5788 u106 106) u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z3097 124),Z7567,(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4224 u87 87)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4552 u103 103) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z980 4),(R (R Z5317 u91 91) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2253,Z6895,Z2253,Z2253⟩,⟨Z3491,(R Z7775 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z238,(R (R Z4930 u15 15) u87 87),Z238,Z238⟩,⟨Z1331,(R (R (R Z5476 u91 91) u107 107) u115 115),Z1331,Z1331⟩,⟨Z2491,Z7160,Z2491,Z2491⟩,Z3719⟩,⟨⟨(R u4 Z555 4),(R (R Z5057 u86 86) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5675 u107 107) u115 115),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R u117 Z2784 117),(R Z7430 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z3934 u106 106)⟩,⟨⟨Z742,(R Z5176 u86 86),Z742,Z742⟩,⟨Z1936,(R Z5827 u127 127),Z1936,Z1936⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7604 u64 64),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩,Z4285⟩⟩,⟨⟨⟨Z88,(R (R Z4604 u107 107) u115 115),Z88,Z88⟩,⟨(R u68 Z1016 68),(R Z5358 u115 115),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z2344 u105 105) u125 125),Z6968,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3564,(R Z7799 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4965 u15 15) u91 91) u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1399 32),(R Z5522 u106 106),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2576,Z7243,Z2576,Z2576⟩,Z3759⟩,⟨⟨Z599,(R (R Z5088 u86 86) u91 91),Z599,Z599⟩,⟨(R Z1763 u106 106),(R (R (R Z5716 u103 103) u106 106) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2898 120),(R Z7457 u46 46),(R u120 Z2898 120),(R u120 Z2898 120)⟩,(R Z4116 u15 15)⟩,⟨⟨(R u32 Z777 32),(R (R Z5214 u87 87) u91 91),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1975,(R Z6193 u30 30),Z1975,Z1975⟩,⟨Z3323,(R Z7656 u46 46),Z3323,Z3323⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4672 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1100 u30 30),(R Z5396 u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2403,Z7010,Z2403,Z2403⟩,⟨Z3596,(R Z7826 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5001 u15 15) u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u78 Z1532 78),(R (R Z5546 u106 106) u115 115),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u120 Z2704 120),(R Z7286 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3801⟩,⟨⟨(R u78 Z682 78),(R (R Z5127 u86 86) u103 103),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u4 Z1828 4),(R (R Z5752 u103 103) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2928 57),(R Z7500 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4170 u86 86) u115 115)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5249 u87 87) u107 107),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R Z2055 u56 56),(R Z6561 u30 30),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3380,(R Z7690 u30 30),Z3380,Z3380⟩,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4510 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R (R Z5284 u87 87) u107 107) u127 127),Z935,Z935⟩,⟨Z2194,Z6851,Z2194,Z2194⟩,⟨Z3443,(R (R Z7755 u30 30) u46 46),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4913 u15 15) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1250 57),(R (R (R Z5455 u91 91) u103 103) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2472,Z7087,Z2472,Z2472⟩,⟨Z3677,(R (R Z7851 u46 46) u64 64),Z3677,Z3677⟩⟩,⟨⟨(R Z514 u15 15),(R Z5029 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1612 32),(R Z5586 u127 127),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2751 117),Z7378,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3876⟩,⟨⟨(R u78 Z702 78),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u53 Z1885 53),(R Z5796 u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7577 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R (R Z4234 u87 87) u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4565 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z987 4),(R Z5325 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2268 u60 60),Z6910,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3501,(R Z7783 u46 46),Z3501,Z3501⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4941 u15 15) u103 103),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z5486 u91 91),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2498,(R (R Z7169 u46 46) u64 64),Z2498,Z2498⟩,Z3726⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5062 u86 86) u87 87) u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1723,(R Z5686 u127 127),Z1723,Z1723⟩,⟨(R u53 Z2817 53),Z7437,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4056 u15 15) u87 87)⟩,⟨⟨Z746,(R (R Z5185 u86 86) u115 115),Z746,Z746⟩,⟨(R Z1946 u46 46),(R Z5838 u115 115),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z3233 u59 59) u64 64),(R (R Z7629 u46 46) u64 64),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩,(R Z4293 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4620 u107 107) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5371 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2376,(R Z6981 u64 64),Z2376,Z2376⟩,⟨Z3570,(R Z7804 u46 46),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z347 4),(R Z4972 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5527 u115 115),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2602,(R Z7254 u30 30),Z2602,Z2602⟩,Z3778⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z5093 u86 86) u91 91) u107 107),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1787,(R (R (R Z5720 u103 103) u107 107) u115 115),Z1787,Z1787⟩,⟨(R u120 Z2905 120),(R Z7464 u46 46),(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R Z4126 u86 86)⟩,⟨⟨(R u78 Z786 78),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1985,(R Z6409 u30 30),Z1985,Z1985⟩,⟨Z3339,(R Z7663 u46 46),Z3339,Z3339⟩,(R (R Z4352 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4690 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,(R Z5407 u127 127),Z1137,Z1137⟩,⟨Z2409,(R Z7021 u64 64),Z2409,Z2409⟩,⟨Z3619,(R Z7831 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5005 u15 15) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5552 u107 107),Z1553,Z1553⟩,⟨(R u53 Z2721 53),Z7290,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3809⟩,⟨⟨(R u78 Z686 78),(R Z5131 u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u4 Z1836 4),(R Z5762 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2953 57),(R Z7518 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4186 u86 86) u127 127)⟩,⟨⟨Z882,(R (R Z5257 u87 87) u127 127),Z882,Z882⟩,⟨(R u120 Z2072 120),Z6719,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3386,(R (R Z7696 u30 30) u64 64),Z3386,Z3386⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4520 u103 103) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5292 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2207,(R Z6862 u64 64),Z2207,Z2207⟩,⟨Z3469,(R Z7760 u30 30),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4919 u15 15) u86 86),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1296,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1296,Z1296⟩,⟨(R Z2479 u64 64),(R Z7128 u30 30),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3690⟩,⟨⟨(R Z540 u91 91),(R (R Z5035 u15 15) u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5664 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2759 53),(R Z7387 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3880⟩,⟨⟨Z734,(R (R Z5163 u86 86) u107 107),Z734,Z734⟩,⟨(R u117 Z1905 117),(R (R Z5806 u107 107) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7587 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R Z4247 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4572 u106 106) u115 115),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),Z5333,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,⟨Z3530,Z7788,Z3530,Z3530⟩⟩,⟨⟨(R Z306 u15 15),(R Z4945 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1347,(R (R Z5493 u91 91) u127 127),Z1347,Z1347⟩,⟨Z2504,(R Z7198 u46 46),Z2504,Z2504⟩,Z3733⟩,⟨⟨(R u68 Z577 68),(R (R Z5067 u86 86) u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1735,Z5696,Z1735,Z1735⟩,⟨(R u53 Z2821 53),(R Z7443 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4076 u15 15)⟩,⟨⟨Z750,(R (R Z5198 u87 87) u106 106),Z750,Z750⟩,⟨Z1954,(R Z5852 u127 127),Z1954,Z1954⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7641,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩,(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4629 u115 115),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5376 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u78 Z2384 78),(R Z6996 u30 30),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3581,(R Z7812 u46 46),Z3581,Z3581⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4991 u15 15) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1470 u30 30),(R Z5534 u103 103),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2623,(R Z7268 u46 46),Z2623,Z2623⟩,Z3786⟩,⟨⟨(R u78 Z634 78),(R (R Z5100 u86 86) u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1814 u103 103) u115 115),(R Z5730 u103 103),(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u120 Z2909 120),(R Z7478 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R (R Z4148 u86 86) u103 103)⟩,⟨⟨(R Z809 u96 96),(R (R Z5226 u87 87) u107 107),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1998,(R Z6493 u30 30),Z1998,Z1998⟩,⟨Z3353,(R Z7672 u64 64),Z3353,Z3353⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4704 u115 115),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R (R Z5420 u91 91) u103 103),Z1153,Z1153⟩,⟨Z2418,(R Z7030 u64 64),Z2418,Z2418⟩,⟨Z3633,(R Z7837 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5011 u15 15) u103 103) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1558 32),Z5559,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2726 53),(R Z7333 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3835⟩,⟨⟨(R u78 Z690 78),(R (R (R Z5139 u86 86) u103 103) u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u68 Z1851 68),(R Z5768 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 (R u123 Z3083 123) 124),(R Z7538 u64 64),(R u124 (R u123 Z3083 123) 124),(R u124 (R u123 Z3083 123) 124)⟩,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨Z894,(R (R Z5262 u87 87) u103 103),Z894,Z894⟩,⟨(R u57 Z2086 57),(R Z6760 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7722 u64 64),Z3413,Z3413⟩,(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4532 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z5301 u87 87),Z970,Z970⟩,⟨Z2243,(R Z6874 u46 46),Z2243,Z2243⟩,⟨Z3477,(R Z7766 u30 30),Z3477,Z3477⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4926 u15 15) u87 87) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1313 u30 30),(R (R Z5467 u91 91) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2485,(R Z7141 u46 46),Z2485,Z2485⟩,Z3707⟩,⟨⟨Z546,(R (R Z5041 u15 15) u127 127),Z546,Z546⟩,⟨Z1680,(R Z5670 u106 106),Z1680,Z1680⟩,⟨(R u53 Z2763 53),(R Z7396 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3884⟩,⟨⟨Z738,(R Z5170 u86 86),Z738,Z738⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7595 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4589 u107 107),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5353 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2320 u46 46),Z6953,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3539,Z7794,Z3539,Z3539⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R (R (R Z4957 u15 15) u91 91) u107 107),(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨(R Z1364 u59 59),(R (R Z5501 u91 91) u115 115),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7228 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3739⟩,⟨⟨(R u68 Z587 68),(R (R Z5079 u86 86) u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1744,(R (R Z5709 u103 103) u106 106),Z1744,Z1744⟩,⟨(R u120 Z2893 120),(R Z7450 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩,(R Z4092 u15 15)⟩,⟨⟨Z754,(R (R Z5208 u87 87) u91 91),Z754,Z754⟩,⟨Z1968,(R (R Z5868 u115 115) u127 127),Z1968,Z1968⟩,⟨Z3317,(R Z7649 u30 30),Z3317,Z3317⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4656 u115 115),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R Z5388 u107 107),Z1088,Z1088⟩,⟨(R u78 Z2394 78),(R Z7005 u46 46),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3591,Z7820,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z371 68),(R Z4995 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5541 u103 103) u127 127),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2690 u60 60),(R Z7277 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3794⟩,⟨⟨Z641,(R Z5107 u86 86),Z641,Z641⟩,⟨Z1818,(R Z5741 u103 103),Z1818,Z1818⟩,⟨(R u57 Z2917 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4160 u86 86)⟩,⟨⟨(R u1 Z825 1),(R Z5233 u87 87),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2035,(R Z6545 u30 30),Z2035,Z2035⟩,⟨Z3372,(R (R Z7684 u46 46) u64 64),Z3372,Z3372⟩,(R Z4380 u103 103)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4731 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1184 32),(R (R Z5430 u91 91) u127 127),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7036 u64 64),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3641,(R Z7842 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5015 u15 15) u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1566,Z5566,Z1566,Z1566⟩,⟨(R u53 Z2732 53),(R (R Z7358 u30 30) u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3841⟩,⟨⟨(R u78 Z694 78),(R (R Z5146 u86 86) u103 103),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u68 Z1859 68),(R Z5777 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 (R u123 Z3087 123) 124),(R Z7561 u46 46),(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩,(R Z4206 u87 87)⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5268 u87 87) u106 106) u107 107),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2145,(R Z6792 u64 64),Z2145,Z2145⟩,⟨Z3420,(R Z7731 u64 64),Z3420,Z3420⟩,(R Z4476 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4496 u115 115),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R (R Z5277 u87 87) u107 107),Z922,Z922⟩,⟨(R Z2159 u46 46),(R Z6829 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3428,(R (R Z7747 u30 30) u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4910 u15 15) u86 86) u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1244 57),(R Z5448 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2459,Z7077,Z2459,Z2459⟩,⟨Z3651,(R Z7847 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z5023 u15 15) u107 107),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z5576 u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R u117 Z2741 117),(R Z7369 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3873⟩,⟨⟨(R u78 Z699 78),(R (R Z5151 u86 86) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1871,(R Z5789 u107 107),Z1871,Z1871⟩,⟨(R u124 Z3098 124),(R Z7574 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩,(R Z4228 u87 87)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4556 u106 106) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z982 4),(R (R Z5318 u91 91) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2264,Z6898,Z2264,Z2264⟩,⟨Z3495,(R Z7778 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4931 u15 15) u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1335 u89 89),(R (R Z5479 u91 91) u107 107),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2493,(R Z7162 u64 64),Z2493,Z2493⟩,Z3721⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5058 u86 86) u87 87) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1712,(R Z5678 u107 107),Z1712,Z1712⟩,⟨(R u117 Z2785 117),Z7431,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z3938 u107 107)⟩,⟨⟨Z743,(R (R Z5177 u86 86) u127 127),Z743,Z743⟩,⟨Z1937,(R Z5830 u115 115),Z1937,Z1937⟩,⟨(R Z3208 u125 125),(R Z7614 u46 46),(R Z3208 u125 125),(R Z3208 u125 125)⟩,Z4287⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4613 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1023,Z5361,Z1023,Z1023⟩,⟨(R Z2345 u125 125),(R Z6970 u64 64),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3566,Z7800,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4969 u15 15) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1418 u60 60),(R Z5523 u107 107),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2581,(R Z7248 u30 30),Z2581,Z2581⟩,Z3762⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5090 u86 86) u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1764 u106 106),(R (R Z5717 u103 103) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 Z2899 120),Z7458,(R u120 Z2899 120),(R u120 Z2899 120)⟩,(R (R Z4118 u15 15) u127 127)⟩,⟨⟨(R u32 Z778 32),(R (R Z5215 u87 87) u91 91),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1976,(R Z6253 u30 30),Z1976,Z1976⟩,⟨Z3331,Z7657,Z3331,Z3331⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4676 u115 115),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1101 u30 30),Z5397,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2404,Z7013,Z2404,Z2404⟩,⟨Z3613,(R Z7827 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5002 u15 15) u103 103) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u78 Z1536 78),(R Z5549 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u124 Z2706 124),(R Z7287 u46 46),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3803⟩,⟨⟨(R u78 Z683 78),(R (R Z5128 u86 86) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u4 Z1831 4),(R (R Z5759 u106 106) u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7508 u46 46),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R (R Z4172 u86 86) u115 115)⟩,⟨⟨Z864,(R Z5250 u87 87),Z864,Z864⟩,⟨(R Z2056 u56 56),(R (R Z6565 u30 30) u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3382,(R Z7692 u30 30),Z3382,Z3382⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4511 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z938,(R Z5285 u87 87),Z938,Z938⟩,⟨Z2196,(R Z6852 u46 46),Z2196,Z2196⟩,⟨Z3445,(R Z7756 u30 30),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4914 u15 15) u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1251 57),(R (R Z5456 u91 91) u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7104,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3680,(R Z7852 u64 64),Z3680,Z3680⟩⟩,⟨⟨(R Z515 u15 15),(R Z5030 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1614 32),(R Z5661 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7379 u46 46),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,Z3877⟩,⟨⟨(R u78 Z703 78),(R (R Z5157 u86 86) u107 107),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u53 Z1888 53),(R Z5800 u107 107),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7578 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R (R Z4236 u87 87) u115 115)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4566 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z989 4),(R (R Z5326 u91 91) u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u124 Z2285 124),Z6914,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3503,Z7784,Z3503,Z3503⟩⟩,⟨⟨Z281,(R (R Z4942 u15 15) u106 106),Z281,Z281⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z5487 u91 91) u127 127),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2500,Z7191,Z2500,Z2500⟩,Z3727⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5064 u86 86) u87 87) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1726,Z5687,Z1726,Z1726⟩,⟨(R u53 Z2818 53),Z7438,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4068 u15 15)⟩,⟨⟨Z747,(R (R (R Z5186 u86 86) u115 115) u127 127),Z747,Z747⟩,⟨(R Z1948 u46 46),(R Z5842 u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7631 u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩,(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4624,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5372 u103 103) u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u78 Z2378 78),Z6986,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3574,Z7805,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z351 4),(R Z4973 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7256 u30 30) u64 64),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3780⟩,⟨⟨(R u78 Z628 78),(R (R Z5094 u86 86) u91 91),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1788,(R (R Z5723 u103 103) u107 107),Z1788,Z1788⟩,⟨(R u120 Z2906 120),(R Z7467 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩,(R Z4134 u86 86)⟩,⟨⟨(R u78 Z788 78),(R Z5223 u87 87),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1986,(R Z6453 u30 30),Z1986,Z1986⟩,⟨Z3341,(R Z7666 u64 64),Z3341,Z3341⟩,(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4692 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1141,(R Z5410 u115 115),Z1141,Z1141⟩,⟨Z2412,(R Z7023 u46 46),Z2412,Z2412⟩,⟨Z3620,(R Z7832 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5006 u15 15) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1554 32),(R (R Z5554 u107 107) u115 115),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2722 53),(R Z7291 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3823⟩,⟨⟨(R u78 Z687 78),(R Z5132 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u4 Z1837 4),(R (R Z5763 u106 106) u115 115),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2954 57),(R Z7522 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4187 u86 86) u127 127)⟩,⟨⟨Z885,(R (R (R Z5259 u87 87) u103 103) u107 107),Z885,Z885⟩,⟨(R u120 Z2073 120),(R Z6721 u30 30),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3388,Z7700,Z3388,Z3388⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4524 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R Z5293 u87 87) u115 115),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R Z2210 u59 59),Z6864,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3470,(R (R Z7762 u30 30) u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4920 u15 15) u86 86) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1302,Z1302⟩,⟨Z2481,(R Z7134 u30 30),Z2481,Z2481⟩,Z3691⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z5036 u15 15),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5665 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2760 53),(R Z7391 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3881⟩,⟨⟨Z735,(R (R (R Z5164 u86 86) u107 107) u127 127),Z735,Z735⟩,⟨(R u117 Z1914 117),(R (R Z5809 u107 107) u115 115),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7588 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,(R Z4248 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4584 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5335 u115 115),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2316 u46 46),Z6935,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3531,(R Z7790 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4951 u15 15) u127 127),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1349,(R (R Z5494 u91 91) u115 115),Z1349,Z1349⟩,⟨Z2505,(R Z7217 u30 30),Z2505,Z2505⟩,Z3735⟩,⟨⟨(R u68 Z580 68),(R (R Z5071 u86 86) u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1736,(R Z5697 u127 127),Z1736,Z1736⟩,⟨(R u53 Z2822 53),(R Z7447 u30 30),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4080 u15 15) u103 103)⟩,⟨⟨Z751,(R (R Z5203 u87 87) u115 115),Z751,Z751⟩,⟨Z1961,(R Z5855 u115 115),Z1961,Z1961⟩,⟨(R u124 Z3302 124),(R Z7642 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4632 u115 115),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R (R Z5381 u106 106) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2388,(R (R Z6997 u30 30) u46 46),Z2388,Z2388⟩,⟨Z3585,(R Z7813 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4992 u15 15) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1471 u30 30),(R Z5535 u103 103),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2634 u59 59),Z7273,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3787⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5101 u86 86) u91 91) u127 127),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z5731 u103 103) u127 127),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u120 Z2910 120),(R Z7479 u46 46),(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨(R u1 Z814 1),(R Z5227 u87 87),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2001,(R Z6533 u30 30),Z2001,Z2001⟩,⟨Z3355,(R Z7677 u64 64),Z3355,Z3355⟩,(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4708 u115 115) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1154,(R Z5423 u91 91),Z1154,Z1154⟩,⟨Z2431,(R Z7031 u46 46),Z2431,Z2431⟩,⟨Z3635,(R Z7838 u46 46),Z3635,Z3635⟩⟩,⟨⟨Z440,(R (R (R Z5012 u15 15) u106 106) u107 107),Z440,Z440⟩,⟨(R u32 Z1560 32),Z5560,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2728 53),(R Z7342 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3837⟩,⟨⟨(R u78 Z691 78),(R (R Z5140 u86 86) u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u68 Z1853 68),(R (R Z5769 u106 106) u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 (R u123 Z3084 123) 124),(R Z7545 u64 64),(R u124 (R u123 Z3084 123) 124),(R u124 (R u123 Z3084 123) 124)⟩,(R (R Z4196 u87 87) u91 91)⟩,⟨⟨Z899,(R (R (R Z5263 u87 87) u103 103) u115 115),Z899,Z899⟩,⟨(R u57 Z2089 57),Z6781,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R Z7726 u64 64),Z3415,Z3415⟩,(R Z4472 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4536 u103 103) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z5302 u87 87) u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2244,(R Z6877 u64 64),Z2244,Z2244⟩,⟨Z3485,(R (R Z7767 u30 30) u64 64),Z3485,Z3485⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1325,(R (R Z5471 u91 91) u106 106),Z1325,Z1325⟩,⟨Z2487,(R Z7144 u64 64),Z2487,Z2487⟩,Z3710⟩,⟨⟨(R u4 Z548 4),(R (R Z5046 u15 15) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1689 65),(R (R Z5671 u106 106) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7407 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3885⟩,⟨⟨Z739,(R (R Z5171 u86 86) u127 127),Z739,Z739⟩,⟨Z1925,(R Z5822 u127 127),Z1925,Z1925⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7596 u30 30) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4592 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5354 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2323,(R Z6958 u64 64),Z2323,Z2323⟩,⟨Z3540,(R Z7795 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z334,(R (R Z4958 u15 15) u91 91),Z334,Z334⟩,⟨Z1394,(R (R (R Z5502 u91 91) u115 115) u127 127),Z1394,Z1394⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7234 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3741⟩,⟨⟨(R u68 Z589 68),(R Z5081 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1750,(R (R Z5710 u103 103) u106 106),Z1750,Z1750⟩,⟨(R u120 Z2894 120),(R Z7451 u30 30),(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R Z4096 u15 15)⟩,⟨⟨Z755,(R (R Z5210 u87 87) u91 91),Z755,Z755⟩,⟨Z1971,(R Z5989 u30 30),Z1971,Z1971⟩,⟨Z3318,(R Z7650 u30 30),Z3318,Z3318⟩,(R Z4324 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4668,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1095,(R (R Z5389 u107 107) u127 127),Z1095,Z1095⟩,⟨(R Z2395 u106 106),Z7006,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3593,(R Z7822 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z372 68),(R Z4996 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1497 u125 125),(R (R Z5542 u106 106) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z7279 u46 46),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3795⟩,⟨⟨(R u78 Z679 78),(R Z5108 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u4 Z1822 4),(R (R Z5742 u103 103) u127 127),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2918 57),(R Z7487 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4161 u86 86)⟩,⟨⟨Z833,(R (R Z5234 u87 87) u127 127),Z833,Z833⟩,⟨Z2039,(R Z6549 u30 30),Z2039,Z2039⟩,⟨Z3373,(R Z7686 u64 64),Z3373,Z3373⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4732 u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1205 u56 56),(R (R Z5443 u91 91) u103 103),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2451 u103 103) u127 127),Z7038,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3642,(R Z7843 u46 46),Z3642,Z3642⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5019 u15 15) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1568,(R Z5567 u115 115),Z1568,Z1568⟩,⟨(R u53 Z2735 53),(R Z7359 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3854⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5147 u86 86) u103 103) u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1860 68),(R (R Z5778 u106 106) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 (R u123 Z3088 123) 124),(R Z7562 u46 46),(R u124 (R u123 Z3088 123) 124),(R u124 (R u123 Z3088 123) 124)⟩,(R (R Z4212 u87 87) u103 103)⟩,⟨⟨Z914,(R (R Z5269 u87 87) u106 106),Z914,Z914⟩,⟨Z2150,Z6815,Z2150,Z2150⟩,⟨Z3422,(R (R Z7737 u30 30) u46 46),Z3422,Z3422⟩,Z4484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4508,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,(R (R Z5278 u87 87) u107 107),Z924,Z924⟩,⟨(R Z2161 u46 46),(R Z6845 u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3430,(R (R Z7753 u30 30) u64 64),Z3430,Z3430⟩⟩,⟨⟨Z175,(R (R (R Z4911 u15 15) u86 86) u106 106),Z175,Z175⟩,⟨(R u57 Z1245 57),(R Z5452 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2461,(R Z7078 u46 46),Z2461,Z2461⟩,⟨Z3671,(R Z7849 u46 46),Z3671,Z3671⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z5027 u15 15) u107 107),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R Z5579 u115 115),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2744 117),(R Z7373 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3874⟩,⟨⟨(R u78 Z700 78),(R (R (R Z5152 u86 86) u106 106) u115 115),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u53 Z1874 53),(R Z5794 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7575,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4557 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z984 4),(R Z5321 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2266 u60 60),(R Z6900 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3498,(R Z7781 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4935 u15 15) u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R Z5480 u91 91) u107 107) u127 127),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2495,(R Z7166 u64 64),Z2495,Z2495⟩,Z3722⟩,⟨⟨(R u4 Z560 4),(R (R Z5059 u86 86) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1717,(R (R Z5679 u107 107) u127 127),Z1717,Z1717⟩,⟨(R u117 Z2787 117),Z7432,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z3970 u127 127)⟩,⟨⟨Z744,(R Z5181 u86 86),Z744,Z744⟩,⟨Z1940,(R (R Z5831 u115 115) u127 127),Z1940,Z1940⟩,⟨(R (R Z3209 u122 122) u125 125),(R Z7617 u64 64),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩,Z4288⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4616 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5362 u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z6972 u30 30),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3568,Z7801,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4970 u15 15) u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 Z1435 124),Z5524,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2582,(R Z7252 u30 30),Z2582,Z2582⟩,Z3763⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z5091 u86 86) u91 91) u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1770,(R (R Z5718 u103 103) u107 107),Z1770,Z1770⟩,⟨(R u120 Z2902 120),(R Z7460 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,(R (R Z4120 u15 15) u127 127)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z5217 u87 87) u91 91) u115 115),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1982,(R Z6309 u30 30),Z1982,Z1982⟩,⟨Z3335,(R Z7659 u64 64),Z3335,Z3335⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4686,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1134,(R Z5402 u127 127),Z1134,Z1134⟩,⟨Z2406,(R Z7015 u64 64),Z2406,Z2406⟩,⟨Z3614,(R Z7828 u46 46),Z3614,Z3614⟩⟩,⟨⟨Z387,(R (R (R Z5003 u15 15) u103 103) u107 107),Z387,Z387⟩,⟨(R u78 Z1545 78),(R (R Z5550 u106 106) u127 127),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7288 u46 46),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3806⟩,⟨⟨(R u78 Z684 78),(R (R Z5129 u86 86) u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u4 Z1833 4),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2951 57),(R Z7511 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4182 u86 86)⟩,⟨⟨Z865,(R Z5251 u87 87),Z865,Z865⟩,⟨(R u120 Z2068 120),(R (R Z6567 u30 30) u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3384,(R Z7694 u30 30),Z3384,Z3384⟩,Z4393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4512 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,(R Z5290 u87 87),Z940,Z940⟩,⟨Z2198,Z6853,Z2198,Z2198⟩,⟨Z3446,(R (R Z7758 u30 30) u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4915 u15 15) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1254 57),(R (R Z5458 u91 91) u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7117 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3684⟩,⟨⟨Z517,(R (R Z5031 u15 15) u115 115),Z517,Z517⟩,⟨(R u32 Z1623 32),(R (R Z5662 u103 103) u127 127),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2753,(R Z7382 u64 64),Z2753,Z2753⟩,Z3878⟩,⟨⟨Z732,(R (R Z5158 u86 86) u107 107),Z732,Z732⟩,⟨(R u53 Z1891 53),(R (R Z5801 u107 107) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7585,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4568 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z990 4),Z5328,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u124 Z2287 124),(R Z6916 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3505,(R Z7786 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4943 u15 15) u107 107),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1344,(R Z5488 u91 91),Z1344,Z1344⟩,⟨Z2501,(R Z7192 u30 30),Z2501,Z2501⟩,Z3729⟩,⟨⟨(R u4 Z566 4),(R (R Z5065 u86 86) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1729,Z5691,Z1729,Z1729⟩,⟨(R u53 Z2819 53),Z7439,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4073 u15 15)⟩,⟨⟨Z748,(R (R Z5192 u86 86) u127 127),Z748,Z748⟩,⟨(R Z1949 u46 46),(R Z5845 u115 115),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z3235 u64 64),Z7638,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4626,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5374 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2382,(R Z6991 u64 64),Z2382,Z2382⟩,⟨Z3575,(R Z7808 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4974 u15 15) u115 115),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1459,(R Z5531 u127 127),Z1459,Z1459⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7261 u46 46),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3782⟩,⟨⟨(R u78 Z629 78),(R (R Z5095 u86 86) u91 91),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1789,(R (R (R Z5724 u103 103) u107 107) u127 127),Z1789,Z1789⟩,⟨(R u120 Z2907 120),(R Z7470 u46 46),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R Z4136 u86 86)⟩,⟨⟨(R u78 Z797 78),(R (R Z5224 u87 87) u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1990,(R Z6489 u64 64),Z1990,Z1990⟩,⟨Z3351,Z7668,Z3351,Z3351⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4701 u115 115),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R Z5417 u127 127),Z1146,Z1146⟩,⟨Z2413,(R Z7026 u64 64),Z2413,Z2413⟩,⟨Z3629,Z7834,Z3629,Z3629⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5007 u15 15) u103 103) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1555 32),(R Z5557 u107 107),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2724 53),(R Z7297 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3830⟩,⟨⟨(R u78 Z688 78),(R Z5136 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u4 Z1838 4),(R Z5766 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2955 57),(R Z7528 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4188 u86 86) u127 127)⟩,⟨⟨Z887,(R (R Z5260 u87 87) u103 103),Z887,Z887⟩,⟨(R u120 Z2076 120),Z6728,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3390,Z7702,Z3390,Z3390⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4528 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R Z5296 u87 87),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,⟨(R Z2212 u59 59),(R Z6870 u46 46),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3471,(R (R Z7763 u30 30) u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4923 u15 15) u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1310 u30 30),(R (R Z5465 u91 91) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2482,(R (R Z7136 u30 30) u64 64),Z2482,Z2482⟩,Z3692⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z5037 u15 15) u115 115),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1659,(R Z5666 u106 106),Z1659,Z1659⟩,⟨(R u53 Z2761 53),(R Z7392 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3882⟩,⟨⟨Z736,(R Z5165 u86 86),Z736,Z736⟩,⟨(R u117 Z1917 117),(R (R Z5816 u107 107) u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7590 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,(R (R Z4250 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4585 u106 106) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5339 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2318 u46 46),(R Z6942 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3534,(R Z7791 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4952 u15 15) u91 91),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1358,(R Z5497 u91 91),Z1358,Z1358⟩,⟨Z2506,Z7220,Z2506,Z2506⟩,Z3737⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5072 u86 86) u87 87) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1738,(R Z5700 u115 115),Z1738,Z1738⟩,⟨(R u120 Z2891 120),(R Z7448 u30 30),(R u120 Z2891 120),(R u120 Z2891 120)⟩,(R (R Z4084 u15 15) u106 106)⟩,⟨⟨Z752,(R Z5206 u87 87),Z752,Z752⟩,⟨Z1963,(R (R Z5856 u115 115) u127 127),Z1963,Z1963⟩,⟨(R u120 Z3304 120),(R Z7647 u30 30),(R u120 Z3304 120),(R u120 Z3304 120)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4644,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5382 u107 107),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u78 Z2389 78),(R Z6998 u30 30),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3586,(R (R Z7814 u46 46) u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4993 u15 15) u107 107),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1472 u30 30),(R (R Z5537 u103 103) u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2639 u59 59),(R Z7274 u46 46),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3789⟩,⟨⟨Z638,(R Z5103 u86 86),Z638,Z638⟩,⟨(R (R (R Z1816 u103 103) u107 107) u115 115),(R Z5736 u103 103),(R (R (R Z1816 u103 103) u107 107) u115 115),(R (R (R Z1816 u103 103) u107 107) u115 115)⟩,⟨(R u120 Z2911 120),(R Z7482 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R (R Z4152 u86 86) u106 106)⟩,⟨⟨(R u1 Z817 1),(R Z5228 u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z6537 u30 30),Z2030,Z2030⟩,⟨Z3357,(R Z7681 u64 64),Z3357,Z3357⟩,Z4373⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4729 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R Z5425 u91 91),Z1182,Z1182⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R Z7033 u46 46) u64 64),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3637,(R (R Z7839 u46 46) u64 64),Z3637,Z3637⟩⟩,⟨⟨Z450,(R (R Z5013 u15 15) u106 106),Z450,Z450⟩,⟨(R u32 Z1562 32),(R Z5561 u115 115),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2729 53),(R Z7343 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3839⟩,⟨⟨(R u78 Z692 78),(R (R Z5141 u86 86) u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u68 Z1854 68),(R Z5772 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 (R u123 Z3085 123) 124),Z7547,(R u124 (R u123 Z3085 123) 124),(R u124 (R u123 Z3085 123) 124)⟩,(R Z4198 u87 87)⟩,⟨⟨Z905,(R (R Z5266 u87 87) u103 103),Z905,Z905⟩,⟨(R u57 Z2095 57),(R Z6783 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3417,(R Z7728 u46 46),Z3417,Z3417⟩,(R Z4473 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4545 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z5305 u87 87) u115 115),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2247,(R (R Z6880 u46 46) u64 64),Z2247,Z2247⟩,⟨Z3488,(R (R Z7768 u30 30) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4928 u15 15) u87 87) u107 107),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1326,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1326,Z1326⟩,⟨Z2488,(R Z7151 u64 64),Z2488,Z2488⟩,Z3712⟩,⟨⟨(R u4 Z551 4),(R (R Z5049 u15 15) u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1692 65),(R Z5672 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7420,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3886⟩,⟨⟨Z740,(R Z5172 u86 86),Z740,Z740⟩,⟨Z1928,(R Z5823 u115 115),Z1928,Z1928⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7601 u46 46),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩,(R Z4277 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4596 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),Z5355,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2325,Z6964,Z2325,Z2325⟩,⟨Z3550,(R Z7796 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4960 u15 15) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1395 32),(R (R Z5508 u91 91) u127 127),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3756⟩,⟨⟨(R u68 Z590 68),(R Z5082 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1760 u106 106),(R (R Z5711 u103 103) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2895 120),(R (R Z7452 u30 30) u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩,(R (R Z4101 u15 15) u115 115)⟩,⟨⟨Z756,(R (R (R Z5211 u87 87) u91 91) u103 103),Z756,Z756⟩,⟨Z1972,(R Z6061 u30 30),Z1972,Z1972⟩,⟨Z3319,(R (R Z7651 u30 30) u64 64),Z3319,Z3319⟩,(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4669 u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1098 u30 30),Z5390,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2401,(R Z7008 u64 64),Z2401,Z2401⟩,⟨Z3594,(R Z7823 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4997 u15 15) u115 115),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5543 u106 106),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7280,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3799⟩,⟨⟨(R u78 Z680 78),(R Z5109 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u4 Z1825 4),(R (R Z5745 u103 103) u115 115),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2926 57),Z7490,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4166 u86 86)⟩,⟨⟨(R u65 Z840 65),(R (R Z5247 u87 87) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2052,(R (R Z6553 u30 30) u46 46),Z2052,Z2052⟩,⟨Z3375,(R Z7687 u64 64),Z3375,Z3375⟩,(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5444 u91 91) u106 106),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z7042,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3644,(R Z7844 u46 46),Z3644,Z3644⟩⟩,⟨⟨Z464,(R (R (R Z5020 u15 15) u106 106) u127 127),Z464,Z464⟩,⟨Z1571,Z5570,Z1571,Z1571⟩,⟨(R u53 Z2736 53),(R (R Z7361 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5148 u86 86) u106 106) u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u68 Z1862 68),(R (R Z5781 u106 106) u115 115),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z3095 124),(R (R Z7563 u46 46) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩,(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R Z916 u86 86),(R (R Z5270 u87 87) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2151,(R Z6819 u30 30),Z2151,Z2151⟩,⟨Z3424,(R Z7738 u30 30),Z3424,Z3424⟩,Z4488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4509 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z928,(R (R Z5283 u87 87) u107 107),Z928,Z928⟩,⟨Z2193,(R (R Z6847 u30 30) u64 64),Z2193,Z2193⟩,⟨Z3441,(R Z7754 u30 30),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4912 u15 15) u86 86) u107 107),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R (R Z5453 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2463,(R Z7081 u64 64),Z2463,Z2463⟩,⟨Z3675,(R (R Z7850 u46 46) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z493,(R (R (R Z5028 u15 15) u107 107) u127 127),Z493,Z493⟩,⟨(R u32 Z1611 32),(R (R Z5580 u115 115) u127 127),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2745 117),(R Z7376 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3875⟩,⟨⟨(R u78 Z701 78),(R (R Z5155 u86 86) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u53 Z1879 53),(R (R Z5795 u107 107) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7576,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z4233 u87 87) u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4560 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z986 4),(R (R Z5322 u91 91) u115 115),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2267 u60 60),Z6902,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3500,Z7782,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4937 u15 15) u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5482 u91 91),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2496,(R Z7167 u46 46),Z2496,Z2496⟩,Z3725⟩,⟨⟨(R u4 Z561 4),(R (R Z5061 u86 86) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1720,Z5685,Z1720,Z1720⟩,⟨Z2806,(R Z7433 u64 64),Z2806,Z2806⟩,(R (R Z4052 u15 15) u86 86)⟩,⟨⟨Z745,(R (R Z5182 u86 86) u127 127),Z745,Z745⟩,⟨(R Z1945 u46 46),(R Z5837 u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7622 u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩,Z4292⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4617 u107 107) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5367 u103 103),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6978 u46 46),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3569,(R Z7802 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u4 Z346 4),(R Z4971 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u124 Z1436 124),Z5525,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2585,(R (R Z7253 u30 30) u46 46),Z2585,Z2585⟩,Z3775⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z5092 u86 86) u91 91) u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1782,(R (R Z5719 u103 103) u107 107),Z1782,Z1782⟩,⟨(R u120 Z2904 120),Z7463,(R u120 Z2904 120),(R u120 Z2904 120)⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u78 Z785 78),(R (R Z5220 u87 87) u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1984,(R Z6361 u30 30),Z1984,Z1984⟩,⟨Z3337,Z7662,Z3337,Z3337⟩,(R (R Z4350 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4689 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5403 u115 115),Z1135,Z1135⟩,⟨Z2407,(R Z7018 u46 46),Z2407,Z2407⟩,⟨Z3615,(R (R Z7829 u46 46) u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5004 u15 15) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5551 u107 107),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R (R Z7289 u46 46) u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z3808⟩,⟨⟨(R u78 Z685 78),(R Z5130 u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u4 Z1834 4),(R Z5761 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2952 57),Z7515,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4185 u86 86) u127 127)⟩,⟨⟨Z879,(R Z5256 u87 87),Z879,Z879⟩,⟨(R u120 Z2070 120),Z6716,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3385,(R Z7695 u30 30),Z3385,Z3385⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4516 u103 103) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z5291 u87 87) u127 127),Z941,Z941⟩,⟨Z2202,(R Z6855 u64 64),Z2202,Z2202⟩,⟨Z3447,(R (R Z7759 u30 30) u46 46),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z187 1),(R (R (R Z4916 u15 15) u86 86) u115 115),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1288,(R (R Z5462 u91 91) u103 103),Z1288,Z1288⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7127 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R Z518 u15 15),(R Z5034 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5663 u106 106) u107 107),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z7384 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3879⟩,⟨⟨Z733,(R (R Z5159 u86 86) u107 107),Z733,Z733⟩,⟨(R u117 Z1903 117),(R Z5805 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3158,Z7586,Z3158,Z3158⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨Z35,(R (R Z4569 u106 106) u115 115),Z35,Z35⟩,⟨(R u68 Z999 68),Z5332,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2290 u106 106) u107 107),(R Z6931 u64 64),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,⟨Z3527,(R Z7787 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R Z303 u15 15),(R Z4944 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1346,(R Z5492 u91 91),Z1346,Z1346⟩,⟨Z2503,Z7197,Z2503,Z2503⟩,Z3732⟩,⟨⟨(R u68 Z574 68),(R (R Z5066 u86 86) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1734,(R Z5692 u127 127),Z1734,Z1734⟩,⟨(R u53 Z2820 53),Z7441,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4075 u15 15)⟩,⟨⟨Z749,(R (R Z5193 u87 87) u91 91),Z749,Z749⟩,⟨(R Z1950 u46 46),(R (R Z5846 u115 115) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z3237 u59 59),Z7640,(R Z3237 u59 59),(R Z3237 u59 59)⟩,Z4308⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4628,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5375 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u78 Z2383 78),(R Z6994 u30 30),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3577,(R Z7811 u64 64),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4978 u15 15) u127 127),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1469 u30 30),(R (R Z5533 u103 103) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7264 u64 64),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3783⟩,⟨⟨(R u78 Z632 78),(R (R Z5096 u86 86) u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5725 u103 103),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u120 Z2908 120),(R Z7473 u64 64),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4141 u86 86)⟩,⟨⟨(R u78 Z799 78),(R (R Z5225 u87 87) u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1995,(R Z6491 u64 64),Z1995,Z1995⟩,⟨Z3352,(R Z7669 u46 46),Z3352,Z3352⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4702 u115 115),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R Z5419 u91 91),Z1151,Z1151⟩,⟨Z2415,Z7028,Z2415,Z2415⟩,⟨Z3632,(R Z7836 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5010 u15 15) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1557 32),(R (R Z5558 u107 107) u127 127),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2725 53),(R Z7306 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3833⟩,⟨⟨(R u78 Z689 78),(R (R Z5137 u86 86) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u68 Z1848 68),(R (R Z5767 u106 106) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2956 57),(R (R Z7530 u30 30) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4190 u87 87)⟩,⟨⟨Z888,(R (R Z5261 u87 87) u103 103),Z888,Z888⟩,⟨(R Z2078 u103 103),(R Z6730 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3412,(R Z7704 u64 64),Z3412,Z3412⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4529 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R (R Z5297 u87 87) u127 127),(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,⟨Z2242,(R Z6873 u64 64),Z2242,Z2242⟩,⟨Z3472,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4925 u15 15) u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1311 u30 30),(R (R Z5466 u91 91) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2484,Z7140,Z2484,Z2484⟩,Z3696⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z5040 u15 15),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5667 u106 106) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2762 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3883⟩,⟨⟨Z737,(R Z5166 u86 86),Z737,Z737⟩,⟨(R Z1919 u103 103),Z5817,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7592 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,(R (R Z4252 u87 87) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4588 u106 106) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5352 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2319 u46 46),(R Z6945 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3538,(R (R Z7793 u46 46) u64 64),Z3538,Z3538⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z4954 u15 15) u91 91),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R Z1363 u59 59),(R (R Z5498 u91 91) u127 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7224,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3738⟩,⟨⟨(R u68 Z586 68),(R Z5076 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1741,(R Z5707 u127 127),Z1741,Z1741⟩,⟨(R u120 Z2892 120),(R (R Z7449 u30 30) u46 46),(R u120 Z2892 120),(R u120 Z2892 120)⟩,(R (R Z4088 u15 15) u107 107)⟩,⟨⟨Z753,(R (R Z5207 u87 87) u127 127),Z753,Z753⟩,⟨Z1965,(R Z5862 u127 127),Z1965,Z1965⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7648 u30 30) u46 46),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4648 u127 127),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1082,(R Z5383 u107 107),Z1082,Z1082⟩,⟨(R u78 Z2390 78),(R (R Z7000 u30 30) u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3589,(R Z7819 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z367 68),(R Z4994 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5540 u103 103),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2666,Z7275,Z2666,Z2666⟩,Z3793⟩,⟨⟨Z640,(R (R Z5106 u86 86) u107 107),Z640,Z640⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R Z5737 u103 103) u127 127),(R (R (R Z1817 u103 103) u107 107) u115 115),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩,⟨(R u57 Z2916 57),(R Z7484 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4156 u86 86) u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5230 u87 87) u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2032,(R Z6541 u30 30),Z2032,Z2032⟩,⟨Z3359,(R Z7683 u46 46),Z3359,Z3359⟩,Z4375⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4730 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1183,(R Z5429 u91 91),Z1183,Z1183⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z7035 u64 64),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3639,(R Z7841 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z456,(R (R Z5014 u15 15) u106 106),Z456,Z456⟩,⟨Z1564,(R Z5565 u127 127),Z1564,Z1564⟩,⟨(R u53 Z2731 53),(R Z7357 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3840⟩,⟨⟨(R u78 Z693 78),(R (R Z5142 u86 86) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u68 Z1857 68),(R (R Z5773 u106 106) u127 127),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 (R u123 Z3086 123) 124),(R Z7551 u64 64),(R u124 (R u123 Z3086 123) 124),(R u124 (R u123 Z3086 123) 124)⟩,(R Z4200 u87 87)⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5267 u87 87) u103 103) u127 127),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2138,(R Z6789 u46 46),Z2138,Z2138⟩,⟨Z3418,(R (R Z7729 u46 46) u64 64),Z3418,Z3418⟩,(R Z4474 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4548 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z978 4),(R (R Z5312 u87 87) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2249,(R Z6882 u64 64),Z2249,Z2249⟩,⟨Z3489,Z7773,Z3489,Z3489⟩⟩,⟨⟨Z228,(R (R Z4929 u15 15) u87 87),Z228,Z228⟩,⟨Z1328,(R (R Z5475 u91 91) u107 107),Z1328,Z1328⟩,⟨Z2489,Z7155,Z2489,Z2489⟩,Z3713⟩,⟨⟨(R u4 Z554 4),(R (R Z5056 u15 15) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1698 65),(R Z5673 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7429,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,(R Z3914 u91 91)⟩,⟨⟨Z741,(R (R Z5173 u86 86) u115 115),Z741,Z741⟩,⟨Z1931,Z5826,Z1931,Z1931⟩,⟨(R (R Z3206 u122 122) u125 125),Z7602,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩,Z4284⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4600 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5356,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z6967 u46 46),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3563,Z7797,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4964 u15 15) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1396,(R Z5521 u103 103),Z1396,Z1396⟩,⟨Z2560,(R Z7238 u30 30),Z2560,Z2560⟩,Z3758⟩,⟨⟨(R u68 Z592 68),(R (R Z5087 u86 86) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1762 u106 106),(R (R Z5715 u103 103) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2897 120),Z7456,(R u120 Z2897 120),(R u120 Z2897 120)⟩,(R (R Z4104 u15 15) u115 115)⟩,⟨⟨Z758,(R (R (R Z5212 u87 87) u91 91) u106 106),Z758,Z758⟩,⟨Z1974,(R Z6129 u30 30),Z1974,Z1974⟩,⟨Z3321,Z7655,Z3321,Z3321⟩,(R (R Z4336 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4671 u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1099,Z5391,Z1099,Z1099⟩,⟨Z2402,Z7009,Z2402,Z2402⟩,⟨Z3595,Z7824,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z377 68),(R Z5000 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5544 u106 106),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u124 (R u120 Z2703 120) 124),(R Z7282 u64 64),(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3800⟩,⟨⟨(R u78 Z681 78),(R (R Z5110 u86 86) u115 115),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u4 Z1827 4),(R (R (R Z5746 u103 103) u115 115) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2927 57),Z7495,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4169 u86 86) u115 115)⟩,⟨⟨(R u65 Z843 65),(R (R Z5248 u87 87) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2053 u56 56),(R Z6557 u30 30),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3376,(R Z7688 u30 30),Z3376,Z3376⟩,(R Z4385 u107 107)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4906 u15 15) u86 86) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),(R (R Z5445 u91 91) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7048,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3645,(R (R Z7845 u46 46) u64 64),Z3645,Z3645⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z5021 u15 15) u107 107),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R Z5571 u127 127),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127)⟩,⟨(R u117 Z2737 117),Z7365,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩,⟨⟨(R u78 Z697 78),(R (R Z5149 u86 86) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u68 Z1863 68),(R (R (R Z5782 u106 106) u115 115) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z3096 124),(R Z7566 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R (R Z4218 u87 87) u107 107)⟩,⟨⟨Z917,(R (R Z5275 u87 87) u106 106),Z917,Z917⟩,⟨Z2156,(R Z6825 u46 46),Z2156,Z2156⟩,⟨Z3425,(R (R Z7740 u30 30) u64 64),Z3425,Z3425⟩,Z4489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25707 ok25707)
