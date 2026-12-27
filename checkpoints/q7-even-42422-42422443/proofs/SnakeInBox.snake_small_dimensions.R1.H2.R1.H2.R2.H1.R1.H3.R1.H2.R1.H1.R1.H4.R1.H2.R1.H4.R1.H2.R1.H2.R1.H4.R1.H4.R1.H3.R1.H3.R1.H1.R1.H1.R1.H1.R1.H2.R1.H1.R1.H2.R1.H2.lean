import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s9640 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 69825364418639) (lf 1026932871938080844) (lf 77978150488493595035746308)) (node (lf 499733) (lf 17114718439) (lf 82469680529430) (lf 499733)) (node (lf 1450033) (lf 3383707) (lf 1450033) (lf 1450033)) (node (lf 15638077641) (lf 15301910628) (lf 15638077641) (lf 15638077641))) (node (node (lf 1384593) (lf 107598678076771388835266596) (lf 936830092997951508) (lf 1384593)) (node (lf 52228882882575) (lf 2007157) (lf 7010555471708161441828) (lf 52228882882575)) (node (lf 93091568025196665124454420) (lf 3391845) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644900102929465414) (lf 139648580960286) (lf 100949364644900102929465414) (lf 100949364644900102929465414))) (node (node (lf 5436219409) (lf 892971) (lf 1044959919126413348) (lf 5436219409)) (node (lf 1368103) (lf 8523800679) (lf 1368103) (lf 1368103)) (node (lf 68723570860077) (lf 3219847) (lf 68723570860077) (lf 68723570860077)) (node (lf 46734814781461) (lf 786486) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 10805780629) (lf 7315693613) (lf 7010555458514021908492) (lf 10805780629)) (node (lf 12550758539) (lf 2056411) (lf 12550758539) (lf 12550758539)) (node (lf 69823216705583) (lf 11678031918) (lf 69823216705583) (lf 69823216705583)) (node (lf 137453652033738) (lf 786516) (lf 137453652033738) (lf 137453652033738)))) (node (node (node (lf 1220741) (lf 6510288929) (lf 119853210615892) (lf 1220741)) (node (lf 34636831121435) (lf 16040714415) (lf 846759199626461206) (lf 34636831121435)) (node (lf 97318457376912) (lf 3211569) (lf 97318457376912) (lf 97318457376912)) (node (lf 13893214411) (lf 17046741118) (lf 13893214411) (lf 13893214411))) (node (node (lf 1646761) (lf 1071984270166999238) (lf 138001326243866) (lf 1646761)) (node (lf 104464276177038) (lf 8389566549) (lf 104464276177038) (lf 104464276177038)) (node (lf 66524279136309) (lf 3457383) (lf 66524279136309) (lf 66524279136309)) (node (lf 62128917192783) (lf 95663954509870) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 14026940557) (lf 1941675) (lf 1022435875822960708) (lf 14026940557)) (node (lf 11879653541) (lf 7986798647) (lf 11879653541) (lf 11879653541)) (node (lf 8389107765) (lf 3473789) (lf 8389107765) (lf 8389107765)) (node (lf 53332287348821) (lf 1144016568389992506) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 3959676955) (lf 15906676909) (lf 675618015739559950) (lf 3959676955)) (node (lf 103915728511117) (lf 16980484285) (lf 103915728511117) (lf 103915728511117)) (node (lf 140200551866543) (lf 1089590) (lf 140200551866543) (lf 140200551866543)) (node (lf 745549) (lf 136353804124246) (lf 745549) (lf 745549)))) (node (node (node (lf 1237127) (lf 843875) (lf 1135026961187078234) (lf 1237127)) (node (lf 52229017165847) (lf 974965) (lf 87967238717466) (lf 52229017165847)) (node (lf 12550840499) (lf 3359031) (lf 12550840499) (lf 12550840499)) (node (lf 14698504331) (lf 125353251864660) (lf 14698504331) (lf 14698504331))) (node (node (lf 13624270987) (lf 66527500755045) (lf 1022418281220735008) (lf 13624270987)) (node (lf 10805821584) (lf 16980582645) (lf 10805821584) (lf 10805821584)) (node (lf 94905178124558541550665770) (lf 3482023) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 114912791167120) (lf 1144009971320225838) (lf 114912791167120) (lf 114912791167120))) (node (node (lf 14161207443) (lf 1859755) (lf 1044959922079203408) (lf 14161207443)) (node (lf 3154485291) (lf 13872496543863466164280) (lf 3154485291) (lf 3154485291)) (node (lf 139100906021037) (lf 3441023) (lf 139100906021037) (lf 139100906021037)) (node (lf 136354006221000) (lf 13691125836) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 2214813717) (lf 7584211047) (lf 6936696425724523053070) (lf 2214813717)) (node (lf 8707709976289488486540) (lf 14093884496544902529086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14161633475) (lf 1089620) (lf 14161633475) (lf 14161633475)) (node (lf 794701) (lf 917600) (lf 794701) (lf 794701)))) (node (node (node (lf 1253509) (lf 1859747) (lf 124803965206540) (lf 1253509)) (node (lf 34636696870935) (lf 2007267) (lf 855771896439357472) (lf 34636696870935)) (node (lf 12550824083) (lf 3473723) (lf 12550824083) (lf 12550824083)) (node (lf 1062963875027697860) (lf 136348368306272) (lf 1062963875027697860) (lf 1062963875027697860))) (node (node (lf 6420178585566483398790) (lf 1117020816129425576) (lf 1022435873407041568) (lf 6420178585566483398790)) (node (lf 55528894275619) (lf 16980549813) (lf 55528894275619) (lf 55528894275619)) (node (lf 1126004372998078634) (lf 3375481) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14698602707) (lf 963869282075836468) (lf 14698602707) (lf 14698602707))) (node (node (lf 98966248267908) (lf 8389533805) (lf 6936642381429482881036) (lf 98966248267908)) (node (lf 11611234467) (lf 1007707) (lf 11611234467) (lf 11611234467)) (node (lf 1564735) (lf 10604306462) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 136353267253326) (lf 1794139) (lf 1794139))) (node (node (lf 270357) (lf 8523735143) (lf 6936696429023057936404) (lf 270357)) (node (lf 91277957943849737030778894) (lf 2081020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 56630687948871) (lf 786437) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690001951) (lf 126459138850916) (lf 53332690001951) (lf 53332690001951))))) (node (node (node (node (lf 1335429) (lf 6510338129) (lf 113257214640206) (lf 1335429)) (node (lf 499725) (lf 16040911023) (lf 6936696430122569564182) (lf 499725)) (node (lf 62125695688749) (lf 3375405) (lf 62125695688749) (lf 62125695688749)) (node (lf 15638143177) (lf 1089648) (lf 15638143177) (lf 15638143177))) (node (node (lf 1646737) (lf 9003074085041039229092) (lf 1022435872601735188) (lf 1646737)) (node (lf 52231030431767) (lf 8121131109) (lf 7231916400593078714404) (lf 52231030431767)) (node (lf 103915996881045) (lf 3457381) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 102266124582956) (lf 1712209) (lf 1712209))) (node (node (lf 9731956877) (lf 909355) (lf 1022431476971077688) (lf 9731956877)) (node (lf 56628540203047) (lf 8523800663) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107771) (lf 3375485) (lf 8389107771) (lf 8389107771)) (node (lf 5973385285) (lf 139646433230902) (lf 5973385285) (lf 5973385285))) (node (node (lf 14563877013) (lf 8389500973) (lf 6936642382528994508814) (lf 14563877013)) (node (lf 1417261) (lf 2056379) (lf 1417261) (lf 1417261)) (node (lf 69823216672815) (lf 95666437783598) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510305365) (lf 15301640276) (lf 6510305365) (lf 6510305365)))) (node (node (node (lf 1351813) (lf 6510223393) (lf 138546787385428) (lf 1351813)) (node (lf 52229017165851) (lf 13577312605488510992464) (lf 855766398881218582) (lf 52229017165851)) (node (lf 3691421747) (lf 3375413) (lf 3691421747) (lf 3691421747)) (node (lf 14698520779) (lf 112159112200268) (lf 14698520779) (lf 14698520779))) (node (node (lf 7379454317793767374980) (lf 1071984270166999206) (lf 118753900298266) (lf 7379454317793767374980)) (node (lf 6509830175) (lf 7852564565) (lf 6509830175) (lf 6509830175)) (node (lf 136351858458792) (lf 3359083) (lf 136351858458792) (lf 136351858458792)) (node (lf 62128917192781) (lf 837765194645454894) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 11879587985) (lf 1958115) (lf 1044959921273897028) (lf 11879587985)) (node (lf 15637749925) (lf 2039929) (lf 15637749925) (lf 15637749925)) (node (lf 8389107757) (lf 3359103) (lf 8389107757) (lf 8389107757)) (node (lf 66526426882133) (lf 113263388508236) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 3959644179) (lf 16980484301) (lf 720654007852548110) (lf 3959644179)) (node (lf 6936768500368374268044) (lf 1139548161054703804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 140200551768223) (lf 12483338298) (lf 140200551768223) (lf 140200551768223)) (node (lf 1024091) (lf 14630518874) (lf 1024091) (lf 1024091)))) (node (node (node (lf 1187975) (lf 1876195) (lf 1035953265466703968) (lf 1187975)) (node (lf 52229017165839) (lf 958515) (lf 103360401735706) (lf 52229017165839)) (node (lf 12148170915) (lf 3359035) (lf 12148170915) (lf 12148170915)) (node (lf 42336231399437) (lf 125353251864672) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 774698310208405636) (lf 66528037642343) (lf 1130506871300915232) (lf 774698310208405636)) (node (lf 10805772432) (lf 16712114405) (lf 10805772432) (lf 10805772432)) (node (lf 94905178124558541550665754) (lf 3359091) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 114912656949392) (lf 102266661453876) (lf 114912656949392) (lf 114912656949392))) (node (node (lf 945853788350218387) (lf 1663147) (lf 1044959922616074328) (lf 945853788350218387)) (node (lf 3959791659) (lf 1121530463204868280) (lf 3959791659) (lf 3959791659)) (node (lf 139100905971885) (lf 3473791) (lf 139100905971885) (lf 139100905971885)) (node (lf 119311374549144) (lf 13825114190) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 270363) (lf 8523751535) (lf 720654012013346830) (lf 270363)) (node (lf 8707709974640019669132) (lf 17114718399) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 55531042086981) (lf 1106004) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389304397) (lf 16643981408) (lf 8389304397) (lf 8389304397)))) (node (node (node (lf 1384581) (lf 57731139018789) (lf 1022405085738827788) (lf 1384581)) (node (lf 52228882915351) (lf 2007251) (lf 936836689732173856) (lf 52228882915351)) (node (lf 31339638464533) (lf 3522875) (lf 31339638464533) (lf 31339638464533)) (node (lf 936861435992506508) (lf 113260301500446) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 7600770206283894702214) (lf 1049465172316979368) (lf 124805307940896) (lf 7600770206283894702214)) (node (lf 55528894341157) (lf 8121147495) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548349) (lf 3424633) (lf 1548349) (lf 1548349)) (node (lf 14698569923) (lf 1026919677798547508) (lf 14698569923) (lf 14698569923))) (node (node (lf 963857191810515078) (lf 7584194637) (lf 720652908340920332) (lf 963857191810515078)) (node (lf 12550774955) (lf 1007675) (lf 12550774955) (lf 12550774955)) (node (lf 34638576148527) (lf 11543814188) (lf 34638576148527) (lf 34638576148527)) (node (lf 16779010258) (lf 139651802185806) (lf 16779010258) (lf 16779010258))) (node (node (lf 270349) (lf 7449927727) (lf 720658405899059222) (lf 270349)) (node (lf 105015240155279) (lf 2081016) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027399365) (lf 1089632) (lf 14027399365) (lf 14027399365)) (node (lf 69825498701903) (lf 15301738596) (lf 69825498701903) (lf 69825498701903))))) (node (node (node (node (lf 7158066364012550996100) (lf 6510338081) (lf 1026938369496236116) (lf 7158066364012550996100)) (node (lf 18144022454295) (lf 17114718415) (lf 7010483406417541988374) (lf 18144022454295)) (node (lf 11215841098488869093392) (lf 3440943) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1663051) (lf 16644087928) (lf 1663051) (lf 1663051))) (node (node (lf 1384601) (lf 9003074083391570215076) (lf 1044959918052671508) (lf 1384601)) (node (lf 87971601760398) (lf 8121131093) (lf 7674728330355460833316) (lf 87971601760398)) (node (lf 9002857884217955877012) (lf 3408231) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412365) (lf 11543511084) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 11879456911) (lf 109412288176133264657432618) (lf 1022435875017654328) (lf 11879456911)) (node (lf 1384489) (lf 8523800631) (lf 1384489) (lf 1384489)) (node (lf 4094074925) (lf 3416479) (lf 4094074925) (lf 4094074925)) (node (lf 5704818709) (lf 12483035194) (lf 5704818709) (lf 5704818709))) (node (node (lf 12416458905) (lf 16980484325) (lf 675618011176157198) (lf 12416458905)) (node (lf 33538124849165) (lf 14020088513050675347516) (lf 33538124849165) (lf 33538124849165)) (node (lf 69823216672799) (lf 12080685108) (lf 69823216672799) (lf 69823216672799)) (node (lf 794715) (lf 16643981396) (lf 794715) (lf 794715)))) (node (node (node (lf 1613957) (lf 1859683) (lf 139646433230932) (lf 1613957)) (node (lf 18144022421519) (lf 13577312605488510992432) (lf 846764694902669338) (lf 18144022421519)) (node (lf 3959857203) (lf 3424565) (lf 3959857203) (lf 3959857203)) (node (lf 14698537163) (lf 112159112298572) (lf 14698537163) (lf 14698537163))) (node (node (lf 9597722763) (lf 1908841) (lf 127558583386138) (lf 9597722763)) (node (lf 88521290481808) (lf 7852564533) (lf 88521290481808) (lf 88521290481808)) (node (lf 136351858458776) (lf 3408241) (lf 136351858458776) (lf 136351858458776)) (node (lf 114912791199944) (lf 11677728814) (lf 114912791199944) (lf 114912791199944))) (node (node (lf 14027202705) (lf 1958091) (lf 1022435876628267088) (lf 14027202705)) (node (lf 15637881001) (lf 66527500640313) (lf 15637881001) (lf 15637881001)) (node (lf 103916399665325) (lf 3383707) (lf 103916399665325) (lf 103916399665325)) (node (lf 66526963769431) (lf 13690896460) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 3959644171) (lf 16980484269) (lf 846754799297970190) (lf 3959644171)) (node (lf 8707709976289488486564) (lf 2089087) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 139650796044462) (lf 13691297868) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389402709) (lf 15301640288) (lf 8389402709) (lf 8389402709)))) (node (node (node (lf 1253511) (lf 1892579) (lf 125351842578528) (lf 1253511)) (node (lf 52231030448159) (lf 974899) (lf 104459913379866) (lf 52231030448159)) (node (lf 12148170899) (lf 3391803) (lf 12148170899) (lf 12148170899)) (node (lf 5436448837) (lf 126452763508832) (lf 5436448837) (lf 5436448837))) (node (node (lf 918813498284261508) (lf 66528037642341) (lf 1022424878290599968) (lf 918813498284261508)) (node (lf 8338730055520019054755) (lf 16712114357) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1126004373065261226) (lf 3391859) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 5839167571) (lf 12080382004) (lf 5839167571) (lf 5839167571))) (node (node (lf 5704687637) (lf 9224444023323630321834) (lf 666609712409772044) (lf 5704687637)) (node (lf 3959808043) (lf 1024123) (lf 3959808043) (lf 3959808043)) (node (lf 138551150198964) (lf 3539327) (lf 138551150198964) (lf 138551150198964)) (node (lf 136354006220952) (lf 13825212494) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 221205) (lf 7584211023) (lf 720657306387431444) (lf 221205)) (node (lf 8707709976289488437388) (lf 140204511707326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1026930679425286276) (lf 14362386518) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 696397) (lf 16912449632) (lf 696397) (lf 696397)))) (node (node (node (lf 1646725) (lf 107598678076773038304280644) (lf 1044959917515800588) (lf 1646725)) (node (lf 52228882915343) (lf 1859795) (lf 972865486751203360) (lf 52228882915343)) (node (lf 93091568025198314593337364) (lf 3547567) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062962225558880396) (lf 10603888670) (lf 1062962225558880396) (lf 1062962225558880396))) (node (node (lf 7600842271574581174406) (lf 9150634525732254580904) (lf 1044959918857977888) (lf 7600842271574581174406)) (node (lf 99517413499043) (lf 8121147479) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094124085) (lf 3449251) (lf 4094124085) (lf 4094124085)) (node (lf 14698569875) (lf 102261024309302) (lf 14698569875) (lf 14698569875))) (node (node (lf 10805780631) (lf 7584194605) (lf 6936696424625011425292) (lf 10805780631)) (node (lf 12550791339) (lf 2072827) (lf 12550791339) (lf 12550791339)) (node (lf 34638576148511) (lf 95666437537838) (lf 34638576148511) (lf 34638576148511)) (node (lf 16779010250) (lf 14362001492) (lf 16779010250) (lf 16779010250))) (node (node (lf 499745) (lf 8523735119) (lf 846759197344481302) (lf 499745)) (node (lf 105015105872015) (lf 2064632) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638012101) (lf 786439) (lf 15638012101) (lf 15638012101)) (node (lf 53332689936415) (lf 15435956326) (lf 53332689936415) (lf 53332689936415))))) (node (node (node (node (lf 1155205) (lf 6510288977) (lf 1035945568885194836) (lf 1155205)) (node (lf 18144022454287) (lf 17114718383) (lf 720658410059857942) (lf 18144022454287)) (node (lf 797232803100295312) (lf 3457327) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5302231115) (lf 16912523388) (lf 5302231115) (lf 5302231115))) (node (node (lf 1646745) (lf 108203214782563847118798886) (lf 124805307432986) (lf 1646745)) (node (lf 104464343359638) (lf 8389566565) (lf 104464343359638) (lf 104464343359638)) (node (lf 93696104730989123407855654) (lf 3424615) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843434573) (lf 138550008840236) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 10805715085) (lf 1941707) (lf 1044959920468590648) (lf 10805715085)) (node (lf 15637749927) (lf 7986798679) (lf 15637749927) (lf 15637749927)) (node (lf 68723570810925) (lf 3441021) (lf 68723570810925) (lf 68723570810925)) (node (lf 118761685926038) (lf 138550948364346) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 14563942553) (lf 15906676941) (lf 5903633721598635327502) (lf 14563942553)) (node (lf 90673421238059478307651620) (lf 16980549821) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 105015911243935) (lf 102263507337270) (lf 105015911243935) (lf 105015911243935)) (node (lf 745557) (lf 14362083414) (lf 745557) (lf 745557)))) (node (node (node (lf 1171591) (lf 827491) (lf 1144031961552781398) (lf 1171591)) (node (lf 34636831121431) (lf 13577312605488510795824) (lf 855771894291628058) (lf 34636831121431)) (node (lf 3959873587) (lf 3522869) (lf 3959873587) (lf 3959873587)) (node (lf 14698504387) (lf 8926265428) (lf 14698504387) (lf 14698504387))) (node (node (lf 11476787339) (lf 62129454243941) (lf 1022407286104293408) (lf 11476787339)) (node (lf 10805821592) (lf 7852433461) (lf 10805821592) (lf 10805821592)) (node (lf 1116994424494424216) (lf 3457393) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 114912791199888) (lf 95665028595758) (lf 114912791199888) (lf 114912791199888))) (node (node (lf 10134659219) (lf 1859787) (lf 124808529166416) (lf 10134659219)) (node (lf 1400875) (lf 13872496543863466164312) (lf 1400875) (lf 1400875)) (node (lf 139100906021045) (lf 3408255) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526963769429) (lf 13690994764) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 6107389979) (lf 15906480301) (lf 78071634018318) (lf 6107389979)) (node (lf 8707655931444491223180) (lf 14093884496544902529118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5570601027) (lf 13825515598) (lf 5570601027) (lf 5570601027)) (node (lf 794709) (lf 15435874400) (lf 794709) (lf 794709)))) (node (node (node (lf 1187973) (lf 1859779) (lf 126451354222688) (lf 1187973)) (node (lf 17044242358287) (lf 111830139851395718072385586) (lf 846764697184600096) (lf 17044242358287)) (node (lf 12550824099) (lf 3440955) (lf 12550824099) (lf 12550824099)) (node (lf 5167947789) (lf 8926396512) (lf 5167947789) (lf 5167947789))) (node (node (lf 43433863667727) (lf 1117020816129425608) (lf 1022431475360464928) (lf 43433863667727)) (node (lf 1351717) (lf 16980549861) (lf 1351717) (lf 1351717)) (node (lf 1126003273486450858) (lf 3424627) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6107603027) (lf 138550545711156) (lf 6107603027) (lf 6107603027))) (node (node (lf 98966046916740) (lf 7584194661) (lf 5903624713299868942348) (lf 98966046916740)) (node (lf 11745468587) (lf 1040507) (lf 11745468587) (lf 11745468587)) (node (lf 138551150198956) (lf 10604290078) (lf 138551150198956) (lf 138551150198956)) (node (lf 136354006106264) (lf 13825343566) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 221197) (lf 7584210991) (lf 936830091722440724) (lf 221197)) (node (lf 91277957943850287122169894) (lf 17114833145) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1630279) (lf 14630821978) (lf 1630279) (lf 1630279)) (node (lf 1024085) (lf 17046683744) (lf 1024085) (lf 1024085)))) (node (node (node (lf 1253521) (lf 107598678076773038304280612) (lf 1022405086275698708) (lf 1253521)) (node (lf 52231030431771) (lf 1728691) (lf 6936768495413189017636) (lf 52231030431771)) (node (lf 93091568007182266614972436) (lf 3457359) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1062963875027648652) (lf 10603986974) (lf 1062963875027648652) (lf 1062963875027648652))) (node (node (lf 7600842271574514024582) (lf 909421) (lf 1022435873675477028) (lf 7600842271574514024582)) (node (lf 8412526037914533249156) (lf 8121147447) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4094124077) (lf 3539321) (lf 4094124077) (lf 4094124077)) (node (lf 48933972369477) (lf 13825065014) (lf 48933972369477) (lf 48933972369477))) (node (node (lf 12416393367) (lf 8389501029) (lf 6493992581253686394892) (lf 12416393367)) (node (lf 12550758563) (lf 2089211) (lf 12550758563) (lf 12550758563)) (node (lf 69823216705591) (lf 837765197128482862) (lf 69823216705591) (lf 69823216705591)) (node (lf 137453652033738) (lf 14630469716) (lf 137453652033738) (lf 137453652033738))) (node (node (lf 172045) (lf 8523735087) (lf 855766396733440022) (lf 172045)) (node (lf 8781505959783715651750) (lf 3195139) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564335817) (lf 1106016) (lf 14564335817) (lf 14564335817)) (node (lf 69825498701855) (lf 112156629172300) (lf 69825498701855) (lf 69825498701855))))))
set_option maxRecDepth 524288 in
private def p9640 : Prog := (q (q (ReplayFast.packedGroup 6 0x13402f8027087a012418d83b4804f0b2c10982150432012c02380b3004e009403080bf047a01ac1da405f80420004109821500bd0136010821507de00a4136815300ca00041658063087a0084109804c80c7084c10a80cd047a009c097405f809a104c11a8416809b08c411984148053031c0108001042608541f683ef04620cb2010c0010596084c10a804d005205fc01081d7047900860a980290002018c01080b9087a01e4212405d83ca0f7a014c021009a000416581530426086402f8027005206040bd812f017e01640368067059a017202fc0010596084c10a805f046e073c05c845280bf00840a9800100be03140638067059a0b2c0a980b100b9031e00082cb0426085411b40c5804210e40a9802500b201e4211405f842e084c0ba82cb042a086405f823d00be112421f845304360f8a02fc1cd042a084c165823d00ce0b3402e80c7025e017c06240c78426085420382310809019e104843c80bb0824218402184da054c026802100020b2c10982150432085c03280670166009c012805d00c202fc11e8175018a01b40e681cf080e0ee4202823100d501b60368452818b0a740e3406d8426112421f84450846086c08d81c50775013600082cb02a6084c10a821904da0134032804b008e019c0598027004a018405f823d049e084c10b8175033201b40628449087e113421181950436071420040c5859a081c221406d88a2081c229404d80da013205cc0b9042608541fe823107f502e61098215046608d41fc406d84160814227404d886e080c21d40498426086406580be8043005c0108049009a0b22035c441084a046c223404b802e00640594001800207bc0f281e107bd00060a881530276084c10a826d01c60fcc151819707da0fbc1e283f1045e012c18880e900020cb421e400187e20ed41278213042a000411d818102fa0664020c3cf03ea0f82000c21507de084c1f6837d06f2092c128820d018a031c000815902c203fc1d64001845e095c13c82c1055a043416b830106a60d441a7832305fe0ca418a821d043e0a2c146816f047204cc05c8041020a01b403580010611012e032804a832f084c10a801d0036001c11d819680970a6402383310166012c1694331808e019a188c311083601cc20c431180f601dc2134197849e084c10a800d072a0e4c1cb819d045e0e3420e8197089501961888065002e02ca196c07308590c6e218842f0236107a188c04707a1012e1098215004e009411d40478042012c02382c885470fdc17b83f2833f0adc175411784de03ca019c2a3006502a6008800f0151038606f80af0271037e14f8116815f094c06f80e1015d05e616284ac822f077c0c8811680870c6c1aa84ac8077062c095403982f20b8c1008353063e068201ac311065900ce11a821c805b00b40218033006a00ec01c818983120a24198419b833e091c0cd428185020b7a1e8c06501650cc61378330875f09b415c82ea807700b4021803a869b12b41a2c4a702610d060c681de8193032405f4339852e0ce20d2c3d1034a0f5a031c06300b104d606d81348233046409b433d81ba04e219dc27f075d0cce06b80f08663035c12a432f845a08aa0ebc02503ad0c86055849c84d309a41124229829e0baa017c02f007d05de11681770451011619382e4807b011401e431d83960b3a164c213059102be17080ae84730b6c11c40f784ee03da10ec20f0439089e108822686230d141904297869a0a5a187c34d06210c3618e830e85ff0cc419742f5867a0cea177c33d061900061a08000852f0ccc14b400185fe0002098c2db026104ce16d8132843f083c10f40ed81b603b2171c27d05dd04ae170812a83730b840dc42df85be0bd20eec2e103b9076e17081da82730b8c09c41df85c2077a01ac007006902d610c80b480af002402b403f801e00fa027c009009d016e008805a807b003c01e4039801e00e201dc00f0075016600480588447084c111422b842a08aa114c215045102fe00580be82eb00340ba413585c604d209bc2e3026d0896109822485d70b7417541e185c20782073c2610176039a164c21904a202fc077406780ce02ca13dc21104f60b2425442d582c20b52254c0c3044d0b5613f829585aa0a5212fc2a704be0b9616a82e488c307cc1b841258012002c15a81248473035411c429585ca12a414a431f86620c7a1a5c19d06d90cde16d80d502b604c2191c33106450cd61a28335052d0ca619e8337052d0c6e18e831a86270cc419442f185b6057c255429586960c4c16b82f1052a04c2072c0e508c10786127829d03bd045e171829f022e046425881e083ab069c14741d183a2009c0ea432b84fe0b5c162816305e10c0616b82c104f20bc2122c30106560912259c1910963063c00240ed82a209b407642ef8586080417744af84e612b616b82f0864f12a41a54305860a0cf419340f781a2040c07b44ab821e04c2177c2d705dd12a61a68342860f0cc418341b98372076a0d7c0d704de062c12a4033800e00ca027c04f00ad06b61a68312804706b401181ae815f02bc0f04221841e0ab41308220824b0444092429b85ba09ac0c582eb0536077a096c2e10259129e1a78315868a0c5211cc10d0261088605d8220825b0634095c1b903c102c60968025025502be0dd81bd0009007e057801f016108de11b80290471) (ReplayFast.packedGroup 6 0xdac1b4816d01f20394250400d809a0e040018017003604240058365017600340a2849e801b04ec174800c804b00840048003002e006c084827f000e002c13680cb01da03bc09d836b019e010c1b4400d809a038c00180070016003407b83650702098405d80b308be128c0c28193069500261c3806700120e0c03780250092044c08180b906cd0126012806f00ce0024001805f06bd0096001802503ee0d8a012c06f07060964024802506cd01260338009070609cc003800b02c602e40308101027601241ad406f80ce01bc05f835a80130a8415482a700120e4205fc3830042040c1b480b980ce0e0c12c8273000e003419580bf06a501be0018017000e002c00d826f01b60424077406788c207dc1c5402582860584012405f80be0d72031c16306d1009606a80dc80430d84001c025023e000c03780c101ae041c010836907060dac1c38063064e019a012c06f0006054c012406780ce001c00580d303e604ec08b836c80df000c08f802106b60da4083806700de0e1c02f836b024a04ec0888383022a059405c835680bf0b1402f406f86b6000c08f810f06d604fc08f800306d2043c1b5802106b603e4139838280cf0aac1548381009a0e1a004c00b001a099c1124003820e047c005800d06ca000c0048381009a0acc1128267070e07cc1b6400986b602ec03383870012041c00b800b001a00741b6817306f606cc08d838280cf0d6c05d820f020e00840a3825f06920d1c1a1832305de08841b482af05ae0b14085829703820482004c107023a0ddc0f1837a80070d94083811f0042005c00480070006002c00e80d7070604641c0812906da09bc03380ef02760404095838705ba039c000811d06d606241bb837b00aa0dbc0d8806f035211da095c25704e6001c006825f069202fe17f80bf051d0466005800d023104a60fa8106824f011c1c2411f823e0e1208ec26b000e003408e411f808e008208ec18b0339025e04e8097090d02b6239809b08cd00861c48019002e006c00e802b03ce0ddc00c8017004202b400e81b903a60dd41ab837b039207e4190411b8356129208cc2b304d1043e0a78124820f006400b801b003a00aa073c151004903060a681248167083c122830301cd013615b80c0804b035c13680248097012c0264015802a02ca07bc01b002e041a07ac3f3006e103202ec0bd00ba0f8205ec1ef017903c601b838e8073061c01c402b86e20dcc01540e984da0baa06ec27f052a0374149834481bb12b4148829480c7057c03140d384b20b9202bc11900ad017e0a0805e819b0ad415c82fc818f042c157833481870b84074403383de00ca060c26501e902de087833680d3096c063406585c2085414181ae808f0bb4023405981a6016202fc10f02be017c172811f025d01661398042806f0f04019c033057e00dc0ac82a50596016409d812b029e0ed4094810b00aa0474185830d061e0cfc0938065018208b417d816905e60eb411580c307dd016605e8033006b0dfc1bd80ae806704e402383c5021e0b6c15f803702b20bcc1f8803502760ba4173805902d60eb406a827702620c6418b8323060e0c4c17f82ef05ea03c41f7803307da02dc1da8153074a097408180cd01ed00ce17a82a5041e00ca02cc03502760f14087803702b20e7c0348133062e01640dc80bc80b3043c16d82bf054a0b2c0e883e7036a072c2158328806b02f41e2813907e2043c16d829b00b20f3c1f6820f046a00d406e811a827307dc1fa412f80be011208fc343048606b4178403380660ca205bc2a50252015403280b7023d04561398060820b09cc13e840281f3034c02140f3830e0a2c0bb81a080670a9411a8032806f00dc05e837b06fe038205ec1e707d500de01b804785960bea01bc3c1078a043c14083ef006e011c1f38021022a0eb41f583f1018602f4082404785020fbc10883c1021e0b6c06e823307e100de1cf83c50782057414083ef07e209c4119804701e60f541d680d5006e030c13d830501f103c606180f082570b2c17e40dd854a06d406e411b87aa04b41f3411585be093409541138282034c13182d4820b0c9407840ff86a20b8a06ec2bd0672037207ac00d00160892010c287004102c608980b081e70a1c16f4033859e06fc01940f184e208cc15d822681b3084406c40eb831a077206ec2a501b902f615280bc81d30a240c6825481bb0af418e403584ea08d412b8173034e00cc01a828a81b30b1c19440cd851a030419740bd84220aec05e406b8226036403540cb8016001c02440c981b604440a68136818f09d40ea40af815e037c09b40c582d20cf205bc22d016e088a05fc1a3033502f616c81b7066902e606e8167027102d60c581dc81630a7c08a84b303bd01b60dd818f03bd01ae05e80b480cf09bc08b80c901e1011602284ac80cb04a415f82d080c309640304043858a010a01cc27d0071018e13981788067095c019404382be010c1784061808a05e202fc23f04820d3202cc265033d013620481f70821012e0f281eb03ce102a024c0eb049203d2023c28505bd00a60a983ae804f0f140af83c0804b002c00380f2804305ac16f400184da0a641758153049e084c10a826d00020b2c0108029009a017c013843d004a08f40c1818102fa10e421b8435033206540e183fe804b054c0128059005209b40a980010042)) (q (ReplayFast.packedGroup 5 0x1c4236401380260052000c00103ca000400b81ef07bd005e05a8074800f018c1d98143076d0006000800705ee00da003c04d07e900061fb80010036001c00b826b0041005e00080070036025c0a78034800f0f9c00383f100020b0c00d801d004a059c00b402580520564257835305fe02d407580248053005c0004025805601a200ec2c305ae054406d80990536015c09b8159053e12bc1a0834f00460f840da83b50072010c02a842080370f9c1f880010586012c01283f504e609641f082a9008a056400bc0a9002d00061e28001000f02f41f0400187ee0f9c023801b05f20ac4003808d00b20b740008065031200a41ea80ff05b60f841da83ef036a04341578086800f001c1d2813f00b1001e00d82f9003a09b400080d70186001a01cc3c1018e0ed2003c105058612b401c835305060fc404483cf07aa096c003403987e20f3c1ea83ef008600e200dc03707ce0be41d682c3011e006c256834f062a0ac404680b70781009603780c9004900ae01583f08133054409a409787d607a41e7405980b20fc2047c273067501a61ea8069079d023609d813f01d20e92044c3e707ee08041ea408784220ca406c82c1081d020e02183f080f3123404d848280ef01dc03c8498810301ec24780a308f501fe238809d091901f602181a480ef01dc03cc0790092120404a847e80f7026c04f848480f30224042848a80ef124404c848680e701cc1ee81cf07d101d60f781f1079901ce0e681c907c901be1fa8149076901360fb83e0804f01bc1d1814b078d00961fa814b0749007601383f68033007401280190122013201bc3f3006e0f82023c3f3008e03d202fc49700e6124a021c05f0085019e033807508b601fc23a407580ee01d422b4059874a0f1402c83c080df04fc0a183a680cf01e4039807b08a9010e02183ce807b03ec01e4063827a05241e3406180c60184040808308ad018e03e807900f61162030c45d00fe11e202fc1a903560f2a026c09308c90126042808f01221252021c1a707a900ae1d2810307590076012801d010a022c2344025804a0074056402588d611ec050849080430334114401d810e025a00dc01b07920f0c0ad83b08037006c1d581630779006e0b0815f07510066240808d08dd000e00180ae802f000c070400d800602c2005c00301bd00160018004801300241d081fd07b500260ff81fb0735001e13a82ff063e069c07940038006006400b801b003a0dec0f6802a80070e1c0018019002e006c00e82f7000e07bc015400781e20e62001c3890042018c0108009024e0e0c00180170036042413f82ed05ae001c005802506b60344081800d021e) (q (ReplayFast.packedGroup 4 0x160c88253048e001c01180ef00d6048c002800e8007002c0018333002d005600a805103b500560dc805a800f006c01080070002004401580150852022c21940158042000400880070016013c0158029004e007400a40298042019c0008021009e001c008802d003600a2016c01b00570084003805e804f0004008802900fe013c00e8060801700a401584928013002400540078012001a011c00902ad006e0048154800b05c40de8004802f0024013401385f20026004805c801b029c0064009800203ac00880b50026006c00480170046007c055849a803702d4020401385ee004c01b801b00e60744017401b806e004c00f8011015600b2009c037002203ac0ec81f903fa0efc00d8012805f007c1908010805b00ec0968023002e126a009c3df07a604b41ee400d801a0042002c191000900461cf81ef0739003e02980048017003c0054003801e000a002c005001f004c0078011005a00641ac402d8022003c052402b8912021424b4025805e00ac01f400d80ee0034012402b806200aa00ec01d005900ae00e8254802b024c00a402980f2022c048847c804b01dc0128081009211fa006c0950101002e005800d02a90096045807a8043000400f401d83c2017200dc03307b1005600a8470800300040dc805c802f01f4041401588c6) (ReplayFast.packedGroup 1 0x100ba077400a801f031a0934123806d05c200440068019003a00f401280fd0006002400280c50025))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9640 : (runProg 5 (evenMask 217) (s9640,get4 s9640 0) p9640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s9640 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2418,(R Z5666 u106 106),(R u1 Z18 1)⟩,⟨(R u46 (R u14 Z671 14) 46),(R u117 Z2843 117),(R (R Z7185 u77 77) u111 111),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1182,Z3341,Z1182,Z1182⟩,⟨(R u68 Z1863 68),(R (R Z4446 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩⟩,⟨⟨(R u68 Z169 68),Z2585,Z6145,(R u68 Z169 68)⟩,⟨Z723,Z2946,Z7503,Z723⟩,⟨Z1313,Z3776,Z1313,Z1313⟩,⟨Z1998,(R (R Z4990 u32 32) u96 96),Z1998,Z1998⟩⟩,⟨⟨(R u4 Z353 4),(R u53 Z2725 53),Z6394,(R u4 Z353 4)⟩,⟨Z917,(R u57 Z3010 57),Z917,Z917⟩,⟨Z1509,Z3868,Z1509,Z1509⟩,⟨Z2145,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z2145,Z2145⟩⟩,⟨⟨(R u68 Z583 68),(R u53 Z2760 53),Z6820,(R u68 Z583 68)⟩,⟨(R u117 Z1069 117),(R u121 (R u117 Z3148 117) 121),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1568,(R (R Z4202 u32 32) u96 96),Z1568,Z1568⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u46 Z2467 46),(R (R Z5761 u106 106) u112 112),(R u68 (R u65 Z63 65) 68)⟩,⟨Z708,(R u117 Z2848 117),(R Z7254 u111 111),Z708⟩,⟨(R (R Z1233 u96 96) u120 120),Z3546,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u117 Z1900 117),(R (R Z4466 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z2660 u123 123),(R Z6256 u77 77),(R u68 Z173 68)⟩,⟨(R (R Z757 u77 77) u111 111),(R u57 Z2952 57),(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨Z1398,Z3789,Z1398,Z1398⟩,⟨Z2038,(R (R Z5215 u91 91) u112 112),Z2038,Z2038⟩⟩,⟨⟨(R u68 Z373 68),(R u117 Z2741 117),Z6610,(R u68 Z373 68)⟩,⟨(R u68 Z1008 68),(R u57 Z3014 57),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u14 Z1519 14),Z3877,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2243,(R Z5571 u112 112),Z2243,Z2243⟩⟩,⟨⟨(R u14 Z602 14),(R u117 Z2786 117),(R Z6914 u111 111),(R u14 Z602 14)⟩,⟨Z1116,(R u128 Z3199 128),Z1116,Z1116⟩,⟨Z1594,(R (R (R Z4318 u32 32) u91 91) u96 96),Z1594,Z1594⟩,⟨(R u46 (R u14 Z2357 14) 46),(R (R Z5622 u32 32) u96 96),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u57 (R u53 Z2518 53) 57),(R Z5821 u112 112),(R u68 (R u65 Z116 65) 68)⟩,⟨Z712,(R u57 Z2914 57),(R (R Z7304 u77 77) u111 111),Z712⟩,⟨(R u121 Z1268 121),Z3572,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u117 Z1917 117),(R Z4566 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩⟩,⟨⟨(R u65 Z214 65),Z2668,Z6306,(R u65 Z214 65)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R u121 Z2973 121),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1469,Z3830,Z1469,Z1469⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5297 u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R u117 Z2748 117),Z6666,(R u65 Z428 65)⟩,⟨(R u53 Z1027 53),(R Z3074 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1535,Z3883,Z1535,Z1535⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨(R u14 Z653 14),(R u53 Z2807 53),Z6936,(R u14 Z653 14)⟩,⟨Z1126,(R Z3233 u64 64),Z1126,Z1126⟩,⟨(R u65 Z1703 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u121 (R u117 Z2551 117) 121),(R Z5966 u77 77),(R u68 Z165 68)⟩,⟨Z717,(R u121 Z2932 121),(R Z7458 u111 111),Z717⟩,⟨(R u121 Z1280 121),Z3594,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1971 u110 110),(R Z4662 u112 112),(R Z1971 u110 110),(R Z1971 u110 110)⟩⟩,⟨⟨Z328,(R Z2714 u120 120),Z6330,Z328⟩,⟨Z873,(R u121 Z2979 121),Z873,Z873⟩,⟨(R Z1499 u77 77),Z3858,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u121 Z2121 121),(R Z5373 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R u53 Z2755 53),Z6738,(R (R Z492 u78 78) u106 106)⟩,⟨(R u117 Z1056 117),(R u57 (R u53 Z3122 53) 57),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1553,(R (R Z4072 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2295,(R (R Z5605 u32 32) u96 96),Z2295,Z2295⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R u53 Z2817 53),Z7072,(R u46 (R u14 Z665 14) 46)⟩,⟨Z1155,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),Z1155,Z1155⟩,⟨Z1782,(R (R (R Z4441 u32 32) u96 96) u112 112),Z1782,Z1782⟩,⟨Z2408,(R (R Z5638 u32 32) u96 96),Z2408,Z2408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u46 Z2456 46),(R (R Z5734 u112 112) u120 120),(R u65 Z22 65)⟩,⟨(R u46 (R u14 Z672 14) 46),(R u117 Z2845 117),Z7192,(R u46 (R u14 Z672 14) 46)⟩,⟨Z1186,Z3527,Z1186,Z1186⟩,⟨(R u68 Z1864 68),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩⟩,⟨⟨(R u68 Z170 68),Z2608,Z6150,(R u68 Z170 68)⟩,⟨Z724,(R u57 Z2948 57),Z7504,Z724⟩,⟨Z1331,Z3780,Z1331,Z1331⟩,⟨Z2030,(R (R Z5102 u32 32) u96 96),Z2030,Z2030⟩⟩,⟨⟨(R u68 Z361 68),(R u53 Z2729 53),Z6510,(R u68 Z361 68)⟩,⟨Z935,(R u57 Z3011 57),Z935,Z935⟩,⟨(R u14 Z1510 14),Z3873,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2147 46),(R (R Z5493 u91 91) u112 112),(R u46 Z2147 46),(R u46 Z2147 46)⟩⟩,⟨⟨(R u68 Z587 68),(R u53 Z2762 53),Z6891,(R u68 Z587 68)⟩,⟨Z1076,(R u121 (R u117 Z3149 117) 121),Z1076,Z1076⟩,⟨Z1571,(R Z4214 u106 106),Z1571,Z1571⟩,⟨(R u46 Z2349 46),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u46 Z2469 46),(R (R Z5772 u106 106) u112 112),(R u68 (R u65 Z64 65) 68)⟩,⟨Z709,(R Z2880 u64 64),(R Z7262 u111 111),Z709⟩,⟨(R u57 Z1239 57),Z3563,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u117 Z1905 117),(R Z4474 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z2661 u123 123),(R Z6273 u77 77),(R u68 Z174 68)⟩,⟨(R u14 Z762 14),(R u57 Z2954 57),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R (R Z1442 u91 91) u96 96),Z3801,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2044,(R Z5228 u112 112),Z2044,Z2044⟩⟩,⟨⟨(R u68 Z377 68),(R u117 Z2742 117),Z6622,(R u68 Z377 68)⟩,⟨(R u68 Z1012 68),Z3052,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u14 Z1520 14),Z3880,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2245,(R (R Z5587 u32 32) u96 96),Z2245,Z2245⟩⟩,⟨⟨(R u14 Z605 14),(R u117 Z2787 117),(R Z6917 u77 77),(R u14 Z605 14)⟩,⟨Z1123,(R Z3209 u110 110),Z1123,Z1123⟩,⟨Z1599,(R (R Z4370 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u121 (R u117 Z2538 117) 121),(R Z5838 u112 112),(R u68 Z160 68)⟩,⟨Z714,(R u57 Z2918 57),(R (R Z7359 u77 77) u111 111),Z714⟩,⟨(R u121 Z1270 121),Z3589,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1931,(R Z4650 u112 112),Z1931,Z1931⟩⟩,⟨⟨(R Z275 u78 78),Z2671,Z6312,(R Z275 u78 78)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R u121 Z2974 121),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1470,Z3833,Z1470,Z1470⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5327 u32 32) u96 96),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩⟩,⟨⟨(R Z436 u77 77),(R u117 Z2751 117),Z6682,(R Z436 u77 77)⟩,⟨(R u53 Z1032 53),(R Z3102 u123 123),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1544,Z3884,Z1544,Z1544⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5598 u32 32) u96 96) u106 106),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R u53 Z2808 53),(R Z6943 u111 111),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1127,(R u128 Z3246 128),Z1127,Z1127⟩,⟨Z1729,(R (R (R Z4432 u32 32) u96 96) u106 106),Z1729,Z1729⟩,⟨(R u46 Z2365 46),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z2576,Z5970,(R u68 Z166 68)⟩,⟨Z718,(R u121 Z2933 121),(R Z7476 u111 111),Z718⟩,⟨Z1302,Z3596,Z1302,Z1302⟩,⟨(R Z1972 u110 110),(R (R Z4980 u32 32) u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩⟩,⟨⟨Z329,(R Z2715 u120 120),(R Z6338 u111 111),Z329⟩,⟨Z882,(R u57 Z3001 57),Z882,Z882⟩,⟨Z1500,Z3860,Z1500,Z1500⟩,⟨(R u121 Z2126 121),(R Z5376 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩⟩,⟨⟨(R Z545 u91 91),(R u53 Z2756 53),(R Z6764 u77 77),(R Z545 u91 91)⟩,⟨(R u117 Z1058 117),(R u57 (R u53 Z3123 53) 57),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1564,(R (R Z4138 u32 32) u96 96),Z1564,Z1564⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R Z5607 u32 32) u96 96),(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R u53 Z2819 53),(R Z7173 u77 77),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1163,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z1163,Z1163⟩,⟨(R u68 Z1857 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2409,(R (R (R Z5639 u32 32) u96 96) u120 120),Z2409,Z2409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R u46 Z2458 46),(R Z5755 u106 106),(R u65 Z34 65)⟩,⟨Z706,(R u117 Z2846 117),Z7193,Z706⟩,⟨(R Z1203 u32 32),Z3539,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1871,(R (R Z4458 u32 32) u96 96),Z1871,Z1871⟩⟩,⟨⟨(R u68 Z171 68),Z2611,Z6162,(R u68 Z171 68)⟩,⟨(R (R Z753 u77 77) u111 111),(R u57 Z2949 57),Z7540,(R (R Z753 u77 77) u111 111)⟩,⟨Z1339,Z3786,Z1339,Z1339⟩,⟨Z2032,(R (R (R Z5120 u32 32) u96 96) u112 112),Z2032,Z2032⟩⟩,⟨⟨(R u68 Z366 68),(R u53 Z2736 53),Z6514,(R u68 Z366 68)⟩,⟨Z970,(R u57 Z3012 57),Z970,Z970⟩,⟨(R u14 Z1517 14),Z3875,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 Z2154 46),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u46 Z2154 46),(R u46 Z2154 46)⟩⟩,⟨⟨(R u68 Z589 68),(R u117 Z2784 117),(R Z6901 u77 77),(R u68 Z589 68)⟩,⟨Z1093,(R Z3180 u64 64),Z1093,Z1093⟩,⟨Z1572,(R (R Z4262 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u46 (R u14 Z2352 14) 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2507,(R (R Z5773 u106 106) u112 112),(R u68 (R u65 Z65 65) 68)⟩,⟨Z710,(R Z2881 u64 64),(R Z7297 u77 77),Z710⟩,⟨(R u57 Z1242 57),Z3566,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u117 Z1911 117),(R Z4486 u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩⟩,⟨⟨(R u65 Z202 65),Z2666,(R Z6286 u77 77),(R u65 Z202 65)⟩,⟨(R (R Z806 u78 78) u112 112),(R u57 Z2955 57),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R (R Z1443 u91 91) u96 96),Z3827,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩⟩,⟨⟨(R u68 Z379 68),(R u117 Z2744 117),Z6654,(R u68 Z379 68)⟩,⟨(R u68 Z1016 68),Z3072,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1531,Z3881,Z1531,Z1531⟩,⟨Z2248,(R (R (R Z5588 u32 32) u96 96) u106 106),Z2248,Z2248⟩⟩,⟨⟨(R u14 Z607 14),(R u117 Z2788 117),(R Z6922 u77 77),(R u14 Z607 14)⟩,⟨Z1124,Z3211,Z1124,Z1124⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z4422 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u46 Z2360 46),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u121 (R u117 Z2544 117) 121),(R (R Z5839 u112 112) u120 120),(R u68 Z161 68)⟩,⟨Z715,(R u57 Z2922 57),(R (R Z7367 u77 77) u111 111),Z715⟩,⟨(R u121 Z1271 121),Z3591,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z1935 46),(R Z4654 u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩⟩,⟨⟨(R Z276 u78 78),Z2677,Z6318,(R Z276 u78 78)⟩,⟨Z859,(R u121 Z2976 121),Z859,Z859⟩,⟨(R Z1497 u77 77),Z3835,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u57 Z2086 57),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u14 Z459 14),(R u117 Z2752 117),(R Z6732 u77 77),(R u14 Z459 14)⟩,⟨(R u53 Z1038 53),(R u57 (R u53 Z3110 53) 57),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1549 u78 78) u96 96),Z3886,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R u53 Z2809 53),(R Z7053 u77 77),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1128,(R (R Z3263 u111 111) u123 123),Z1128,Z1128⟩,⟨(R Z1762 u106 106),(R (R Z4434 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z2581,Z6022,(R u68 Z167 68)⟩,⟨Z720,(R u121 Z2942 121),(R Z7480 u111 111),Z720⟩,⟨Z1311,Z3620,Z1311,Z1311⟩,⟨(R Z1975 u110 110),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩⟩,⟨⟨Z332,Z2716,Z6342,Z332⟩,⟨Z895,(R u57 Z3002 57),Z895,Z895⟩,⟨(R u14 Z1506 14),Z3861,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u121 Z2128 121),(R (R Z5424 u91 91) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩⟩,⟨⟨(R u68 Z577 68),(R u53 Z2757 53),Z6783,(R u68 Z577 68)⟩,⟨(R u117 Z1064 117),(R u121 (R u117 Z3136 117) 121),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1565,(R Z4194 u91 91),Z1565,Z1565⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R u53 Z2820 53),(R Z7178 u77 77),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1172,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),Z1172,Z1172⟩,⟨(R u68 Z1860 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2410,(R (R (R Z5643 u32 32) u96 96) u120 120),Z2410,Z2410⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u46 Z2465 46),(R Z5756 u106 106),(R u68 (R u65 Z62 65) 68)⟩,⟨Z707,(R u117 Z2847 117),(R Z7199 u111 111),Z707⟩,⟨(R Z1229 u96 96),Z3540,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u53 Z1874 53),(R (R Z4462 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩⟩,⟨⟨(R u68 Z172 68),Z2635,(R Z6234 u77 77),(R u68 Z172 68)⟩,⟨(R (R Z754 u77 77) u111 111),(R u57 Z2951 57),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨Z1363,Z3787,Z1363,Z1363⟩,⟨Z2033,(R (R Z5125 u32 32) u96 96),Z2033,Z2033⟩⟩,⟨⟨(R u68 Z371 68),(R u117 Z2740 117),Z6526,(R u68 Z371 68)⟩,⟨(R u68 Z1006 68),(R u57 Z3013 57),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1518,Z3876,Z1518,Z1518⟩,⟨(R (R Z2238 u111 111) u123 123),(R (R Z5519 u32 32) u96 96),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩⟩,⟨⟨(R u68 Z590 68),(R u117 Z2785 117),Z6902,(R u68 Z590 68)⟩,⟨Z1098,(R u128 Z3197 128),Z1098,Z1098⟩,⟨Z1593,(R Z4314 u91 91),Z1593,Z1593⟩,⟨(R u46 (R u14 Z2355 14) 46),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u57 (R u53 Z2512 53) 57),(R Z5801 u112 112),(R u68 (R u65 Z115 65) 68)⟩,⟨Z711,(R Z2883 u64 64),(R Z7298 u77 77),Z711⟩,⟨(R u57 Z1248 57),Z3570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u117 Z1914 117),(R (R Z4562 u106 106) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨(R u65 Z213 65),Z2667,Z6294,(R u65 Z213 65)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R u57 Z2956 57),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1446 u96 96),Z3829,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5294 u112 112) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R u117 Z2747 117),(R Z6662 u111 111),(R u65 Z415 65)⟩,⟨Z1023,(R Z3073 u64 64),Z1023,Z1023⟩,⟨Z1533,Z3882,Z1533,Z1533⟩,⟨Z2254,(R (R (R Z5591 u32 32) u96 96) u112 112),Z2254,Z2254⟩⟩,⟨⟨(R u14 Z609 14),(R u117 Z2789 117),(R (R Z6929 u77 77) u111 111),(R u14 Z609 14)⟩,⟨Z1125,(R Z3232 u64 64),Z1125,Z1125⟩,⟨(R u1 Z1668 1),(R (R Z4426 u32 32) u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u121 (R u117 Z2550 117) 121),(R (R Z5843 u112 112) u120 120),(R u68 Z164 68)⟩,⟨Z716,(R u57 Z2929 57),(R Z7450 u111 111),Z716⟩,⟨(R u121 Z1279 121),Z3593,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z1942 46),(R (R Z4658 u112 112) u120 120),(R u46 Z1942 46),(R u46 Z1942 46)⟩⟩,⟨⟨Z301,(R Z2713 u120 120),Z6326,Z301⟩,⟨Z864,(R u121 Z2977 121),Z864,Z864⟩,⟨(R Z1498 u77 77),Z3837,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u57 Z2089 57),(R (R Z5350 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R u53 Z2754 53),Z6733,(R (R Z491 u78 78) u106 106)⟩,⟨(R u117 Z1053 117),(R u57 (R u53 Z3116 53) 57),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z4070 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R (R Z5604 u32 32) u96 96) u120 120),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R u53 Z2810 53),(R Z7062 u77 77),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1151,(R u128 Z3291 128),Z1151,Z1151⟩,⟨Z1765,(R (R Z4438 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u46 (R u14 Z2367 14) 46),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z2582,Z6110,(R u68 Z168 68)⟩,⟨Z721,(R u121 Z2944 121),Z7502,Z721⟩,⟨Z1312,Z3684,Z1312,Z1312⟩,⟨(R Z1976 u110 110),(R (R (R Z4984 u32 32) u96 96) u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩⟩,⟨⟨Z333,(R u53 Z2721 53),Z6382,Z333⟩,⟨Z914,(R u57 Z3003 57),Z914,Z914⟩,⟨(R u14 Z1508 14),Z3864,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2138,(R (R (R Z5432 u32 32) u91 91) u96 96),Z2138,Z2138⟩⟩,⟨⟨(R u68 Z580 68),(R u53 Z2758 53),Z6794,(R u68 Z580 68)⟩,⟨(R u117 Z1067 117),(R u121 (R u117 Z3142 117) 121),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1566,Z4198,Z1566,Z1566⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R (R Z5609 u32 32) u96 96) u106 106),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R u53 Z2821 53),(R Z7179 u77 77),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1177,Z3319,Z1177,Z1177⟩,⟨(R u68 Z1862 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2411,(R (R Z5665 u106 106) u112 112),Z2411,Z2411⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9640 ok9640)
