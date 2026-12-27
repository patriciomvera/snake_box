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
private def s37039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 8117414157129253093408) (lf 90117)) (node (lf 125905692565667) (lf 119857371365406) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687948871) (lf 1135019264605683788) (lf 56630687948871) (lf 56630687948871)) (node (lf 12986944728738600517712) (lf 6493974566855176880140) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1155211) (lf 3473749) (lf 7010609521500759752752) (lf 1155211)) (node (lf 33538124849165) (lf 918829987938271278) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 9150621013826612281444) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893003) (lf 7010438366023221690382) (lf 893003) (lf 893003))) (node (node (lf 10134659219) (lf 3473789) (lf 7674728344649111994430) (lf 10134659219)) (node (lf 97318457409704) (lf 126450682986550) (lf 97318457409704) (lf 97318457409704)) (node (lf 5704933443) (lf 1022438071759241238) (lf 5704933443) (lf 5704933443)) (node (lf 974965) (lf 7231844334202947633172) (lf 974965) (lf 974965))) (node (node (lf 4093911061) (lf 15301640199) (lf 4093911061) (lf 4093911061)) (node (lf 11585104751533025091634) (lf 14630469716) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12765696389844703002698) (lf 1022431477239513148) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007675) (lf 8117288050842128351254) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1335431) (lf 3457327) (lf 8560181050895361425440) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 963857188119035934) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489772093574) (lf 1026933971449806926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598382910851810972958756) (lf 7969741114352389636108) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 112711552868493) (lf 3162463) (lf 8560172052492199690288) (lf 112711552868493)) (node (lf 103915460010125) (lf 112162266251316) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 1022425976460066828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958091) (lf 6936723447322287325198) (lf 1958091) (lf 1958091))) (node (node (lf 810731505810817156) (lf 94565516541959) (lf 8560262135479863541828) (lf 810731505810817156)) (node (lf 31339638464533) (lf 14362001466) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1044959918857977888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 6789194534027151147028) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 17046741118) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685050028) (lf 14630518874) (lf 12685050028) (lf 12685050028)) (node (lf 8389369947) (lf 1044959921273897028) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 7231970436092025864214) (lf 2089087) (lf 2089087)))) (node (node (node (lf 122887) (lf 3309881) (lf 7674674287159932289060) (lf 122887)) (node (lf 3288670245) (lf 125355869110316) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 138546787385428) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 7231970430594467725324) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 113811198713999) (lf 3424615) (lf 855785090578890808) (lf 113811198713999)) (node (lf 34637770711055) (lf 1135006070466052148) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 936826794463068174) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389500973) (lf 828740403070435342) (lf 8389500973) (lf 8389500973))) (node (node (lf 963857191810515078) (lf 136348368306230) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6936804533563976614036) (lf 1135020364117164090) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1022425978204897318) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549861) (lf 7674692292762348781588) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819095695) (lf 125351037239303) (lf 12819095695) (lf 12819095695)) (node (lf 140200551768223) (lf 138553766936676) (lf 140200551768223) (lf 140200551768223)) (node (lf 16913244364) (lf 1044959922884509788) (lf 16913244364) (lf 16913244364)) (node (lf 3416479) (lf 6789140497428692369440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384583) (lf 3227975) (lf 8560118003799113007142) (lf 1384583)) (node (lf 8560118009301034123428) (lf 11677417518) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698520779) (lf 8486529212276024311894) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642341) (lf 990868890144440332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288604689) (lf 3424627) (lf 8560145037491505184828) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 13690830902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192781) (lf 1022435872601735188) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735119) (lf 972855591146553358) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780629) (lf 13825531982) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136309) (lf 125358016593996) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 124806381682736) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 13872496543863466164312) (lf 7969930269934786052116) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 1135033558995271782) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 981896874993287244) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 7010429357724455305228) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 7674638256163890004000) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 286727) (lf 3162407) (lf 7674701306558673305632) (lf 286727)) (node (lf 125906229469349) (lf 10604118046) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848774) (lf 963883575726997582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859683) (lf 7231844329804901122060) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3424599) (lf 7969840213335401267248) (lf 11476787339)) (node (lf 97318390292645) (lf 927837188266770478) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 124805576613924) (lf 121509793849541) (lf 121509793849541)) (node (lf 909355) (lf 675618015739559950) (lf 909355) (lf 909355))) (node (node (lf 1237139) (lf 3383707) (lf 7969930293024530235454) (lf 1237139)) (node (lf 97318323159184) (lf 1117010363385823286) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134467) (lf 1022408385615937568) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 720657310548230164) (lf 974899) (lf 974899))) (node (node (lf 6241624097) (lf 15436144742) (lf 6241624097) (lf 6241624097)) (node (lf 1548349) (lf 917588) (lf 1548349) (lf 1548349)) (node (lf 14698569931) (lf 1022438074309378108) (lf 14698569931) (lf 14698569931)) (node (lf 2072701) (lf 7674593214670058078230) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3309873) (lf 8560226086891635212320) (lf 1335443)) (node (lf 127004935774371) (lf 7527082324569524437036) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436416071) (lf 1035941171509903438) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 7231916387398939181068) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918828891447050372) (lf 3408225) (lf 936845485825196080) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 119858847760436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1022438071088152588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056395) (lf 8117315068041846112270) (lf 2056395) (lf 2056395))) (node (node (lf 47832447049751) (lf 11677319175) (lf 8117540284307098763344) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 15435874362) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400518164) (lf 1022420480512458788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121131109) (lf 7674638249566820237332) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882882575) (lf 113256140750853) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150149804) (lf 136354072559706) (lf 138551150149804) (lf 138551150149804)) (node (lf 68725987057741) (lf 124807858077766) (lf 68725987057741) (lf 68725987057741)) (node (lf 14093884496544365527102) (lf 8117414151631694954518) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1171591) (lf 3473723) (lf 7969840206738331500580) (lf 1171591)) (node (lf 7046832169) (lf 138550008840236) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1117018059967332436) (lf 14564335817) (lf 14564335817)) (node (lf 1071984270166999238) (lf 846753702068322316) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7600770206283894702214) (lf 3359083) (lf 7969930289725995352120) (lf 7600770206283894702214)) (node (lf 97318524510351) (lf 1116991671688233012) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 124804099981326) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 7969840194643703595022) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410071) (lf 1105978) (lf 3825410071) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 1135026961187029050) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 1022438072832983078) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8121147495) (lf 8560136008302017871892) (lf 8121147495) (lf 8121147495))) (node (node (lf 6509830175) (lf 7516979205) (lf 6509830175) (lf 6509830175)) (node (lf 139650795946142) (lf 138553901154406) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332690034719) (lf 6493893502061884063756) (lf 53332690034719) (lf 53332690034719)) (node (lf 3383707) (lf 738678306127511584) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384581) (lf 3375437) (lf 8117414160427787976742) (lf 1384581)) (node (lf 3959808043) (lf 113261375242286) (lf 3959808043) (lf 3959808043)) (node (lf 13893197963) (lf 1035945569556414550) (lf 13893197963) (lf 13893197963)) (node (lf 136904835916005) (lf 6493920524759159963662) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715087) (lf 3375481) (lf 7969885255928744820796) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 14630469686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553901350691461164236816) (lf 1022405086409916438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 6789077440436839301140) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 1106004) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289750265880) (lf 138552156323916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043033) (lf 1022424879901212728) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114393) (lf 8117540251321749930004) (lf 16712114393) (lf 16712114393))) (node (node (lf 12013854883) (lf 783713200205316126) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1117004865827668044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105784551419033653416149022) (lf 7969660049559096819724) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326229) (lf 8560081971703559094304) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 7305793446681575456800) (lf 286739)) (node (lf 8412526037914533249156) (lf 7600977379558972555294) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 8412679181188222074958) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892579) (lf 8117288045344570212364) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3293529) (lf 7231979457584931782704) (lf 1155085)) (node (lf 95119232770189) (lf 1144009971320225838) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1022405085738827788) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 6936696425724523053070) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1728659) (lf 3506559) (lf 972881979425620030) (lf 1728659)) (node (lf 3959873587) (lf 1035953265466703926) (lf 3959873587) (lf 3959873587)) (node (lf 981902380672499858) (lf 1022421579755667488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 7231862348601457147924) (lf 2007267) (lf 2007267))) (node (node (lf 6241624077) (lf 1106032) (lf 6241624077) (lf 6241624077)) (node (lf 4094124077) (lf 119861129461846) (lf 4094124077) (lf 4094124077)) (node (lf 53332555817037) (lf 1022431477373730878) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020088513050138345532) (lf 7674638250666331865110) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 106501) (lf 3359031) (lf 990879885260718112) (lf 106501)) (node (lf 1035920284480454790) (lf 11543199788) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1026938369496236116) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 8117360102938608271372) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 43432789811215) (lf 3514795) (lf 990888681353740336) (lf 43432789811215)) (node (lf 8707709974640019669132) (lf 12080513076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1022405085873045518) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 7674638246268285353998) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546408279848181766) (lf 12080685108) (lf 8560280156475442823248) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 17046683706) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 1022435873675477028) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 7010591491709087449108) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805829783) (lf 117654187327493) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 15435874400) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 114355853836368) (lf 6241820749) (lf 6241820749)) (node (lf 17114833145) (lf 8117423158830949711894) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 204817) (lf 3547567) (lf 990882084283973668) (lf 204817)) (node (lf 12416524455) (lf 1026915280557473836) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 136347495825492) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8117423153333391573004) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3375473) (lf 972878680890736696) (lf 1187857)) (node (lf 131404458762415) (lf 9371972909123995729972) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781587041621250719886) (lf 1022407285298987028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 7674701296663068655630) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 8926396474) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 125351842578490) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 1022420481317765168) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 855765299369590804) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521290481808) (lf 1035953267681312868) (lf 88521290481808) (lf 88521290481808)) (node (lf 5033730115) (lf 17046683760) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701903) (lf 7969633027961332547596) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 7674593220167616217120) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646737) (lf 3490125) (lf 855775194974240806) (lf 1646737)) (node (lf 11611234443) (lf 11677728814) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 1135026961187078234) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129425608) (lf 7305577264003856629774) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 3473785) (lf 8117504244514963456060) (lf 11879456909)) (node (lf 62125695688745) (lf 917558) (lf 62125695688745) (lf 62125695688745)) (node (lf 941365585509941392) (lf 1022418280549646358) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040714415) (lf 8117243013746342936596) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698143883) (lf 14630469637) (lf 14698143883) (lf 14698143883)) (node (lf 101716906541208) (lf 119860592590926) (lf 101716906541208) (lf 101716906541208)) (node (lf 1117012018962432152) (lf 1022435875017654328) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712016089) (lf 6051252714582900473878) (lf 16712016089) (lf 16712016089))) (node (node (lf 55528357437477) (lf 10603642910) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 8486466156383682871372) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051105) (lf 5903633720499123699724) (lf 53332690051105) (lf 53332690051105)) (node (lf 3277079) (lf 7969822190140798730272) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 882793494203629600) (lf 1204357)) (node (lf 56628540153895) (lf 7896134291938117009438) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023109831) (lf 9371909873022863589454) (lf 127008023109831) (lf 127008023109831)) (node (lf 64328477483077) (lf 7674584201973245181964) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 5167751181) (lf 3440987) (lf 8117423173124600873008) (lf 5167751181)) (node (lf 130304007577765) (lf 98961684086836) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1022418279878557708) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 7969714093854136991758) (lf 1941707) (lf 1941707))) (node (node (lf 5704687637) (lf 11543085061) (lf 8560181070686570725444) (lf 5704687637)) (node (lf 98968060313746) (lf 139646433361974) (lf 98968060313746) (lf 98968060313746)) (node (lf 51133264076869) (lf 972865487086747680) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 6936723450620822208532) (lf 2056403) (lf 2056403))) (node (node (lf 1302559) (lf 16912449541) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 14362214486) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605909) (lf 1022431477776384068) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980484317) (lf 7674674279463350894614) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1155205) (lf 3178809) (lf 6789194542823244169252) (lf 1155205)) (node (lf 2751782949) (lf 11543412780) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 119853210615892) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 7674674273965792755724) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 3457381) (lf 8117414170323392626744) (lf 81605370723237347941498886)) (node (lf 26941189349391) (lf 963869282075836468) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 1022418280012775438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 7010591488410552565774) (lf 8389501029) (lf 8389501029))) (node (node (lf 711652314142883974) (lf 8925954102) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973625493) (lf 1144026463994478650) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1022418281623388198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 828743701605318676) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014166282391) (lf 1035945571099918422) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638307647519) (lf 17046683744) (lf 34638307647519) (lf 34638307647519)) (node (lf 138553297944780) (lf 1022438076188426328) (lf 138553297944780) (lf 138553297944780)) (node (lf 2064632) (lf 936831192174034966) (lf 2064632) (lf 2064632)))) (node (node (node (lf 598057) (lf 3293509) (lf 8117360117232259432486) (lf 598057)) (node (lf 15637749925) (lf 11677384750) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 9371927891819419615318) (lf 6107521091) (lf 6107521091)) (node (lf 57731273498665) (lf 8117504218126684389388) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5435957263) (lf 3482023) (lf 7231979464182001549372) (lf 5435957263)) (node (lf 105015105904783) (lf 1116991671688364084) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 1022420479438716948) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 7969930266636251168782) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 13690830855) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855638) (lf 13690896460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1022425978875985968) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986667575) (lf 882786897133862932) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521290481808) (lf 1144039658738401380) (lf 88521290481808) (lf 88521290481808)) (node (lf 13624729795) (lf 927853679867445324) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 6124985642184786214924) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244301) (lf 8560036935707285307424) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7379454317793767374980) (lf 3342673) (lf 6936804530807277813808) (lf 7379454317793767374980)) (node (lf 26941055131661) (lf 136351119769646) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 125351842578528) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129196200) (lf 5903633721598635327502) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 14027202705) (lf 3375485) (lf 972880879913992252) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 112156629106742) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912656949392) (lf 1022425977131155478) (lf 114912656949392) (lf 114912656949392)) (node (lf 13577312605488510992464) (lf 6493974571253223391252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14631026826) (lf 1089632) (lf 14631026826) (lf 14631026826)) (node (lf 136351858360472) (lf 136353267253326) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584825608357357961290) (lf 1044959920468590648) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121530463204868280) (lf 6936696430122569564182) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88255274378863047984037892) (lf 112160789856286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 9298140910026889052236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800657) (lf 7969669056758351577100) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408159) (lf 7010609512704666730528) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 846764697184600096) (lf 155653)) (node (lf 125906229436579) (lf 10603986974) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1144026463994642508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517664) (lf 6789122472035066576908) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 11476770955) (lf 3490133) (lf 7231970450385677025328) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 9371864819434403758126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 9298194966416557129828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 892971) (lf 7305586271203111387150) (lf 892971) (lf 892971))) (node (node (lf 1220755) (lf 3506557) (lf 7674737351848366751806) (lf 1220755)) (node (lf 797232803100295312) (lf 7516880950) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933395) (lf 124804636852246) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 7674566191972782178324) (lf 958547) (lf 958547))) (node (node (lf 6241394709) (lf 15435874309) (lf 6241394709) (lf 6241394709)) (node (lf 11585104751533025091626) (lf 786516) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 121510733439179) (lf 972880880249536572) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072827) (lf 720658410059857942) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3178801) (lf 7969930276531855818784) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1144001175227203614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 1035941170838765646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076771388835266596) (lf 8117315066942334484492) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 774698310208405636) (lf 3277151) (lf 7674737344151785357360) (lf 774698310208405636)) (node (lf 130304812884133) (lf 113261777895476) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 936825694951440396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958059) (lf 7010510423617259749390) (lf 1958059) (lf 1958059))) (node (node (lf 98966046916740) (lf 95666437537838) (lf 936857580453101638) (lf 98966046916740)) (node (lf 33538661720085) (lf 14630469690) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762089264516544363790356) (lf 1022408385884373028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1126034062429536434) (lf 6936768486617095995412) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 52229017165839) (lf 17046757502) (lf 52229017165839) (lf 52229017165839)) (node (lf 16912982196) (lf 125358956118106) (lf 16912982196) (lf 16912982196)) (node (lf 53332555767885) (lf 1022431477910601798) (lf 53332555767885) (lf 53332555767885)) (node (lf 14093884496544902529118) (lf 7305757412386998288406) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 188423) (lf 3359035) (lf 8560118002699601379364) (lf 188423)) (node (lf 3825541157) (lf 126455380754476) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 139646433230932) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 7674692288364302270476) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 113810124955787) (lf 3457383) (lf 7674737348549831868472) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 8412697181293080428596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 1022431474152505358) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315497005) (lf 7010609502809062080526) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 475141) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 7516880954) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 936839988602601510) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549813) (lf 7969840197942238478356) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014031999119) (lf 126452763508832) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819218590) (lf 139653278580836) (lf 12819218590) (lf 12819218590)) (node (lf 53332690034775) (lf 127558583386206) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 6936714450018637217824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646727) (lf 3260743) (lf 7010609516003201613862) (lf 1646727)) (node (lf 1400875) (lf 927837185984905262) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1026938370301657174) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 8560280119092047478796) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5436088337) (lf 3506547) (lf 7969876248729490063420) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 13825065014) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192721) (lf 1022438071625023508) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523735087) (lf 990869989656068110) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393365) (lf 688133) (lf 12416393365) (lf 12416393365)) (node (lf 66524279119913) (lf 126457528238156) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048137830297584074776) (lf 1044959919931719728) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164280) (lf 8117504222524730900500) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476967587) (lf 138547391594608) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 112156629172300) (lf 55531042021443) (lf 55531042021443)) (node (lf 52232641437727) (lf 7231790286609372577804) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178773) (lf 7969786161343779700768) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 7969849211738563002400) (lf 155659)) (node (lf 125906229502117) (lf 136350046027806) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497987) (lf 1144027563506171982) (lf 118210990497987) (lf 118210990497987)) (node (lf 827491) (lf 7305631306099873546252) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3178841) (lf 8117414165925346115632) (lf 13624270987)) (node (lf 103915728511147) (lf 95665028497454) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1022395190134030348) (lf 112713566560397) (lf 112713566560397)) (node (lf 811083) (lf 8559964868217642598414) (lf 811083) (lf 811083))) (node (node (lf 12013723795) (lf 3408255) (lf 8117504245614475083838) (lf 12013723795)) (node (lf 1466419) (lf 125351037239350) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022413883174158368) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 8560009907512451268628) (lf 811091) (lf 811091))) (node (node (lf 4093812749) (lf 917509) (lf 4093812749) (lf 4093812749)) (node (lf 33539064504365) (lf 16643981396) (lf 33539064504365) (lf 33539064504365)) (node (lf 1126020867820241098) (lf 124807186989116) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050675347548) (lf 8117315072439892623382) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8117540257918819696672) (lf 1597587)) (node (lf 127005338427555) (lf 810742498443296812) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1144027563506401358) (lf 5973286983) (lf 5973286983)) (node (lf 130307497435301) (lf 7305703363693911605260) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918828891648401540) (lf 3440993) (lf 8560226095687728234544) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 12080382004) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 124803965763596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1663147) (lf 747675609777618958) (lf 1663147) (lf 1663147))) (node (node (lf 84022336846697872777953286) (lf 918829990421299246) (lf 972891875030270032) (lf 84022336846697872777953286)) (node (lf 103916265447603) (lf 917562) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 1022424878559035428) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 8117360107336654782484) (lf 8121131093) (lf 8121131093))) (node (node (lf 52231030431767) (lf 113258758144078) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1044959921408114758) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 846759199626461206) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1237127) (lf 3506491) (lf 846766896207855652) (lf 1237127)) (node (lf 7046897705) (lf 139649520484396) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1135032458745249876) (lf 15638077641) (lf 15638077641)) (node (lf 1071984270166999206) (lf 8560136003903971360780) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7600842263877932630150) (lf 3457387) (lf 8117504242315940200504) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 8486529193584326639668) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 1044959917650018318) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484301) (lf 8117414147233648443406) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 112159112134714) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 7516979258) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118761685827734) (lf 124805710594086) (lf 118761685827734) (lf 118761685827734)) (node (lf 8121147479) (lf 7674701299961603538964) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830169) (lf 8926396512) (lf 6509830169) (lf 6509830169)) (node (lf 139650795946142) (lf 139653412798566) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332690001999) (lf 6936615359831718608908) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178761) (lf 6789149504627947126816) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646725) (lf 3391821) (lf 846767995719483430) (lf 1646725)) (node (lf 3959775243) (lf 11677630510) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 9150621006130030886998) (lf 14698504387) (lf 14698504387)) (node (lf 136904835915977) (lf 6789068429939049660430) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11879456911) (lf 3408249) (lf 8117459208518689669180) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 786486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858317001) (lf 1022407285433204758) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040911023) (lf 6936651393026784149524) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 14362001413) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 139651667968076) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136354006221000) (lf 1022425979412856888) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712114361) (lf 972858889681436692) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013887651) (lf 95668115193886) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 1135019264605585484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 105785658228184424664186910) (lf 8117234002149041668108) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3162391) (lf 6936804522011184791584) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 7674728328156437577760) (lf 548899)) (node (lf 8412526040113556504708) (lf 8043699237328807100446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 8486466157483194499150) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859779) (lf 720652912501719052) (lf 1859779) (lf 1859779))) (node (node (lf 3020005387) (lf 3342681) (lf 7305766433879904206896) (lf 3020005387)) (node (lf 103915460059277) (lf 1144009971320356910) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724033677) (lf 1022407284762116108) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 7010483402019495477262) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 3539327) (lf 990896377935134782) (lf 1220629)) (node (lf 3691405347) (lf 1144039658134208566) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076883) (lf 1022424878290599968) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007251) (lf 7674584206371291693076) (lf 2007251) (lf 2007251))) (node (node (lf 1279072875734892564) (lf 16643981317) (lf 1279072875734892564) (lf 1279072875734892564)) (node (lf 68723570860077) (lf 14362083414) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 1022438074443595838) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852565098911132447113276) (lf 8117360108436166410262) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 172037) (lf 3408183) (lf 8560280130087163756576) (lf 172037)) (node (lf 1035923583082487942) (lf 94565516656684) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 1035945568885194836) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 792710506539778060) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 43433863667727) (lf 3375461) (lf 7010609525898806263864) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 136351522422836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 1022407284896333838) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389533805) (lf 7969786151448175050766) (lf 8389533805) (lf 8389533805))) (node (node (lf 118207768879251) (lf 12080021511) (lf 1044949469739335760) (lf 118207768879251)) (node (lf 99517816152213) (lf 927853678659469370) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641470487) (lf 1022438072698765348) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566517) (lf 7674674278363839266836) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805829775) (lf 117656804655190) (lf 10805829775) (lf 10805829775)) (node (lf 34638576082975) (lf 917600) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389369941) (lf 124808529166416) (lf 8389369941) (lf 8389369941)) (node (lf 17047716088) (lf 855766398881218582) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 335889) (lf 3178821) (lf 6789194543922755797030) (lf 335889)) (node (lf 15637749927) (lf 1035922479812231212) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 981902372954128470) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 855760901323079692) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1140973581) (lf 3408241) (lf 990893079400251448) (lf 1140973581)) (node (lf 131403519221903) (lf 1035926877858742324) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416656526) (lf 1022408384810631188) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211047) (lf 8117423154432903200782) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 136348368306234) (lf 3825475609) (lf 3825475609)) (node (lf 31339772698647) (lf 138546787516474) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 1130506872374657072) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 7674728321559367811092) (lf 8523800631) (lf 8523800631))) (node (node (lf 88521290481808) (lf 1117018060839911524) (lf 88521290481808) (lf 88521290481808)) (node (lf 13356277955) (lf 139654620758136) (lf 13356277955) (lf 13356277955)) (node (lf 53332689936415) (lf 8117206980551277395980) (lf 53332689936415) (lf 53332689936415)) (node (lf 3293449) (lf 7969741125347505913888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384601) (lf 3457359) (lf 7674737338654227218470) (lf 1384601)) (node (lf 11745452195) (lf 125356003328046) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1144034160576036954) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129425576) (lf 7674512145478718750734) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14026940557) (lf 3506553) (lf 936852082894962748) (lf 14026940557)) (node (lf 62125695688721) (lf 16643981366) (lf 62125695688721) (lf 62125695688721)) (node (lf 941365585509941392) (lf 1022420479572934678) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1144045712428351662) (lf 675621314274443284) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10604396682) (lf 14630821978) (lf 10604396682) (lf 10604396682)) (node (lf 136351858458792) (lf 13825212494) (lf 136351858458792) (lf 136351858458792)) (node (lf 1117012018962432152) (lf 972878682836893752) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712016057) (lf 6125039690877872898070) (lf 16712016057) (lf 16712016057))) (node (node (lf 55528894308389) (lf 1026907583170396190) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840344261) (lf 963882477960216652) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018385) (lf 6493929530858903093260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 8117396142730743578656) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 8560172043696106668064) (lf 1335429)) (node (lf 30239724199971) (lf 927828391100006430) (lf 30239724199971) (lf 30239724199971)) (node (lf 7896134315035445444742) (lf 981897974907617358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 6494001588452941152268) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 855780692532379696) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 1144013269854765108) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629957) (lf 1022420478901846028) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941675) (lf 8117288046444081840142) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840614172431630340) (lf 11543814188) (lf 7969930296323065118788) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 13690830906) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 1022435873407041568) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056371) (lf 7010510426915794632724) (lf 2056371) (lf 2056371))) (node (node (lf 18144022421519) (lf 16912523388) (lf 18144022421519) (lf 18144022421519)) (node (lf 8389107765) (lf 136353804124246) (lf 8389107765) (lf 8389107765)) (node (lf 6241869909) (lf 1022435875822960708) (lf 6241869909) (lf 6241869909)) (node (lf 16980484285) (lf 7969822184643240591382) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1220741) (lf 3211577) (lf 6936768495413189017636) (lf 1220741)) (node (lf 3288670247) (lf 117659287601196) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1135026961187029076) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 7969822179145682452492) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590043142) (lf 3506533) (lf 846777891324133432) (lf 81605370723245044590043142)) (node (lf 34637904994343) (lf 98962489638964) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 1022420479036063758) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 7305739393590442262542) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 1089590) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702591025317) (lf 963883575726948410) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1022420480646676518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582645) (lf 8560117993903508357140) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282383) (lf 1117010364392734806) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 126459138850916) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832845004) (lf 124809066037336) (lf 14832845004) (lf 14832845004)) (node (lf 3162371) (lf 972859989193064470) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 792724800190939174) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 918829986595913774) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1026938369496318038) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642343) (lf 936825694615896076) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731789) (lf 3506545) (lf 7674701321951836094524) (lf 2214731789)) (node (lf 105015105872015) (lf 475190) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 1022424877485293588) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735143) (lf 8117504219226196017166) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780631) (lf 13691314252) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730988573316399126) (lf 117661435084876) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 1022431476434206768) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 7674737328758622568468) (lf 2039929) (lf 2039929))) (node (node (lf 10805772432) (lf 126451354222597) (lf 10805772432) (lf 10805772432)) (node (lf 14161600707) (lf 8412643151291691417676) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938719) (lf 6493920523659648335884) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162383) (lf 6789194540624220913696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138699) (lf 3375445) (lf 7010591507102250238000) (lf 1138699)) (node (lf 33538393350181) (lf 138550143057966) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 126451354222688) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020815994978472) (lf 6124994650483552600078) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7674638256168252850316) (lf 3391869) (lf 990895278423507004) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 1144026463994478646) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728595) (lf 1022431474689376278) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 6789122476433113088020) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14630928522) (lf 1106016) (lf 14630928522) (lf 14630928522)) (node (lf 1116994424494424216) (lf 138552290541646) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12765696389844770185298) (lf 1022421581634715708) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 1024123) (lf 7010483406417541988374) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 113260301500446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026932878448541828) (lf 1026932871938179148) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332555800609) (lf 8117243009348296425484) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 7231970441589584003104) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 8560136014899087638560) (lf 286725)) (node (lf 99517413531813) (lf 125354929586206) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 9298185946023162839116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600452128) (lf 6936696424625011425292) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 13624254603) (lf 3359063) (lf 7305757426680649449520) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 927837187193028654) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082885) (lf 1144040757645934694) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 7969669057857863204878) (lf 909411) (lf 909411))) (node (node (lf 12013707411) (lf 3539325) (lf 8117459209618201296958) (lf 12013707411)) (node (lf 97318457409680) (lf 117654187327542) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107619411) (lf 1044959918186889238) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 7969714097152671875092) (lf 958515) (lf 958515))) (node (node (lf 4093911053) (lf 15436128358) (lf 4093911053) (lf 4093911053)) (node (lf 11585104750433446281258) (lf 15301640276) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14832853203) (lf 1022435875286089788) (lf 14832853203) (lf 14832853203)) (node (lf 2089211) (lf 8560009908611962896406) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3211569) (lf 8117504229121800667168) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 95669054717996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 113257214640206) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 6936768482219049484300) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 918813498284261508) (lf 3318163) (lf 7969930285327948841008) (lf 918813498284261508)) (node (lf 130303739076749) (lf 12080283700) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1022431474018287628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859787) (lf 7305658328797149446158) (lf 1859787) (lf 1859787))) (node (node (lf 98966248267908) (lf 95666437570606) (lf 8560226107782356140102) (lf 98966248267908)) (node (lf 93091568025198314593337364) (lf 786490) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 1022413883442593828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 7010555462912068419604) (lf 2007157) (lf 2007157))) (node (node (lf 52231030448159) (lf 112159112298572) (lf 52231030448159) (lf 52231030448159)) (node (lf 16912982188) (lf 126458467762266) (lf 16912982188) (lf 16912982188)) (node (lf 68725987057749) (lf 1022435875957178438) (lf 68725987057749) (lf 68725987057749)) (node (lf 14093884496544902529086) (lf 7674692293861860409366) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 319495) (lf 3391803) (lf 7010609514903689986084) (lf 319495)) (node (lf 7046766629) (lf 11543642156) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1035953265466703956) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 7969840193544191967244) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113811198828687) (lf 3211625) (lf 8117459206319666413624) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 1026919677798645812) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1022435872199081998) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 7305757407988951777294) (lf 16980484325) (lf 16980484325))) (node (node (lf 1677910037) (lf 1089594) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 138546787287098) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118761685926086) (lf 1022431475763118118) (lf 118761685926086) (lf 118761685926086)) (node (lf 16443547829) (lf 8117414150532183326740) (lf 16443547829) (lf 16443547829))) (node (node (lf 855771900802154638) (lf 126450683084807) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17047216302) (lf 15435956326) (lf 17047216302) (lf 17047216302)) (node (lf 53332690034767) (lf 5460875833932270125068) (lf 53332690034767) (lf 53332690034767)) (node (lf 3482023) (lf 7674584212968361459744) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1187973) (lf 3293511) (lf 7674692302657953431590) (lf 1187973)) (node (lf 3154485291) (lf 95663954542638) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 9150611998930776129622) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227497) (lf 5534689832924518449166) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5436219409) (lf 3539315) (lf 8117450201319434911804) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 688182) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553310987325458780586000) (lf 124804502634516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449731119) (lf 1044913185855619086) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877013) (lf 1089620) (lf 14563877013) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 13691125836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297449857048) (lf 1022420481854636088) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466033208) (lf 936830092662407188) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12013838499) (lf 774706000950558750) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1026932871938080844) (lf 55531042086981) (lf 55531042086981)) (node (lf 69825364418591) (lf 7305577262904345001996) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195157) (lf 8117360113933724549152) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 8117423164328507850784) (lf 286731)) (node (lf 6641602578041397330052) (lf 138549069316126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118211393167559) (lf 8043744299713359953998) (lf 118211393167559) (lf 118211393167559)) (node (lf 843875) (lf 7674566187574735667212) (lf 843875) (lf 843875))) (node (node (lf 1400971) (lf 3227993) (lf 846773493277622320) (lf 1400971)) (node (lf 97318390292621) (lf 981880383795314734) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 1022398488668962828) (lf 121509793849485) (lf 121509793849485)) (node (lf 811051) (lf 6125039686479826386958) (lf 811051) (lf 811051))) (node (node (lf 14161207443) (lf 3441023) (lf 936853182406590526) (lf 14161207443)) (node (lf 3691421747) (lf 138546787385398) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 1022418281220735008) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 6493992585651732906004) (lf 679987) (lf 679987))) (node (node (lf 6241296397) (lf 1089648) (lf 6241296397) (lf 6241296397)) (node (lf 4094124085) (lf 16912449620) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 1044959920737026108) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 6936768487716607623190) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597603) (lf 3391797) (lf 972865486751203360) (lf 1597603)) (node (lf 783718705347707014) (lf 11543167020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 981902372551442516) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 7674638245168773726220) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1171471) (lf 3473761) (lf 8117540266714912718896) (lf 1171471)) (node (lf 8707655931444491223180) (lf 125356405981236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1044959917515800588) (lf 1695823) (lf 1695823)) (node (lf 9224444023323630321834) (lf 6936768483318561112078) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517438318590189256710) (lf 95666437783598) (lf 8560262142076933308496) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 16643981370) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1022425978070679588) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131061) (lf 792714904586289172) (lf 8121131061) (lf 8121131061))) (node (node (lf 52231030431759) (lf 125353251864660) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148527) (lf 139652607492186) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389402717) (lf 1022435876628267088) (lf 8389402717) (lf 8389402717)) (node (lf 17114718399) (lf 8560136009401529499670) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1368199) (lf 3522875) (lf 7674728330355460833316) (lf 1368199)) (node (lf 11342766245) (lf 918828888426643500) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 126451354222676) (lf 15638143177) (lf 15638143177)) (node (lf 1044962122311188646) (lf 7674701295563557027852) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7600842271574581174406) (lf 3506539) (lf 936849883871707192) (lf 7600842271574581174406)) (node (lf 97318524477583) (lf 1026919678603984948) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071971074416656582) (lf 1022399588717477908) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980484269) (lf 846754801579950094) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 8926167098) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796951) (lf 138546787385402) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211594469526) (lf 1044959919260631078) (lf 118211594469526) (lf 118211594469526)) (node (lf 8121147447) (lf 7969849205141493235732) (lf 8121147447) (lf 8121147447))) (node (node (lf 6509830161) (lf 7516979207) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 16643981424) (lf 1597507) (lf 1597507)) (node (lf 69825498701911) (lf 7010402336126691033100) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 6936723457217891975200) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253521) (lf 3440973) (lf 7674701309857208188966) (lf 1253521)) (node (lf 11745468587) (lf 117659421818926) (lf 11745468587) (lf 11745468587)) (node (lf 14698504331) (lf 9298194958719975735382) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899593) (lf 6936642382528994508814) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14026940559) (lf 3424633) (lf 891816086621175868) (lf 14026940559)) (node (lf 1450033) (lf 15301640246) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 1022408384944848918) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 7010438369321756573716) (lf 17114718415) (lf 17114718415))) (node (node (lf 7969822190145161576596) (lf 14362386518) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280873) (lf 13825114190) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311374549144) (lf 1022431476971077688) (lf 119311374549144) (lf 119311374549144)) (node (lf 136905641238745) (lf 990873288190951444) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8338730055520019054755) (lf 7600842271570151194654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115943860034904068) (lf 963882476886474828) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690051161) (lf 666609716973174796) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211543) (lf 7010591498306157215776) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 7969876233336327274528) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 918821191845249054) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 963883577471844430) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 8560009903114404757516) (lf 1859747) (lf 1859747))) (node (node (lf 3020038157) (lf 3359067) (lf 7674701315354766327856) (lf 3020038157)) (node (lf 103915728511141) (lf 98959939256372) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960662733) (lf 1022408384273760268) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 7305631307199385174030) (lf 1941731) (lf 1941731))) (node (node (lf 5704425491) (lf 10604306462) (lf 8560280146579838173246) (lf 5704425491)) (node (lf 12148170915) (lf 1117019159478976566) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1022425977802244128) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 8117306064141126238228) (lf 2007219) (lf 2007219))) (node (node (lf 1279072875734892556) (lf 16644087928) (lf 1279072875734892556) (lf 1279072875734892556)) (node (lf 8389107771) (lf 125358687682646) (lf 8389107771) (lf 8389107771)) (node (lf 6510321755) (lf 104460249186366) (lf 6510321755) (lf 6510321755)) (node (lf 16980549853) (lf 792716004097916950) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 303109) (lf 3424567) (lf 1044923081460269088) (lf 303109)) (node (lf 1035923583015338118) (lf 112161729380396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 1117010363385823316) (lf 5973352521) (lf 5973352521)) (node (lf 9003056068993060733092) (lf 6936804511016068513804) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81604190059559036492267526) (lf 3391845) (lf 7674692312553558081592) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1022408384407977998) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194637) (lf 8117360104038119899150) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171548823) (lf 1026919677798285319) (lf 990910671586295896) (lf 118208171548823)) (node (lf 103916265447589) (lf 112156629106746) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 1044959919126413348) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564565) (lf 7969822183543728963604) (lf 7852564565) (lf 7852564565))) (node (node (lf 12819112095) (lf 1026938371845161046) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705583) (lf 16643981408) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369933) (lf 1044959922079203408) (lf 8389369933) (lf 8389369933)) (node (lf 2081020) (lf 891795195900248086) (lf 2081020) (lf 2081020)))) (node (node (node (lf 598033) (lf 3195205) (lf 6936768496512700645414) (lf 598033)) (node (lf 11879653541) (lf 1135001672419770412) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 981902374027870294) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 8117450174931155845132) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 3441009) (lf 8560280143281303289912) (lf 2214731791)) (node (lf 105015105904807) (lf 9150620987438333214772) (lf 105015105904807) (lf 105015105904807)) (node (lf 1071971074416623758) (lf 1022413882368851988) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523751535) (lf 855762000834707470) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 13690830853) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 139646433361978) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1022421580829409328) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 7969876226739257507860) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805821592) (lf 1135032459349426276) (lf 10805821592) (lf 10805821592)) (node (lf 13624713411) (lf 139654889193596) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701855) (lf 5903624713299868942348) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326217) (lf 8117315077937450762272) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646745) (lf 3244369) (lf 8117504232420335550502) (lf 1646745)) (node (lf 783720904639398026) (lf 126455514972206) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 51132727140365) (lf 8486529214475047567450) (lf 51132727140365) (lf 51132727140365)) (node (lf 1049465172316979368) (lf 8117234003248553295886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11879587985) (lf 3187075) (lf 8560226102284798001212) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 16912449590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912791199888) (lf 1130506870629826582) (lf 114912791199888) (lf 114912791199888)) (node (lf 62129722499121) (lf 6051252713483388846100) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119857371824266) (lf 14630469639) (lf 119857371824266) (lf 119857371824266)) (node (lf 136351858458776) (lf 126457662455886) (lf 136351858458776) (lf 136351858458776)) (node (lf 136354006106264) (lf 1022438074040942648) (lf 136354006106264) (lf 136354006106264)) (node (lf 16711884985) (lf 6493974572352735019030) (lf 16711884985) (lf 16711884985))) (node (node (lf 55528894341157) (lf 1035914782559354910) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 9371909871923351961676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018337) (lf 6936651388628737638412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 828750298675085344) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 7674737335355692335136) (lf 1138823)) (node (lf 56628540137507) (lf 8412643126002923978782) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 981897975981359182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 6936723446222775697420) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 95117487743115) (lf 3490139) (lf 7674728336952530599984) (lf 95117487743115)) (node (lf 130304812916909) (lf 12080070708) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793800333) (lf 1022421578413490188) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 720654012013346830) (lf 1958115) (lf 1958115))) (node (node (lf 810731505810817156) (lf 94563637493767) (lf 8117504248913009967172) (lf 810731505810817156)) (node (lf 33538930286629) (lf 13825065018) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 1022438072430329888) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121431) (lf 16912539772) (lf 34636831121431) (lf 34636831121431)) (node (lf 8389107757) (lf 138552827412566) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605901) (lf 1022438074846249028) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980353213) (lf 8117396137233185439766) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1351813) (lf 3227961) (lf 7010555471708161441828) (lf 1351813)) (node (lf 3825541159) (lf 119858310889516) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 125351037239380) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 8117396131735627300876) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 96217938927759) (lf 3359079) (lf 7674701319752812838968) (lf 96217938927759)) (node (lf 26941189316623) (lf 1026919677798547508) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 1022424877082640398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315693613) (lf 7674674275065304383502) (lf 7315693613) (lf 7315693613))) (node (node (lf 963853893275631750) (lf 126452897726518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 134702591025301) (lf 113256140750906) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1022421580158320678) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114405) (lf 7010609506107596963860) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546511) (lf 1135024762163740677) (lf 10671546511) (lf 10671546511)) (node (lf 69823216672799) (lf 15301738596) (lf 69823216672799) (lf 69823216672799)) (node (lf 16913244378) (lf 1044959922616074328) (lf 16913244378) (lf 16913244378)) (node (lf 3293443) (lf 990874387702579222) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187975) (lf 3162439) (lf 8560081975002093977638) (lf 1187975)) (node (lf 15637815465) (lf 927837185984872494) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 1135024762163822678) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243913) (lf 8117540246923703418892) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473613) (lf 3359091) (lf 7969849227131725791292) (lf 3288473613)) (node (lf 131404458746023) (lf 6442926134) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434573) (lf 1022425976996937748) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927759) (lf 936826794127523854) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 13825064965) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 119860458373196) (lf 1515577) (lf 1515577)) (node (lf 66526963769429) (lf 1022435874480783408) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077753) (lf 8117459186528457113620) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1335331) (lf 126452763590758) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 9371873843126332932172) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451407) (lf 6789068428839538032652) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211535) (lf 6936768493214165762080) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006739467) (lf 3391829) (lf 828759094768107568) (lf 1006739467)) (node (lf 26941055082509) (lf 139649654702126) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 139646433362016) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909421) (lf 6493929531958414721038) (lf 909421) (lf 909421))) (node (node (lf 1204243) (lf 3416479) (lf 8560280145480326545468) (lf 1204243)) (node (lf 97318524526761) (lf 113256140750902) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 972859989528608790) (lf 5839167571) (lf 5839167571)) (node (lf 111225344864161882050265136) (lf 6936696429023057936404) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 119857371824266) (lf 15301640197) (lf 119857371824266) (lf 119857371824266)) (node (lf 34638710399019) (lf 139651802185806) (lf 34638710399019) (lf 34638710399019)) (node (lf 12765696389844770185290) (lf 1022424880169648188) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1040507) (lf 7231844335302459260950) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044227608580) (lf 10603888670) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026932878649892996) (lf 1035940071327137868) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332555735073) (lf 6051252709085342334988) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 7674692299359418548256) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 7231979448788838760480) (lf 90119)) (node (lf 125905692598437) (lf 126454441230366) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1144026463994773580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944727638820388896) (lf 7010483400919983849484) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1171595) (lf 3408215) (lf 7674692308155511570480) (lf 1171595)) (node (lf 90673421238057828838834188) (lf 8486430111093989425198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 124805308178464) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 8117243010447808053262) (lf 909387) (lf 909387))) (node (node (lf 14161191059) (lf 3359103) (lf 891817186132803646) (lf 14161191059)) (node (lf 97318457376912) (lf 1035945568885194806) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698602707) (lf 1022407286104293408) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 8117288049742616723476) (lf 974931) (lf 974931))) (node (node (lf 6241394701) (lf 15435874311) (lf 6241394701) (lf 6241394701)) (node (lf 11585104751532957909034) (lf 15435874388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832853195) (lf 972880881860149308) (lf 14832853195) (lf 14832853195)) (node (lf 2056411) (lf 7305658333195195957270) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3244337) (lf 936836689732173856) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 98967589650476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 1144027563506270286) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 7010555458514021908492) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 8117504237917893689392) (lf 7527046280383705464964)) (node (lf 130304812884109) (lf 117659824472116) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 1022435872064864268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859755) (lf 7674593210272011567118) (lf 1859755) (lf 1859755))) (node (node (lf 1237015) (lf 11678031918) (lf 972886377472131142) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 15301640250) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 102762974726246480931749908) (lf 1022418281489170468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389599349) (lf 7305703368091958116372) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636696838159) (lf 1135019265209892940) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150149804) (lf 14630649946) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510321749) (lf 1022438074980466758) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 7969840199041750106134) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 581639) (lf 3440955) (lf 7674692301558441803812) (lf 581639)) (node (lf 3825606697) (lf 136350985551916) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 125351842578516) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 8117414146134136815628) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 891813887597920312) (lf 6420178585566483398790)) (node (lf 105015240155307) (lf 1035926877187604532) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405666967695) (lf 1022438071222370318) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 7674692289463813898254) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797335) (lf 475143) (lf 2214797335) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 119854284357690) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761685926038) (lf 1022435873809694758) (lf 118761685926038) (lf 118761685926038)) (node (lf 8523817079) (lf 846758100114833428) (lf 8523817079) (lf 8523817079))) (node (node (lf 1318945) (lf 126452897726560) (lf 1318945) (lf 1318945)) (node (lf 17047216286) (lf 136354877866086) (lf 17047216286) (lf 17047216286)) (node (lf 69825498701915) (lf 5903597691702104670220) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 8117306070738196004896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 3342663) (lf 7969840207837843128358) (lf 1253509)) (node (lf 3959791659) (lf 112161863598126) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 9298185951520720978006) (lf 14698537163) (lf 14698537163)) (node (lf 108807751456828358694338600) (lf 5903624714399380570126) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956877) (lf 3252619) (lf 7674737350748855124028) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 14362001462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 101553901350691461298454544) (lf 1044959918052671508) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 5903633724897170210836) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 688135) (lf 12416458905) (lf 12416458905)) (node (lf 94300641405253634983526424) (lf 136353133035596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043081) (lf 1022421581366280248) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712114409) (lf 8560226080294565445652) (lf 16712114409) (lf 16712114409))) (node (node (lf 11476983971) (lf 94568603549726) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1035940071327039564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825364353055) (lf 7674512144379207122956) (lf 69825364353055) (lf 69825364353055)) (node (lf 3277077) (lf 792721501656055840) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 855771896439357472) (lf 548875)) (node (lf 8412490009117514285188) (lf 139648580960286) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007486189767) (lf 963883576398102606) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876195) (lf 7969714092754625363980) (lf 1876195) (lf 1876195))) (node (node (lf 1663115) (lf 3277145) (lf 8560136023695180660784) (lf 1663115)) (node (lf 103915460059301) (lf 95665028595758) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301381) (lf 1022399588180606988) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 6493974567954688507918) (lf 614443) (lf 614443))) (node (node (lf 1466515) (lf 3473791) (lf 8117540274411494113342) (lf 1466515)) (node (lf 3959857203) (lf 139646433230902) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 1022420480244023328) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 6936714443421567451156) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241624085) (lf 917511) (lf 6241624085) (lf 6241624085)) (node (lf 68723570860085) (lf 17046683732) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817045) (lf 1022424880303865918) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088513050675216444) (lf 7010555464011580047382) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 8560262115688654241824) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1144008871808253996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 117654187327572) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 7969786150348663422988) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 25840603766799) (lf 3490145) (lf 972874282844225584) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 126455917625396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232238784583) (lf 1022399588314824718) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 7010555459613533536270) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 12080021509) (lf 990906273539784784) (lf 84023517546404981246148614)) (node (lf 103915996995749) (lf 16912449594) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 1022431475628900388) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 6936804515414115024916) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613844549654) (lf 8926396500) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 34638576148511) (lf 15301640288) (lf 34638576148511) (lf 34638576148511)) (node (lf 68725718556749) (lf 1022438075651555408) (lf 68725718556749) (lf 68725718556749)) (node (lf 140204511707326) (lf 7674701301061115166742) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1630343) (lf 3350935) (lf 8117504231320823922724) (lf 1630343)) (node (lf 11879653543) (lf 963864884700430380) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 1117019159478976596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071983720075411622) (lf 7969849200743446724620) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7600842271574514024582) (lf 3285391) (lf 8117540271112959230008) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 9150611980239078457396) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 1022405086275698708) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906480301) (lf 7305766415188206534670) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 125353251864634) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 139646433230906) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1022418282294476848) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 8117423157731438084116) (lf 8523800679) (lf 8523800679))) (node (node (lf 10625756950164884619280) (lf 1035953267547095140) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 16912449648) (lf 4765294659) (lf 4765294659)) (node (lf 53332690001951) (lf 7674485122781442850828) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227913) (lf 7010510433512864399392) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384593) (lf 3457357) (lf 8117423167627042734118) (lf 1384593)) (node (lf 11611234467) (lf 119858445107246) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 119854284406874) (lf 1679437) (lf 1679437)) (node (lf 136904835899561) (lf 7010429358823966933006) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805715085) (lf 3449251) (lf 7969930291925018607676) (lf 10805715085)) (node (lf 62125695688749) (lf 15435874358) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912791199944) (lf 1022413882503069718) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114718383) (lf 7969669061156398088212) (lf 17114718383) (lf 17114718383))) (node (node (lf 14698143891) (lf 14362402902) (lf 14698143891) (lf 14698143891)) (node (lf 136901614280857) (lf 117661569302606) (lf 136901614280857) (lf 136901614280857)) (node (lf 136354006220952) (lf 972878681226281016) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905641238713) (lf 8560280123490093989908) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 98966650126366) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 8412679180088710447180) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690051153) (lf 8559955859918876213260) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227927) (lf 7674674284960909033504) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 8117450185926272122912) (lf 1138821)) (node (lf 1368103) (lf 9371864810638310735902) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 9298122896727891165262) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 6936714439023520940044) (lf 1876069) (lf 1876069))) (node (node (lf 5167521805) (lf 3391835) (lf 7969849220534656024624) (lf 5167521805)) (node (lf 97318390243469) (lf 12080037940) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 1022413881831981068) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 7674566188674247294990) (lf 2056429) (lf 2056429))) (node (node (lf 5704458261) (lf 94566925942828) (lf 7674737355146901635140) (lf 5704458261)) (node (lf 12148170899) (lf 1144040757645852726) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1022431475360464928) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 6494001592850987663380) (lf 2056419) (lf 2056419))) (node (node (lf 1279072875734794252) (lf 16644104312) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4094074925) (lf 126458199326806) (lf 4094074925) (lf 4094074925)) (node (lf 51133398294605) (lf 1022425980218163268) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980549821) (lf 6936804516513626652694) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 565253) (lf 3473719) (lf 8560036937906308562980) (lf 565253)) (node (lf 1384489) (lf 113261241024556) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1135024762163740756) (lf 7047094345) (lf 7047094345)) (node (lf 9003074083391570215076) (lf 7010591487311040937996) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370651179753903570950) (lf 3424613) (lf 7969840217733447778360) (lf 81605370651179753903570950)) (node (lf 26941189349415) (lf 139650057355316) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 1022413881966198798) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584194605) (lf 792711606051405838) (lf 7584194605) (lf 7584194605))) (node (node (lf 118208171532435) (lf 1144013269854748677) (lf 118208171532435) (lf 118208171532435)) (node (lf 103916265447573) (lf 112157702848570) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1022413883576811558) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 8117396136133673811988) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357582479) (lf 1035945570965700694) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705567) (lf 16912449632) (lf 69823216705567) (lf 69823216705567)) (node (lf 139103053766861) (lf 990910671921840216) (lf 139103053766861) (lf 139103053766861)) (node (lf 2081016) (lf 8117504223624242528278) (lf 2081016) (lf 2081016)))) (node (node (node (lf 335897) (lf 3260741) (lf 7010555472807673069606) (lf 335897)) (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 9150566962934502342742) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498697) (lf 8117459182130410602508) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473615) (lf 3457393) (lf 1044936275599802424) (lf 3288473615)) (node (lf 96218744414351) (lf 9371981916323250487348) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071970524325265550) (lf 1022418280415428628) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584211023) (lf 7674737325460087685134) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 13691297868) (lf 5973155865) (lf 5973155865)) (node (lf 93696104730989123407855654) (lf 113263388508236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 1022424879364341808) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 8117450179329202356244) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805821584) (lf 1144039658604183652) (lf 10805821584) (lf 10805821584)) (node (lf 14161584323) (lf 7896134317226884448332) (lf 14161584323) (lf 14161584323)) (node (lf 52232909938767) (lf 6051198665889813790732) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195149) (lf 747685505382268960) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646761) (lf 3260753) (lf 936839988267057190) (lf 1646761)) (node (lf 1417261) (lf 11677859886) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1035953265466703968) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150634525732254580904) (lf 666610816484802574) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027071633) (lf 3219847) (lf 8117540273311982485564) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 17046683702) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912791167120) (lf 1022424877619511318) (lf 114912791167120) (lf 114912791167120)) (node (lf 62129454063665) (lf 6125039689778361270292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14631026834) (lf 786437) (lf 14631026834) (lf 14631026834)) (node (lf 1116994424494424216) (lf 13825343566) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1794139) (lf 124806918553656) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 6789122477532624715798) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88253503491431971867082756) (lf 10603675678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 981896876469731404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332689952801) (lf 7010438364923710062604) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490077) (lf 8560118000500578123808) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 8117459193125526880288) (lf 1204359)) (node (lf 56628540203047) (lf 8486430102297896402974) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466154191170060422) (lf 9371927887421373104206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 7010510422517748121612) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835723) (lf 3539291) (lf 8117450194722365145136) (lf 112711552835723)) (node (lf 130304007577741) (lf 98963563167796) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 1022424876948422668) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056431) (lf 8560009904213916385294) (lf 2056431) (lf 2056431))) (node (node (lf 83572884127876) (lf 1026915281966759980) (lf 8560226106682844512324) (lf 83572884127876)) (node (lf 33538930286613) (lf 688186) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 124805307940896) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 8117315071340380995604) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165847) (lf 17046683653) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100905971885) (lf 139652339056726) (lf 139100905971885) (lf 139100905971885)) (node (lf 6241869901) (lf 124807723860036) (lf 6241869901) (lf 6241869901)) (node (lf 9335178535360133824700) (lf 7010609507207108591638) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1613957) (lf 3277113) (lf 8560081973902582349860) (lf 1613957)) (node (lf 7046766631) (lf 11543511084) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 7516979284) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 7010609501709550452748) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113810124972175) (lf 3408231) (lf 8117423177522647384120) (lf 113810124972175)) (node (lf 34637904994319) (lf 1116991671688134708) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 1022425976594284558) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 8117396132835138928654) (lf 8389501005) (lf 8389501005))) (node (node (lf 963857191877664902) (lf 8926396470) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 134702322458773) (lf 113257214492730) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 1022424878693253158) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114357) (lf 7231970434992514236436) (lf 16712114357) (lf 16712114357))) (node (node (lf 12819095703) (lf 125353251864672) (lf 12819095703) (lf 12819095703)) (node (lf 69823216607263) (lf 136354743648356) (lf 69823216607263) (lf 69823216607263)) (node (lf 138553297944780) (lf 124809334472796) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326211) (lf 1044917583902130198) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253511) (lf 3211591) (lf 7674674288259443916838) (lf 1253511)) (node (lf 15637881001) (lf 95663954509870) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1144031961552781398) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243881) (lf 972854491634925580) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5435957261) (lf 3391859) (lf 855787289602146364) (lf 5435957261)) (node (lf 131404458745999) (lf 7516667958) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192783) (lf 1022431474555158548) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 8560226076996030562318) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 13825515598) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813353) (lf 13690994764) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 1022438073504071728) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 891794096388620308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 1135033558861054054) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 963882476215369804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451359) (lf 6936642381429482881036) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 7010555469509138186272) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597722763) (lf 3424597) (lf 8560118009296671146032) (lf 9597722763)) (node (lf 33538393350157) (lf 7600977388355065577518) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 1035953266137808996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893027) (lf 6936651389728249266190) (lf 893027) (lf 893027))) (node (node (lf 1543675923) (lf 3441021) (lf 1044938474623057980) (lf 1543675923)) (node (lf 97318524526737) (lf 125351037141046) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107603027) (lf 1022435872735952918) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 7010483405318030360596) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214764557) (lf 15301910628) (lf 2214764557) (lf 2214764557)) (node (lf 94905178124558541550665770) (lf 14362001492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388745191374922) (lf 1022425979681292348) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007707) (lf 7969714098252183502870) (lf 1007707) (lf 1007707))) (node (node (lf 99517413499043) (lf 117658348077086) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 112157703012428) (lf 1630279) (lf 1630279)) (node (lf 53332287299617) (lf 6125039685380314759180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 7969840204539308245024) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222c3f5c8f50fd5494e0b3925291bf23f446f870ea4cb016c3e788e7104e0be292bd2570fdd498e1aa82bb14b11f9647b87e4a4c31f5c3e6525f8b2616742cc8be298b303fc0964c5398a6170c2e285c71831314e6298c270bae317a629c5d90bba303a61dcc1b0bc2314a60fcc590b96307a600c5cd0ba230325fccbb9174217645c94beb97f22fac600859718812fae2c7859117d52fe66388bf90b4630ea92ec15f0271496e20f84d6906b23bc41a52598e6e238647788e10e1d20b647e882c8fb723d43ed488d911a495e47387fca4ab230c42447d791ee1f5a929c0f500f1494607b8078a49f21ec292524d80b607e4925c8010f9920ce8a488328fa3016c3e8888ea4931f3c473887493b311cc5b0480391ce200a4ebc9d713b201e2923c0ed00f122760b5807882f31d442ec85050af62274458884b12220e0c34487aa82ef05e40118176a48b099c1c98382a4870e0c91d8580a483141c1ed841aa47f09040fb523d8f0e1bb43d7523b909a214444f52398f020ec445752378c0a459e8b38894a46b03d40ec488991de2222919c0f900f148c6428884c906f20dc461c8d91185474e3c083b123a5241e48388430f4b1df43d2870906fd48be8b688f8a45b0bb4171522b8a0a170c2bc522981f213e4913c077061121ae435922591fa22a28ebc60d23ad488e1408e26a4431d3c36d87a2a43f03ac064521d880218f290dc5ab0d8602648b252198fa2016a41ec8e7107922464488841914a2102409c6450ced1f263e4881291971b543d1469191961a423e0c7c111f5485e26e86fea42b1f2447c878ca42703142695211921222523d4c77d0f51483e038807503a5483637087a8915f1d4c3d347c78f8e22ba8e1c05b23860daa905c109028115be36a87530f4515ae2a8853a860b15ac03a856e86030c140378300a4131b8c3be875307761e92903c46908ca00ba902c77d0f161f14901c77d0e9e1b6c3d2520184ba19da320c60d0c8147fe30886e90832193a8fec253049a18c28fdc6110c2a08ba464c7c911921a428fcc7c7113945662ee877d23f21e2c47c87c9112a241c8ac51f98bba115c370877d0e021c0c3d184f50af147de47e8896a3eb118c22f802e89eb13d444b51f385960c1a8f8c6530c7d47be3098615005d47b63a885e10f4547ae480886f91b221ba8f4c6b709ba114c04c847ea3cf1bec8f2c8fb11fa234a8f1d13b11a1206e35b91d90df6206c48488d0a3c313fc2cb8578a3bf1b548eec77d0f49211630787410d8a18c240ec1e904691f168e58906896b183442288490f821f1440e88bf11960b1432084b50d21476e40f88c191de23028ecc26505de0b0a8ebc4010c8147560788306a3a70c441bf51d184d20c441c347a38efa1e8a8e7c895121221a28e6c8952397242447c482191b220828e4c22d0dd608c28e3c04d045a1bac8bf51c586d2016c8e1c83f0fa3233c3e851c187a610721a5c03d049a0784108434186821c541a551bf81ea076a051c0390536028a082c107020a1c8a8dec03b0e7e04928ddc7210a893fa68dd8fdb04963fa28ddc24704923fda817d1bb205e10dc81151bb887210d481451b98c8a11048cf46478c22191c35651b78e8a0d128dac1e1041d46ce1a283410e7e1d1412c8676a363013c1ec845d083546ae127824d0555406e8d5901b085e40a28d7cd150852345a808d0112042109c80d5011885a10cc80851ad85aa079c13a51ab886e10cc80951a9849209147ed82971f81469e37491a588ba1ab2053c039054a1264053519f809a467a8d1c3c30dde0f1a08ec10302c604728d0c26d0d9e1184356519f846200b420f519d809e110403c519b86ee19a4108519985360c228cbc611232b1e14391519386760dcc39e8210a3230a848c1518f86f20dc439f8348a31b0cd41b8518ba306029436782aaa31303bc0e851878ee60de403a8678a30b112c3b98678a30700e4051480191ee20028bec04d22f945fe126917ea303059c0ec517f809a0784118517b859645ea8bec231003601e28bdc04d049e08ca003c00f000e000402d84030f96217647a885c8ff3211447e87f8890307d41cb8480a2f31df43a983bd0f5545de2258078a29f453c3c988f90f92210c46e837f0d1a1c3a8a7c67f0d061c3c1bf88e111de211a3e1c1010245188e3c3914e890316c41f287350132182c31188b70f86205443691450d1e12028bac06d0ad9233643886910f8e23328b9c4fd0aa214e28b8c6f109ad45be0b78171005d45b64848842a2d71df41888753070e452c3d25169a2aa18028b3c909114d13d63e0890a89df13bc03884f4a2cb136c8b1c45308fd4586209802ea1b3436471f847321b545163619144a2bf1df41da86e304d21ea48a58382a283182c39b86bd228145762a886008c5f183c317515b8fde239c3ef51598efa1b8422b87a30e0e15e28abc77d076e0e441338382a2ab44ec453515387e200ba8a8c7870a0e453e233858aa29b1ccc36083990f19451e2ea877d0b5a451c3e488f90f1e1c0438287a70702452e485914991fa21128a3c77d1086241c1c087090f4d451604c8286a2870c3c1bf514183ea188a89fc4db0c010dd6223867886e70dd40398372a27b0c441c2513b9212241a0ebc5a30a4107560ea806d03ad44e61ec8422a26f172c2298401097119ce0368073061119c633880770ce5) (ReplayFast.packedGroup 6 0x33e04380cea5a3041409052cf8caa478635d91e0a59b1b043c941d787ca154427e873503ad4b2e362862ea59304bc963c7eb0f7d4b163a0862ea587021c06452c1821205ca95fc59108aa239a95ed1670c054aee290888311754ae62d492b78d7e1e2a484c4db12114ad613483950f264ace9178382a56315742c78600a2bb16948ae52af84ba19d294dc4ff24b7115c2bc525390fe2262922c1090271490e395855d0ec148fe3e6882905f548ae2a585450a1604e290ec5070b1547861f2861ca3b3155c3b051d184ba19e2267c6a1099d472e1e9841ea353054c8e2519b8aa61d8246cc45511b112d637284b48117011c04551998f02490a8c9c2572335453e3bd914e81130124044518d8c1e4a6a8c5c01d24b505e63c0817890370bbc40d51878072462a8b5c7552439451e12591a8a287095c8c9513d84b6461a89bc395228d31661d8916a92131b7489b48fd8f02450a47bc04318b123d612d925291df1df48e548ed8f024912473c77f2455239601a923e91c71b648ec48dd875a4742457c77d115d23663bf91e091af095c8c648cf810205ca45ec0f123310e0e3c083828c3b182c30e463d8c1a18f20fcc03503f107ee01a81fa83ef00d40fb43e9806e0fa21f3c03707cd0fae01b83ea813700c404d412f808604ba096c043025904c602181308257010c095411b8066046a05ac041016902e602080b8816f010405b40bb808202ea111c0450445089602282248443011411043ed806e0fb20fec03503f9089e0228226916b1e0489e4405808e1012203c047080d100e02384028813011c20447a78efa1e9a31fc60d0c7d21f647e887c916323f445a47d392121f4a442c909117921de4848884906324244184857919e215a407c8cf101d201646788048fc3233c3f04863919e21da430c8cf10c52036473880c8fdf239c3f7485191ce218240cc8511031220e458888290e322c443847f791621fda348c8d90d21231e46c88d6916f23bc476482f91de20ba43fc8ef10fd216e47788b6909f213c42d4893909e224a43cc84f10f1219e4278866914b22944634829914a20a2408c8a51021201e452880690ab23dc42a47bb91ea1eea450c8f51141202647a88088e1f239438747d591c61c3a3e9c8dd0e1d016e3ea805a8f9b1f4c02d47cb8f9a016a3dfc7cb00b500563df80148f7b1ef400a484d909a214448987aaa3e31b4c30691f0912f177c1db83810e1a1df41c1868f0e121a243d5890b11fa225c2c0520d8efa48321bfc78106fd0e1e3c0838687031e041c043858f020e123c5c77b0f151e4e3bd87928f231dec3c847ab8efa1eaa2bec77f0af916063bf85808af31dfc2bc457b8efe15ea2bfc77f0afd187e305861e8c43182c31044818d861202950c04f25414a563099294a4bb012c92e521f8092487a920c04f24812076026881ca38f09348e351c9809a4722051c0f1014547f630791fca383013c8e0520b8096482a8f6c6e123d946d612691b4a35b02348d6411d807604728dcc2532371029e07980a6a30b097c8c252ad81024642116c04d045908be026822e846301341184235809a08d220fc04f083d108e0278422883b013c20e441b809e106a210c04f084144e602791388f5f1e143d74233809a08ca107c03d041d162e3c3858a815300e405440a5807202920f6c61503d90f7e30983de824700ec091411f8076047a065c0490195033e02480ce8c9f184432747c380761f0a09dc04b027504f6025813c8283012c0a0413f809604fa066c0490199031e02480c68193012406440ab807202aa090c03b024104e60258138824b00ec09246318c1e18c231ac60f0c691936308864c8c97184432546498c221922106c03d0419085601e8214842300f41084213807a084a1fbc03f07ed0fd601f83f487f700fc1fd43f9807e0fe21fec03f07f945363bd914c8c67183c31946378c1e18da3cfc7830f3d4a7e3bd929e804300f401051fb809a47ea3ddc7bb0029022e072842909cd0226063808901161ab2955cbcf14f60bbc52452a9883e184c1ed8722a54f1c8c952c5090a1600ba951d05520f20d4c7c652a187b2107294fc77f0f022d2294ec6bd03ea0a0a7a7cf4f009e152a94dc6150d4e0844156529988a6136c25e525b804e11a492d4f4f8a96151c1ed841c9ca339447a7817f20194a5e0b481daa52b10fc22283dea527117426952918ad2152a947d28f0306061c6f6528f9eda05fc730402180c20084108528d9c0e3bfc0c6900c9ebf3d9473b84b11ebd441e76a910d0962441a945ca0d03922eda93bc84d10a249da90ac77b242945f68be82e2a513183436f8757251548961da928891f7489447d528b843e18fa944c6e3120f1dec4834843929616bc4a647c98f92210a943d1db05854a1639786b90f1b1dec3c6481791b2205a941c4011b511e3e3bd878ea28709a48a1528185161ab28e5c5050bb215ea483c78d2396241a439c8d910e549fe2ec87a2a42b4854421527d8a7a1c8a93dc3190e4549e63c08269075a0dfa93bc9132405205645b88ef102949d64108848a4e708e46a65261a4c2016a938c5a322b9225644a8909114e18028e7d1cf08f122e646c88b8a4df1e1416783c8a4db27dc924c3bd15b51f3e47387cf00b5139e273924900b5492e02d924b03ed49ae45b88ef11fd49a62a081c4911b073c4468562a4cf)) (q (ReplayFast.packedGroup 6 0x4cd607b9334a94f03a497154a581ea4a5aa41c3e5290550fe0b3943ea5631d4c8ee516b8c1a45aa8b3d167256150661229418a947522437c54a187fe136426652e98dae183432d92e8a93f01b409c549d8a0e1512a4dc4190a8949fe3a8927ea933194437c54978cc21d828d3c611234d525689d9220a92748c448991dca92351c430f548fa8e21d82a46c317020a0d22416c82d11d5522e8ee868906fd522645b88d4a90f04442885485a61a0fd41e98544a907187423c88bb90e222eaa40c6690ef151fe20091ed0bc2243c43984b8a8fb0f8423c547b8daa1ad427086f8a8f3194417686faa8ef097c1bc5469a8d2243aa3ac8b111a551ce330861ca8e322c4475546f85660abc0ff8271005d51b62d683950f2151ae329861ca8d3231c37d54678e660e3c3c653498d924d228f1d1e30df151962d287310f15518e27784f901da135a3b6c76d0e4504ce014802302664e82a30c105289d517e20f841b23624e0aa2ec13d28b704340858722a8b301fc0739183014a4f44063945788ba1bc4a0e5455a8921efaa29c51d01fe046a255c6930d421292251c4ab0d32128a246c49f091a1ab2a28c31506e1513e0b0811ea89b201c42c42238c76088aa25c6c90c6146961fc83f50d8e4692a24c7eb101204ac1108199056a031aa23c03101be1efaa22c69b0d56129aa21c029004a05ec2db83a6a883112c27c543f8ee60dea0f9c1f307d550f63a28636a877219c3fa54398a3a0f3c1f344d582260c8428e83471579133e26784d490531b9c3d742f78f9a20a417b5419808a00d40ef9419044620243ff87bf0cc607e2a1bc0730ae550d64338402a86703e427c5431892e13e2a17c0f309ed50b624c84f8a6fb01cc9be542b82560044110542982ce076aa13c25b060d50960dd84d2a5271bb4949542382d2506ca10c07103b5507e34986a1094d50763679362a83705a42b95419806a1974329924ca82f1fac47b541580ee01bc27b54138ca60fa2a08c10924b9503e07a8307281b01cc0ed540b81de4a5a8f3c6b323cd502621687cea80f03e427b940580ee0c1aa01c6990d560aaaa00c6cd0e861e7a24cc48709321ab29ffc15101fe14c409753fd8cde15d29fdc10f27f302040bd53f7884a15d29fac10f0e454fce0f28210867f09640148105067e4fc63138210849b093411653ef8a8204f29f6c52b0ad94fae081811ea7d31ddc1bb53e7884a1dc42ba53e58c520fe29f1c48f07e94f863f088a2a7bf020405253dd8ee20c129edc6c90d5a0a4431853d980da13da9ebc4190cf14f5603e80b8a7a718941fc53d180fe039c06447a5a27645b43d253cfa3ba4f368a5837ea797020c9e4c0f30149458695293a10a8a04dc8b053c784aa08428f3d1e70f154f169039382a7871cc42d2878ea78310d42ff80e309cd4efe2838546a77b1d2c2ab85c30a714eee87c90ef0bee3ffa9dcc7d311d11c26384837ea76f035c06a8fe0a76b038c06c8e8ea7671fbc09553b1806600dc01a8f10a75f10d46da53ad82c60d229d5cda51a8e18ec6de526f81d60b3c9378088a753201c3e653a799f614bc6d953a580ea01dc1bc539d80de4e729d1c6c10e621e329d0d2a50a8d4e7e3908546a73b01b41bc539b80ea0de28e5c43b23954e660ef81f6a72f0a5c107539586460604683539399ce0c8c69a5391871a0e5c518538f8c5e0fcc8e5538d96ca136c5bb538b82ca04929b9c4fd26e54e262a88119270f13f4292538581de02aa9c1c6e90d594e0637187aaa6ff136c5f952cd8e624b329bec06d060d4dee3718a8e966f2cfc26d8b36a6f31d4c57853778dd21064324537583ea1cdc30f5373861a23829b8c68f070d4db61df936ca6df0e3c47e536d8dc61ea29b5c7670c914da613682aea6cf09b417353658e8a1c8a9b1c26d0d594d8627f857aa6bf0954183535d8c2e0fa29adc82726b320f41b553578562127431b535590fa242a987c45d0dd24c3a9a9c7450c5d4d4639e9304a69f1a2c2bc534d80fe00ba976c73325d945e637091788a7704a42a9853aa697056409c5349841618c241bc83706ad4d1e306875711c14d16328864aa6870e6c399878ea6831f4c47c533f80ee4cf603985748ad704a43ac84fd0ad54cee35582aea6730c441c0533782be04fa99ac0ef09494cce128823283a701bc03981d2a66305a42ba807103b14cbe0e4902ca65b059c1bc532b80da13e2994cfbb03363b82993c2a30d594c960ad8138a647082c990c6c90c6d4c7e0368574a63b1b1c1fc52b98e624ae48e688d8a637099c1c1531989fa148289bc3b7226d4c5e48587c10f154c5635c872f0f154c4e0419182a62307fc15541958fee0652987c41909994c361eb83f4a617452c3d3485190a221d2984c02506314c1e32883ff0c914c1633492f8a60747e42bd52f98c92193434986eb23fa4be411653018f8a1e3297fc6eb0c914bf60f2820ca5f7220c48152f983c218c297bc3d308354bd63c6922f0701220635d85510e6a13f42d183e50a4211e44378880a5e71b9c21f844d0c914bc6129822ca5df47dc2bc52ed87361e4a975c3e7109e016a974d16b0ec24b9e44288e887e71b1c1f9862ea5cb237c48552c58d8a4b12971c087018d4b8608492df82ba04e296ec25b06e14b6e17382e904e608c296cc5391112226296bc8290f994b560b18120a5a7043c18c802502e5) (q (ReplayFast.packedGroup 6 0x546e3ce951aaa4b197ca91c75b2a43183c3088670aa3f314468d839f00e60494670879d030636e2a8ec6130c1e0fe43ad86110c2a084433b951d1b3634c46de861b170954763ce85570c22183c3ad86772a361d7ca8c8c3106f630ce0ae95169863183c3088c330caa30c2a8dcdc10bf63482a8ccd0d0bf635d2628c6cd073e542c628865f0eb6183c30886150c26271494b81db00ea01cc0ad8161042219dc3ce83f92a2e54342ab855d18662ae4618865523c55436a868dbcaa2f1c742a3550d8c1e366c6988d7119c236e430d83210a3e2af2a85c65f0eb60e7c30786110c2a1b34a8589c5137e537494b81db00ea01cc0b082110cee1e74352860f0c260fe4250950d2a2e366c6988dad19c236e4238861b0a3e2f92a8bc75f1aea17e46b6550d9b8236d42fc8dbcaa171e74a86950aaa2b54543078611178a19545de55158c1e184432d86611775027601c871d2a2a1534025813700f202748f755158d3a1a943088613009e107403c9513817e134aa88c1c91411543e308861504615436a868daf0be236caa86c5f70bfa36faa85cd1d1a2e17bc68f49a5aa1234744d28d1aaa1354242ff85fd1b7154266d785fb1b59197e3ce865eaa0f1a3c2bf55038c1e1854a7fc259042153a69298524926714ac4998033039207344f787cd243204dc42087f106d623dc67854e59a26147468d54d98b8649de282857aa31b183c30983f898a3019403780f301f24632627c48f08860fda624c35319d126962fc8d16931f00eca72465f8d9a26941cf860f0c221854309865f0ce2263c4e289bf29ba076c03a807302c208441fc8abf18922b545678ad90ca6169c6e04c498c22183c33891e324ee169c6994abf8c22183c3388c5118922afc627865323c549de307927719c6336c2d3861b189149de30781190642272c62451e39a6a339c1908d78937f019403381da931f18443078671178e26545df8bcd0ca6536232fc9a5073e183c30887b10cbe00e4032806703b626344d0896512fe26144df85a70d62194c8f1465f8d9a1ec44d2839f0cbd199602d884f07d9197e4e1860f0c22197c4d18ab717862f2c5e8865329b253a43b994e1054249dca708d751a660c840928ce28cbf270c352871d0c1e184432f8bc5131e262c5de950329b2195c32c86650b2a162c5d3466584ee34740e581cd247e357c14d866529fd540e4c5898f1322270c13b86510ee61dc4a7094e905420a6ca818d1d1b7234cc6af81cb039a17fc120923f1b5e109421880f309f2124c6ce5503932249da32fc9c30c1e184432f8b2712922ca4358865329b253a43b9877129c20a8493b91e38daa34746dc85f50bfe478c910465f9386197c32887730ee22604a7482a12a06541668e8db90bea36faa81c98129c249de2d385951702049455294ed29e207244fe49818c1e184403180610ce9197e308871129b2197c4df87790cca169c4c08653170d26063078b848ccb3474654817f023a338a32fc3890c1e184413b829b0cca25f44c08aad1776197432f95031a3a357c0e581cd0f9e209c17a83b524ee23f2a81c60f0b4e2e12332c6110ca6198c33295031a3a169c5c355038c22261c4c189890392072c0e68a070f9e209ca788ba50b8e16548af82f51abd53666e08d210306539c673805f024926961cf83890c1e18443668bb529b21e744d2897b175e2ec45928bb30ca6270ca74829b2a06539c690550395561a94307861129c2540c33a844b088e12845af8b83024a04642d88ce2aa0718445d8869d0d4e094ca8183ab076a0b8c5385503861e480ca80c90b22920e02a74d4e929ce1dcca7f49c3938a270a4d2c60f0c2201ac03480390cea2692a7fc711137e1de4a70812529fb53f4654817f19c553f60c181871919270e38894dd138553a668e8d21192253840c68125199d270e4e181db139b53843bc49cb9a4e186c6b449c3a9ba4a5a4dfc9bf1a3a32a40bf938b19c526fe4df8c9103064e2c64649bf830e06349c58cce934b1a943078611007e270c4df89cb0952194c4d28dc1195a11dc6d049c5a9d2059c03281da9383183c30889c1138a194c4e6543181e650c2a5fc7cf297d53ee96b82f4a9ef05ac03c825b29ed53e63088bb114e22bac1da821f1a7953de12b82aca9eb03cc27854f38bc2286aa78c17102de47ba941c5e7181d271e34e86a50e3a18440258049009e271c2a684d713664a0c4d554ef84ae084255dc51d157530ee3d08c53187553b66868d070642333aa75cda91b7614c468154e9a9ba50a2a73cdc10306061c6738cad29cb040ca71c08123dd5386307861129bf01d40398674a9bb01bc07a80ef2319536e03781daa9b32ee43d88bb4a9af227c9188380a9ab115c2be52838bc24a0aa69c44b29a303e427b54cf8e821e7a9a4c7452691204e22088128fa31f442af4851886a17cc257840310a21392a66c6930d360b9aa65c42b079e1474203856110c2223aa64c1e9063152e61a594b9298f1b2431753ef82be4fbaa62c15f0a8210fc2b8481384a6204aa61c3d307f1530623384d28a87150c39154bf8ffa073aa5ec251046152ee0808159027952e60f0820ca96f03c48c154b5858241529dec505277952ce32792f10c9152c631b82590c5d29fe27084df14fd52be36383f10c6d52b636782b0a8e71ca4a39536ba6d61c8aa55c0f101f21292a54c76b0e45) (ReplayFast.packedGroup 6 0x3484648815704961d7c081811f00be05648f78ce9010e010c65880d3243220fc1b38353046234224dfc60f0c2a26fc56c8d0d1a1e0c7c18e8ccf1a0e5036ab8821095b31a74a0781d50f6e2afe1e087ae937f2afc4df94dd281926fe55f8be90d4e183c30a8211056203c4a8789be957f184430786711a1a2b6469049bf8c22183c338957715b2348467381db0a3a056c4df8abe95b3183c308875f2a152b5656c8ad4aaef183c66b8d790a3a272c55e49bf8ebe26fc2ae8d4d1a0a0d4c54c5573aae6336418e8cd0aae70c7c1908d28a8d3343c686871f0c1e1c446838343063a51a2a72c37b0d9a1c4432f879f0d4e0abca7295751a26343468d860f0c2219c469095730ebe125ca998b6707ca2efaabac16101de076aab9c6110c1e19c46868d1b1a16348468b86f70ebe2f32ab8c073040a0492a72c6cd0d4e197c155837b0e221c7c3078615068a0844037807303b634346878ccf29ca0c7c552539b9b0217fc6c2437b86f635fe308860f04be4e6c33b4c09830236046be8d851afe362c28e8c08aadf125c05253ad86e64eb41bc556d848a08fc69153a9a75207f2a9fc037006a34aa925c43708663662564c1df24952b1e307861115922b1432a8ac698d3058c9f5437b8d9a197c35389c106f5318e06d80e31949276e0c58cce9383059c0ed80f501de0aba1bdc6cd0e22197c3cf86a71382276c15582b104b60dec0b18378986b12741fd437b8e3e183c3098711069254fc1bd816b02ba2ae424e83f695731c742a4860f157230d466e8ce7199a336c6708cd10a62186c6348c650cb6318a61ac71d0a9206046c68d7f19e635f46c285310a3a30c66188c3495731c7438885490e3e0d246878ccf1a2a341c67494e51a3614c41918ab893b7270436687110cbe1e7c34e86a52a4a0ce44ed9569092e03cc27780a500fe135aab5c033006e336a4edd5250672197c4ed82972ad3555c91f556781d655961678306aaaf554c64d817f19b1554e0c09556a47f343c6678c7b831632424edd5250672095c4e0865f0c22185413b82310c22072c6908d171a2a3424685863b0dee2f120e5cd630c22552caac8045247e33746738cd50c7610a437b89db18f6072ca8e523f808a038c019814d2aa610dc0c08d510dee48faab0c01d00ba0292aa3c69d0d4a1334aa38ce498671c742a2869d0d4a13346678d171a2a346ca728c091a3d270636687110cbe1e7c3538c3313825584155956386725492ab0c6cd0cbe1c443cf8c331382058caafc25b06f1556e30d8bae9867013c35386110c2610f420f943105620abc01e825701f253dc6198078aab334ec0c08cd2a74b01fc06549c18c22184c4e093a508392706366865f0d4e184430a89c12a9346ac11849c1895a197caa4955b1381555e0c28c8c93832704aac954b2aae5576aa98ce6aaaf096c38f860f0c2a1c44aae8cd9030a555c646555d886e038c019814d02fe060464d8d3b01e208fc9ef87cf08de21d4272555baab2552c2fb8ce50302362aaacc25b0e3e183c30a87111a1e333c0c58c912aaf4e5c1a48372aa931b3432f86a7055e0aac12b9548aaab5534aa585ff03023612817d02f2a9610dc21a8dbc9ac755546b1823b1a995556124823f1a6d554e0c08d8c938301144e08d4c9393038c6708ce719aa554c0aa89c10dee209c4e487ceaaa7038c6738cd50dee0beaaa5cd810302337aaa4c039009e1a7435284d301ce01fc8f795492736552aaa8d54f1a36347c2f98d16aa9f553c6d685f51b65553e2ff85f71b75553667085ff19bd552e02786110c26107c0998078aa9305ac21f857498531fc4096408b895e00cc3088c291a1234dc0a6808aaa8f18446738cdf19aa334c37b8cdd185312bc31d8c28aa8b33742988cccaa871a444248384aa8301bc036837aaa7f01d403b837a98d71bdc6af4c698c1e18446308c6b0cc231a2604c4af0a5a3022a9ec15b2a7706e40e854dd80ca53725f4c1610249064e1c081930fee212a5f3c65317992f965f48be70caa2f92428c52d10a154e60818122aa6f194c5e355338c1e18445c58b850caa2e1aa85cad5159e2b663298ad8a8d3186c5674c51954a2ab41f28aa0938b1ac4a34465f873e1a9430786110d9a197c3ad8c512a162714a9989bf1a4254dc33b844d0896111c68d8d171a261e7468e84a108e214645f15537873e01cc092950b0d9a0e7c32f8c51138a54cc4df8d212a0653b4555553588521f2a4dfc75b0c1e184430a89bf29ba076c03a807302c2084433b91e3155554ce628865f2a63183c3088c76938b314430889c517615436221918c938b542c366839f138a197c3ad95311a423144307950caa63183c308825f0cee01d41bd55258c1e1854a774c77aa1a31dc3308c7aaa1b195432d8c78aa175494628865f0c1e18444bc897b175e2ec432a879d29cd53e659294f91771314632f875b0c1e1844a85950d0892314499e8676aa5f186c689552d8e3a1532a95c1470259545642b87f098a31e741cf950d0cbe4e2c62895151a4254a667381831b81549e023804319f15476070923eaa37169ca8cc59517015436628950b0cbe1d6c1cf860f0c2a547403a80770896110c1bd8211024a1e74a86951b0ebe5462a8fc0230241547632f875b0c1e1844a8e86710aba54546de551d98a20e7c32f951d2a3e5494a8d875f0eb60e7c3ce83732a31)))) (q (q (ReplayFast.packedGroup 6 0x35aa5fac6a715862fd415851479afa34ac1918cdaa05f1a9c561871f0e221dcca70811f068a2fd442843398246047c19c81650ef135ae3538ac317ea555a693c08723dd326e9c98d8c97eb5584a7148518d4e21425f8cbf116622bdc1d78a0e97e349b41d883b713e12fbe59283b115d52b66ab98d271aca0c8c66b408b8d3a1a942668d63038e353c6bc8d6d1ad635dc37b85f70115276e06a8cc293831094a188abc83971b34388865f022a1a9c38f81cb1386270456c834493871a9c56189c290a30ac4abe82ae83971b34388865f0d4e1e7c307861303960ac44288c351a2521460e58d070cbe1b3438886a71586045415582b101e22144690871f0c36276c5f7834906de4faa5f7cd0f17de0c8c08e8cce97df183c55649db9a42341c30d8d0f0e3e183c3888d0d06860c7455648519a0e00d4687875b0e3e183c30887110ee64abc3b894e104ba46746868343084a112c68d8d15063a090c68b8157008e138e1b58ab1155620fc27192188397197c08a875b0c1e184442882971a16276c6898037039634843b9950304b2343418d92010cea091c1b584250882112c41f8d151a2e011c07292188397276c6898851052e342c32f8d0f0d9a1c4408a86a715861e7c30786150ca22fbc686877917e2072c1088ccf00ee0c7ca188ab117e71bdc68b4bf18e3e1c4491f834497df10cc12480370c2254943ba902f06360ce468d917f199e147468480450102326c08d87e72432034407280a5092e345a4edc851052e342c30786110c260fe422384430876348468b8d1522fe1bdc68489c58c762f12428c65f1a1e1b3435382af192255f4428833913b5214636686a70cbe0abc1768c910e2204543d886a50e3a1c7c3078611068a48fc68d87790ca24abc2208447089634546898d17094a0f3c23980df10a2451c09385310a922fc45fa8bef17e61b4c4e29220a47f05949f552018e3e1c4481783451a1a05248a3d4e519d140be19c8775199e054468d4c458cb6311264dc0fd01fe47bc0258ce8959f196c5dd4acd889250ca565c8c711352b1e307861115962b3c32d8acc957b492c6d0842f1b692ae6ab692731a6927261919398937f55ac6c68d2919b235f469d8d812ada492c0a6861b008a077c071924c926b05540a68ce086f7039c03f80c68397183c30a940c822b197c35386cd06f604541588255055d045636686a70cbe0dec8d5823700e601bc03086130c1e1c443cf89bf07f2548408a81c71586184413b808127be263c8f7846f092e55ac0848575126a0954aa59559205e55540718045139205343e7887509ca12b420e81ca926b1c7430886131572151c20f437b8c26183c388865f137e0fe4a908115038e0dec38f8615126a012c027805f27d60d142ba8211157124d630786cd0e22197c1bd86a70e3e18541e8893500da03c455e49358d9a197c1bd83d10c26183c388879f137e0fe4a908115038e1a9c5618079028624d4040898f23de04240b683050a564f7c24b82972a7e1c7c3888343131e1d746b29573158d1d769ef8497131e06043ae8ce7086e337a563cd8d19b235f46798d81049610cc563804301c61efc0e49416926b050c366865f06f6184c3078711137e0fe4a9081150d4e2b0c38f86110c2a0ac4108831b068a040c0ac816523de01ec0438c87126a36346be8c9b1b0a32ec6798439049600dc06d875f0082066c3df92190fb620fc05a8367056a0d4c1178d3a926b06146568c9f194e322c21c824b1269321e6b2818519312b0e01e8039056126fea90811506f61b34388865f0f3e018c035807100ea01dc21289be957b0ac410893eb068926fe1e88277137e36346b2824b02a62af414b808127be263c69491ef093a125cab59573021235f46c08cf30c36038c02193a8957b4facaab49bf87a206043ae93eb2aa524d601b875f008203548e1475d8e3e183c3888277052e4f7c4c7834319a2127424b956b19ce335c66f8cdb04860c7430d815301c624d49d443d18d4e1c7c30786150e220abc155898f2af104563078611247e4cf4900837b0d9a1c4432f89bf0f3e4cf4353871f247e54b41a2957d056203c494b8d0d199e053ca768d070c26183ca858d13190e163430882771a42451ca34957b08661d7430d846f0b6e07f45658abd158655d418285750ffe045428b83d10a56057c3f5857f19d204bc44c834d268d55f63078615278d4cf630786cd0e22197c4df923f2a5a1c7c1bd83450d4e1854155933d042154b60b28574a47f183c36687110cbe0dec353871f0c2a01c403a80772a5a48fc15782ab014a0844011811f068948fe03b807500e2183c30a94212af64e5c9f5923eaaf71a9c9ef82b0aa5b26fc224843f089a109403b86130c1e1b34388865f2a160dec352871f0c2a11bc252952d068a0844a108d131a2a53b468383cf1a4255d613b91470c3607f4a2683e8a84301d4a10552d937e0c1421f94e52a59542e22283f8937f1b3432f87110f3e0dec4df950b0d4e1c7c30786152aea0ac4abb82552af30d1410855778c1e184c1fc807527d555d632f86cd0e221e7c4df95718c1e184c61a550b8d4e183c3098c35055d53960ac8101023d2b66aba8161237e0aba4dfc37b0d9a197ca728ad91a36344c38f860f0c2a1c4401b8431137e0c6c1a18345040a00f49cb950b01ea05840ed550b8c22183c33886151a1a) (ReplayFast.packedGroup 6 0xddc15786ad00ea122c1fa41f38ede204c842810d1f1a016411b8029005635446a993e9211214c40f986172b3208c482a823920764d7484183cf020a3c8c28e83eb10a621743f5840704324ffaaccd30506e507ce0868f8d046e00a40158d511aa6084481d823920aa08c431c81051e4607ccacc53e982d64fa20f9c3cf00b214c4203885f0fca21540f9476f902600a48c9876f06e5464e11b908f047e41548a1c23123921922409c2370052204c8c9908f048a40ec8a1873d0e7e08428a1c2370052464c847823f20aa08b4122903b2286568410682112b261b24136843b2b0e0abc050954cab43464c8478245207635446a981112a0556762f9908ca327450c409875b021a3e3402c8057046e0064014802b1aa2354c220876f0eee566c082908920aa3c8c11c903b26ba420c28e959d23260c6ca2987e91126569c2b0559d821a008c00f8019005200ac9d0841ea287204c3b99142ab371914118514390260dbc11b80190052354c8478245047e40ec82a9143041a0844ac98231045a1b24136959d2b0d204e11b88132b423c8c996959b1fb9569e0868f8d2b4b14bc84655a19aa2354c082559d855e122c323559bab3642240868f8d00ae014cad1959d0ff61facad055a38bea4232409c81306e556860868f8d01fa423429793e2ab3f08b482a559d839e05fcab08e24a4af495ca9548138e2635446a995030e8a40ec11c824520aa204c847559b846e05ac1bc5257a4ae073a1f3c059046e0f3c201840707ce18e426d86770896421a0f9c05900ae514c28e81f2ab33420cacbc44707f15656220841eab270834a638210ab2312740524bf582d61ddc2268570821b08dc5fa907902ba04341b8558b81de02925fac24b211e08dc014823d20aa08c432290850056090c81d8d511aa6516c5fa935d21060f3c18d863902023c8c02c805701fa562c844851d02361f8c42e84070a5a4232ac5c2432076092c8478d511aa608dc11e905528b62fd439f8627089a19ea086c15d021a423c080810b046e35446a9958b231d55d6aba8eacab1f03bc8c1410d821a35446a98245049640eca81907881930324756558d88de11cc0528e24ab170434014945b2a064fc2ac4c51d07ea420aac3c3d308760fd2ac2c4450ad9560e21484028fe721043f955818d32135aabfc1b1027d55ee03e957981a602daabac2db210155b6a2d813aaac335446a9819903365164756555b821204f2aacc07f01ce0292aaac2592339554e0409186a813011ca04554d8032007c03c554b83ca0c62aa4c017003a01e28ded1bd023d5476082811eaa070cec1968722a9f310a425784e4a9c701b4a5fc0710ae94fb602181450f7e1fac9f6812ea8d31dd4aa09296a873237c45f8640a82f04848ded1bd0209503624e83f4a5d7011c1e792eaa80319cc136937ca7cb097c33b53e3833e54aa9d4c3d32396106c9cdc6e90c954e5619b811c8107020c04286ac91231594448836aa72712cc0d180b6a6bb111c9f2533d896202da939c3cf0c761012936c1c125c5493614e8300a49712548a3520180fa11cc04d517781ce460a8bac03901de01e2260c4c1098e1ab28a3c44909f1361621383cf08060f9c42a885e9ad71bb43d74cd9878208b25f5c39f280116d61eb83fa89972fac2d9925f0b6a2f82264c4c909961ab2169c2c905a61ab264dc42500e2214ca1c846f01493026298812c97eb189c1a54ac59022089255dc165023d270603891749303009406341fb8472077c0fd485181c252fa3aec0f922ed197e22584f30cea11bc9ae44e3806e10c490c41cb88864f8a04ec7430e820842010c0210206027208ac2ab056203c4052409d8d9a197c0108023013a138c08a87110e3e072c3ba834489c71a9c307861510a2029403780f104220aaa0e5c1cb013a008436687110cbe04543d8879f0d3a1a9c308861509c64f7c03780f101ce03cc2dd823102de0b94aa783c729f1138e0e5865f2aad02760e586cd0e22197c3cf8981013a125caab409d8d9a197c388879f022a072c01089810f62138c3b987750eba54941b78257003e02740f786a715861a9425280a100f2113c1ff95550c1e18445c18bb9175e2ecc5d886d50e6a1ac4329874f0c7a26fe30f8933916222fa3aec6a70562127424b81c70c1e1d7464d914712664e5408c8d292736186c61e49338c1e5534aad8cd08ebb1c4438f83490c1e1d74673954d19a2336c30d8ac48ebb06044df44e38212007c3ad86a715861c7c30786110c2a1c441a28851093a028424b956b12660aac56c95490eba1dc4a7092af04ba467449a84252a4e138c66c89bf9afa36149cd8aba89c7060466b8cdf19a2090c271475d84ee1d744df4933aad61c7c38883450eb6183c30a8277052e08441a5950300ee01cc11b8779138215b4604814d17ea24cc5554c0999ce335c6698cdf19aa054c02286f72a392fd60c081191b1a35446c086f717112606081802086732ebc3298bb080431b34388865f022a1e7c5fa85b71ad6008408f94e106710086366865f0e221e7c08a81cb17ea16dc010809d893a555a010cd6b0d4e2b0c34e86a50e3e183c3889201055e125c04f91ef02ea018c0308049009a013c02f8981004213441a29547013a1dd460452019ad60a5caab502f9b7a17d46e14d6b8d4e0ac404f817a97eb072c366865f022a1c448178bf50672)) (q (ReplayFast.packedGroup 6 0x6a499e44e382123e340218059211e0cfc843843702d20ddc02b801f003210fc8ba80791c4a034407494471d5a1f6c03e908d035212cc05b43779e460514086433f88920dda08bc15b02ce4a8a064d3e32119029e0b4857480b3029c7918d511aa6032408b81090222043c7c6805909c642240b4833e89c701640158d511aa61474159d08307f218943914219889a204a08bc1170066015c07e8023005635446a98fdd02fe060c712908b0212044408783eb1f1a010c02c9561023642243b6940d21060864843842f24321fc4427952a843303cc24b93cb230d046e28e9589093a420a064c0a720763c8c01180c902123e3410c8fdd02fe060c712908b0222043c159908907d6046c21a8431210e420c24793c882370514021803300ae03f490c87e7111e046c18d832120f2568c2b2875b06e50fae06880e327be125c84342b39fba05140198057004600ac6a88d530eda503484182b3210a0fac98f80a487d7109c237849725d6038c84342b39aa2354c3b6814501fa15d4313816b0fda41e43f283210235086679180c902123e34053903b1aa2354c088810f043255341599089067f1db42ba42b381ee421c0688145008600cc02b80fd086a48643f3811b06360c84a1f907884333c8c05380c902123e3410c8e25031a422c0a28043207600cc02b80fd005201b40b48167211241e4190811b0fce201415981f72732004c82a833f2b36421219fc42b06750ace02b80952432138c21a908303e6421a154c2a90d360aca10cc1452076015c07e8023003e00a48ba80ef2306059c8c3827720f209b4190811b0fce20149cc959e8193043402cc44d211205442239083088242141e7844b210e109403880fd004614c402c885d0fd6560c60484ad09620322053c0a7021b04247c64107889a15d2053cf23020e421419f9083021a10c4844842f210e11041bb8fdd0432008c0148d511aa605fc71280a707d612fc26186ad05220444087820d26ca083a1f5c44109ed0866217908701e608621bbc16901ee5532086c107210a0cfc84184411e460514021803300ae007c014810d07d601b406887bf0f9e1fac3ec83770ae23f748ba80f701d238948438ead240209dc106820f062e46da1bbc023003e00640148d511aa61ddc5fa92a52a060dda1f5c145008600cc02b8019233a189c3f883eb2431189e0b48fdd02d615c607e908d024e067c9f1812b0a5646e495143eb82d23f7422080e301aa421c75683e7898a13da086d089021a189c0878d511aa60444391410d820e421419f908308823c8c0a28043024e00cc02b80fd0052084418d831728a61f8c3f387eb243204348d9864525465694097410d803203448ce8029042211040158d511aa6059c7ee80e301aa421c7569503098a142c20d41079e4600ac1f3810721120434058c531028a010c019805701fa008c01483cf0a3a0ceca29831b0422185c1f5885310aa21743f580b10f950cee298804300ae03f401187e30fce21743f592190163100c60480d1095a02c4064c1990191041e1f381071e460514021803300ae00a46a88d53089a0cfc84183cf0fd21efc2b8885d04220c5c19d91b3068a18e439f8407109f14ac18247e9824e007c00c802901a201e40b5816920f24a8c7ee8351045a0354aba45718c2e0f3c0a28043024e00cc02b80290f7e016c42e884f07d211bc3f485710462215c9514571889a18e433484070a5615c23f4c44d024e01b40b5907925460d44118822d210218e416d84051d5a12b425884f3210d0f9e213833f2105041e79181450066041c844833f21060f9c32fc53721190f9e1e7844d0086015c07e801f003204bc1b187ed0fe218e442a88612432100c06884ad00f205a47ee80e30cbe421a1b1c12f06bf50ec203433b862e008c00f801900522fd419d92a6867f00ac9ae4107805200ac083810da6ba420a083d3ff0fda1f940a2836328a6185c18d821080b3051402180570046112c22390872106511c64d8e2480af00a411b8059021a3e3408390790486092c81d908f00ae11042268447210a4224841833f1e460f9c18d835f0422185c1b1433f820e41e4125908f048640ec6a88d53067d015e08390790496423c121903b1aa2354c19f810720f208f482a82370052015c11843638a3a0f3c9ff951507d5015e015810720f2090c81d824b211e4d748418f23047a41540868f8d00ae18e432290850fd242241f3853106c6532a3f4c10720f2090c81d824b211e00a411b87e9042219a4182810720f2092c8478243207600a411b93f10046007c00c8d511aa64a949fa481382d245d23f4c02b020e41e4121903b0496423c9ae90831e4608f482a810d1f1a0c6c18b834523661c4c39f8645210a0f9c844854d06091dbe148848d014907ce24784f8820f04347c682370056204c84281f306360c5c3b781071e461fa41a4935d21060f9c844816b10af1ddc1bc43e7879e016402b83e728a6147430b87e710ae0faa3f4c1071e461dbc0f983170636204c842810d1f1a08dc015833b0e8a565c84183e7211205ac8c7410783e60c5c6a88d53020e0cf439143e78a62016402b94530a3a1f8c3f387e910ba215c449855f0ac21d6c1f3476f902600a48c9421982fe38920f9c813046e00a40158d511aa61dbc0f9908f048a08fc81d9055041a0844ac98231045a4724364930504da) (q (ReplayFast.packedGroup 6 0x109410c8cf319ea18b42428fa708723eb410c83d303963ea42128cf519e6530c312818728c23de2242c10307a6013c01f816507ea530c2b68121090a124429e87450c621c8c6a9831518721ab282ac0f709f13e3610c8c711bea561c247818d1f51354e32184c3083931c610c808105ab03cc16a421987a610947d284351f4e10dc7d693d319ea33cc10c8c711dd5086621294c31aa63e9421a8fa7086e3eb40278f8d1ef205a49fe82189f1b10941e98d53281a060c7d44d539f4a37d421a8fa7084a10dc7d68d5317ea3de26a9c771014d31c60b2951c98830c54017462d87a618b47d2843726ba3eb2316cc411bea0f4c027803f084a33d46798c712b0e123c7d494c326ba18b47d684391f4e3e3497b853d0e46079482a8d53005d41566798cf51f5a10e47d3853d0e463ea46fa8425011a505482a94d1055d41560f2820d0666326a7c6c3d3084a530c3169587091e3ea46208df5009e00fc67a8cf3098646940f18c3919ea33cc6a9c105193706347754c71892218ac1fb4c4187a610941fa935d09263eb421b8fa498730234017424d83c209325fac17f030e3bac7d4923f1f4e10c421584351f423e8c7d283d30395224e35f84550b3a11e242ec15b24a1215e188835b10660dfa429c315062e481a044c2d301d60222427c5af2631204e22984788fd3479437f47e78c26184438e85450fcb10f420e42e98fb61fac05b800b02550b8617486a305c11f8e36294ce8fa3242c8a4933889131224250476fa63a129a3b6c6b128d5197e07786458102460a313ce53031a3d422b0cc390b6631c2271c26918b1126e770912b0962449a244c6cf2306128a243d13b23d90fae2ca85a10b3631021bbd219111e158a19fc4cf2396561c8d886e909a504361fa958707aa133202bc057021907ce31d8aee80b30d9c3f9812a80af016403b80570a5607cc844833b80e615b2159c41b2736107a148c11127e907cead2805780ae3f7402c811b80e6536a064c6c70c6102c614886ac80af010c02b80fd0056051c088810f02063c8c019811b210e038c05892190fe2032208dc1030cbd045e21f80788163109421b908f1aa2354c21782b280b3040c0848f8d00860164847833f211210e41bb8f230066015c01483eb210a14c408d8fdd0162420c08b80d101de03a407b94090f7e389475690870fbe217425893d508120ad431d959e81630cfc8448059211e10e41bb8f2300660f3c058833b2076514c18d832120f2059c1b841179e46008c08b908708860b54712818d03e6422a16ac4930149045e0218059211e0cfc844843906ee3c8c01980570046138c03a81171c4a5644845851b090e17e40d9876d0fa1045e02c908f067e42240b390790ebe01d4021843906ee3c8c019805701fa00a40158d511aa6037c0c694472432422c3f5888f025e158408b83512b12472411690810912126c16a86ac89c7010c21c80570046138c28d908b2b223894a2387eb11ee06640e8411ba11e422421c802302fe060c322811b1c4a422c22780712b210fae7c68059211e0cfc844843906ee3c8c02b83eb087a10ec84390830a3a5694271c043006635446a9908d0be6157c3e8888b01be03643f5862687d70cfc011801f003200a49d084e2823700cc02b8023005605fc0c186451c4a422c84383eb023617fc3e8448780860164847833f211210e41bb8f230066015c07e8023003e00a46a88d530a360634712945922ea03bc75681672306029483c875f0ac2222c44787eb243204bc06c8117210e472411684872839138e7c6876f09c642340cc833f21120ddc07e801f003214bc0cf81a9035604bc7ee8ead210203a497182db022e01e23b7c02b0836010c02c908f067e422421c83771e4600cc02b8023003e00643f887f52432224c0688079211a14bc3b790870c8a13147ee8ead02ce034c83c8e250ebe02942b084970a36422a3b7c43901c617cc7ee856302ce1d7c83c476d81b23ab2271cf8d067e42241bb80fd2b4a04b219fc37700b2423c791803300ae03f4014802b1aa2354c19f8fdd09c6421421f876d210e038c21b810902fe3e3471280432ac21efc3ed87eb025a14ac20d841f095a1ba4325822d056a02ec75680c528b11db619f8fdd0cbf3c8c011864489c7008c791833f1fba138c843864582fe060c712908b0ae303ccab744e389c635446a985711f1a04dc18286178ed2516a2b8c199008e0164847842d1e4600cc1bb8057067e3f7407187bf0fd6197c47b44e39e460cfc7ee802b09c601d40368571210605fc0c18e25281a422a2b8cf230066011c02c908f085a015c1bb80e30f962154011857089c73c8c019804700b2423c216805706ee0cfc7ee80e30f96215401184e32a9a11148418571879e56341f4804700ae0164847842d06ee3c8c01980e30f7e217401180291aa2354c30b861b2076083c0bf81831c4a422ca2c876f1d5a12c48e4927320a9138e038810d021e0444791833f1fba0164847842d01c6138c09383ff005235446a9857122864a8a2b8d18f2a060dc2271c03300ae03f49f6433fa11a138c84281091f1a010c02c908f067e421c21b816906ee3c8c01980571aa2354c29b84af0ae2111484183cf0806217443387bf288e1fd406c86279c4a23dc756819928b115c625785370086015c00f801922ea01e471280d101d2511c0038ead0fb6) (ReplayFast.packedGroup 6 0x1b1c3174527806600dc29347638cb61d243b146338d8e18caaf9c60d2be5585e0828122a4f700ac016927aac2b13744095613852205cab08c4672425220e08985248fab148444187d4ac1f183436e8690ac1b141c391519b8e56466ab05c57f0d1e0e0aaf3c72b2bcd582637884670d59581e1f293d4ac0b0fe42514ffb9ff605fc79f56038de213328cdc74b23355806148817aabff01d4039867aabfb137437c55fb8dae198435883e509ba4f54a3a86f8abf35784afbc8470afe1a2c47055f5841657540138114a997192ca65864eabe71d5447055f1824e1532916c6fb245a18faaf7d587296557b642495eb9042231c16195e98df64d1610b9344abcf18343a4952a8f7b201c3de5453862a514aaf2c6e70c95578e2a98524abc31e0444c889f11c248c43468386abbf11141fa55b78b2e56da74fd0351d3e06a47c2545384de514aaeec3d72ba9576e01e80390551576610b864aaba750f4ae98630abaf009c0158172abab4c8c9a495d3888e0fd2602c6b50d6230123fbc45d094d05f6015817c832f1fdc0cb55d181321b0c14255cf8966426a723cf451c8e05fc80055cd9efe06a474c55cb9d223de40d49002ab93062c0c69000ab8f3a6c7c081a920615716ae18fab1cff068c73f55c3833e066c76655c1840a0d02adfd5bb031656f67738f090352399aaddce131b8e06a46f852178dae485aab7c21f2add454e3a29152ab6f13fcadb55b9830206146f755b788aa15faadac083014956ce0c081851bb956c607880aaab5f1a4c35084a0ab5b1b6437d55758cd2192a8a9c6c70c5e454c318547da8fa18baa6dd4db2aea0fd2ad5c05b10f21392ad4c73d0cd24d44946c6310c6a10ec1e986c707e93946728928d0306061c6f055a78ca207bc31855a5809e105c017522d842e48b2ad1c0f30c8956868da82e305d60954a6e559f89b2128a442c88511a1566e12e8308a89b51342c55599852205d2ac6c04b00920712a58d5870c5e1104a58558981f20c221eec3dd0a21560e8dd925d0a9952c6a5886790c5d55d6a6d8077088e0834318556f8e921b4c32d863f25ce1d8aab0c6b70509550e25184a7007e47d2a95c77f09fe237aa8ac63106ea18daa6ec0eb0611454e1019152a9b718dca58820ca99f4f2425252138de2484a977d27f0a0a1764977890aa997110433d531184de4c42a61c6510df5524e05f84ce8277040409d461f8d721cbc30f547f88da00baa39c50d08d6162aa35d3ad0685519e017804f27cd514e0ff81eca89b1c743565287843e4a1ca0654478f02550aa1fc655251146662ef87a90f4e1a24343870723314f1e36794ad278e0abaa1cc02504de0452a16c099072e385a8a6c081015126fe3588653137e503240cc39904ca0bbc8a6929d10322412980d30123b920de3ab821f106e50329b7d467245e4dbaa06c65325115026187838d070131163308c44a7fb0d843a6876293871a544e153f78c1a50e2448c15711214fd6079942ca78b18449e253178d524c5a982c6b326094bae35992eaa6af1b1c9ab4059829201629b5c61126d50f4634a83d0a7e310f427b52e98eaa4ba29edc60f27b54f5e22093d6a78305549e0453b8eb214ea954c04f25514d4e3a99352a5471d1495153ed80da4faa427c731109d04ce0338132a69704049a553e98dc251fa9c7c6c7271d206e36c881aa67b0c4499e53e78dce52ca958c6d5256146c621591b090bb012c42e539381b24e4a9d4c43b275130260a58c08939308e44e44223847e088a19ec0f1067933d612c8cf49aa711046a9539984724e629eec69529b94f563589472a2d71b748b553d381a64f529cbc255272d4ede06c93b6a76b03949da51798bce45e247bc14511ed23763c088dc917b096c45e517780fe45da9e5c16127d54f2621d94c2a74b039c9d2539b888a4632991c74526454bde21d92f6a38f07848e351c1887647028dac03d23694d9637880c505d54d4e1d8949323a54cf613383b106fd4c6633487b6a62f0a44047817ca60b4c5c9584c41862e3102975d30125614a9e0bf8f2ea547082c991849d295949ce91889050f1d494691d83848cfb19f434193cea403118490e489d84b6227219ec255052e0c220b1c163024a0cf4a8e40c987ea03241fc51b781e602aa1f6c4330c3602948c1846f04ee0fb4a26908ea3671bc497151b18a5a12bc20151938086052c3e75143841a4d4c107512780ee01c4184508f847e186c0ef81f8a1071cf43184fad801e02e27d0c4b3035202ea7c6c69909a5134637884d099eb18a41084c3981e219125fac6a30d56135a0e5c1cb1f4210c47d3842f1f4a30e40b281691dd63de45fa81831bea31c47d44c399872072c7d0843127ee3e9a64dc0f703b531c6079849727bd30e60e58fa108663eb421887711f4d18b634986a3055518960f582748397072c7d1842d1f5a10ac7d384250c4a18a412c8c388c4b072c7d1842d1f5a10a47d2842b1f4e109431294410ee24c7a312c1cb1f4610b47d6842b1f4e1094312862d00e630e63b8867a8c5b072c7d1842d1f5a10ac9f38fa68c4b072c7d184291f4a123c7d484931bea10b47d6842b1f4e1094312862d0e42044464d8165024215d43bb83428ebb03dc94b462d83963e8c2168fad08563e9c2a693dc892303b4065448584ba1d720e5cc711bea3e340e58eea8433023c04686ac8397))))) (q (q (q (ReplayFast.packedGroup 6 0x33f650183110f021d34395875b060a2e4c27e8553025223849058cfc814b476c59283110f021d3416283ab0e5645141e08a71014a57e45d040a5a3b60b148a283c114e257845d98785164a0c443c083ab0eb65ae4b238b5f0f2a1e648cd8baf0c1e558451f968f2bea4c8c052826f2b0e4f9aab0c26907220264177837f0f9255828cdd5e117661b6459282690f021d3449993d52bf6466c5d8854f16e62e4c20c949ca28b2c943a682c507561cac50191452bef2e8427f859b2bed451659282c5078657848ed8bb30f5a1e1418887810eb65ae4b238b5f0f2a1e64b038baf0c1e451413695f52d1f2aac1b9961706c204641c68f2ea28b2c9418891db0f0a578416287ad17660f0cb5c8b5f2c0e2ebc3c096470f321e541d58a3f0722099c1c08849108e205c41788b7228a0c9c0f78aab2bae574ab03c2c5075657ecb038b731166119c8b693632d220e1ab23d6b90fc62d7c5d7860b0cc257ecb23968eabc32edc59282c507561cac1ca967f11f245b499c53018cfa4c028e9c8f90d1245b48e9481b8cb6087c40d55078b365784a8356bd8f0e5af4b6656cf84d21e4aad3c6f126c5145628a88e0864f1cac1b0811927fa569c19356cd8c225832b65c20b2646127415455f989fe166cafc88dcad930d84192c119071a0c92b4cc3110e9a1cac27e88e1108e2372a1fc7870c22583410c831702e524cea1f8933259d57de188877f2d32541eafb95068283042c0a0479386fe48bc3c953d58e560f949ea55d98dce5762b63c31127455b1609a8574abc71cacaf156c18d265b02b61c6b30f155b06a0f84a9088613dab5fd1f709fe15fc345952aa683182c9a09314a3a304647b64c2588260f7a1bac6d50dc23092052d3492bea5754991820b04e20fbc1ba91d100de029297cc62f2b0e4be2b5ed6a72d770c5420b916ead7311842db93cf0e26162ab5bd3232baa4d241058375004e01bc12e80a4ad6b0e4499e56b384ce4d4ab58c21f108e20d41ab56af805205ca983c4530df24c1c25c56ad80de02f496d529d8a0e4a72b50c60d2d415aa648088ff118622dcb5456aba8b60502b54c763069e586ab53c5070a9a15143248135020d5a962d99304ad4721341c356a18cb6591ab4fc8dd24aa4a228a7c5b3072a453a982c6d5260959ee13488c8aa0f541c1c35239a4724d3c486868511c1145639586610a294e8e13383932746523e917837ea7ab1984a4793d4a93711842db921ca59f1cac967529d8832526ca08854c858b0b148edc75b0f6d0b165758b25062220a45d882c5253a2e4c55f91db14e22e845d9821f2bce59ea94ec8291762183457583110f02591c32d8bb2a3b720a45d8969b15d61cacb1287af14e21a4c35186a117660eb410f956f243a196c94e881b06c216dc3ce8baf147e57d455542c594062c9457583af10522ec45d986d30cb635acb128b7314e209a4059821f2512476c162569d843e586ab4dc75b0f715a661d783112bc149fe47784f524fd5a5e3789650ad2b08640bd534f8efe1e8c486934f1215591e39584fd2c8d466e33086b10c16466c47888b9118e1a44b0393d50df211445af83e109b21b2c2db84a0a53b35ac3d78b730d4257ec90e85b716bd205635882ef26ea205494e563d89fa58f2b33c0812b154f3e3659666a49f1d2c927530b876a1b8c13493cea2af0edc8ab85e526155a4e10c8172aa030edca8091dca49f1cac27e85530fa6493ab48c267147d5a3e5b991511725494e29292530af15a3606286f124261aac173568b8f5e1a8490e567383463b0a464c6e508a62322966c3932ce64b32b44c0c503895a1e35182aeacff16ccb3f568591fe21fc292547fa8e651fc2c546db8db61902b41d2950ae948961c982670d824892b40c269070959fe1ca878eacfb1d2c2a984fd111222dc29c930723354e8e1c993a2a4e70e3c939567b917e586a95bc5af256d59e63ce90b4814b029415456778d5611ac2368ac3005d59d63c3921d0d4a11b4b095673a45e23b2b38c32f0e4559be2e09150acdb141c0df85468277056409d566b88321ba4a59566981de50a2b33c5b70f3d4d3e47091f7269d599648691eca9e71b8c8ee5283a5061794a795283a5062882b31c71506161e7c1c4837eacc313d492d565f815a0b12b2ec1c5010e032a939d27311f9026e03e80d30135596e2228574acb30864b09540580e25012b2bc7850dde4682b2ac58f0b8a4af494d5653878235aab28c2192c01593ead294b2a97f4a5c0b494beac9b163c95e9360a2cf137c2e291672535592e0b481d8a537163c94d56498dce1922b23c74b2772466a9b1c6cd00424d8a877d0ef0f3a44a2b22c44507f923364668812ac87231c45652bb8b46157439596070cc24aec45c870711e21d82b20c03f007a18da95dc72b07ca4aecb03531fa28e112498f529b8b8a4a6aa3ec65128f92afe3778abeabc713f4af1563f88c2129ab1ec553233658aeb158520ac7709f47e3514f86221cc48a7563988720ddab1bcc410e45453e27e914eac6b153c1ae8778ac671b1c25243e98c360fa2b18c59926c158be3898778ac5b1bc4269562b8ca20f8431756298e2a1de2b13c4530d21589637787aea29f1d648a745158ec214549ea560ba2da484427f960aac470134027864eac431aac156561f8442203e40787f0ac3b087c471561b8da6196c3a4863eac33) (ReplayFast.packedGroup 6 0x15746db8d6f06c22ad4556879d0a0658ac5588d83155221b445596610b6e2a8229dc515002a1d343ad8311014a0c142bf87b90aba36dc342868b0cfe476c3a687430f321e746c1853b2c5621b444c88d511ce221ca3e839111e64d24afa94792d9523ce51a85b71479221e5d385b7072257d4522453b8aba36dc3ce8d830d1619fc306860b177a2eec443887f1112578c29d8181140a20a40da8d18910f21b444c88ab11ce59845d185b716c115fe2ae8db70d1619fc3058b9d172a1e74b1585031732360c43688ab172259842db8b5a8a2b1e043a683110e56237c475863f0eca0d84052857f0a2a2ad22bfc7810e9a0c4439588df110e23cc052853b0afe1f4c43d863f0a420f8447587610ca2476c3ad83110f021ee43a192cb177a2814b508bbb10520f04b4c8a728aff1e043a683110e56237c47591db11c2226431f87610caa4ee447980a5126615fc28a49338f021d34188872b11be221c29d8bc9141a20a41e0969914f515fe32a86510f0a1e045e796ed178a1b2c2bf86110dce192c5d384610b6e1ebc3568beb235923ce188872b0f021d343e9887b105618fc29083e111be23ac3b08651002a2e74b23874325962e549dc8b988c7f15748cd45158e561d34188878111be23ac28a96e88aff170c9b0453b8b9e14ea28ac7410d8a157439588df2dcd140e36287810afd14062d28b68802b145400a4283a43a454495040938f125a6a00ad69b05061d343ad949b014a1574416801515422ac427086b527aa528c5568aaf0e821b1497c91630ca252245514015a3b602942ae828329361d34499801501261b9c4149623078618e43a1852b0eb606644ad96bd27aa25fc135c6c52c81024e2ae874d0eb609ac27086b527aa528c5dd8a75130e024c521839f2d6d09ae53392e716c5005614191db12661d0c052949b2c4a1bbc55f83ab2cea1e64a1f8014843b01a401e803b00ce0de41a040158aba0a0c8ed85070a561d343ad801509c21ad49ea94a32df22eea00ac55d0e561d34188878113f225544ac8b6303921834369865b248623c447588f31186452446f87c70c7e18f41c385030a02181c10e842904d6005426f943492671d0c052949b0a0e1d34b7d8a7712660f0cb3a88290f324b3a499c98d13221d0c3ad96f729362d944c689910e86141c3c3875b178a24cc5de860f0d8a52c4391949d0a9a0c5c18a815f28fe161cb41916eadf71d0ca4d85070dde2afcb3a8799287e4b3e5b2875b178a4b3c5de96f98c1e52c4b79486b90d61802b7bc6e72d79204e1f28812a8e324044378812a59f195496794712485458e3749162ad531cac188967f2d524bd2a44d48924855b760629170919b114c466481389b6204ab5fc661292e5226a4496f4a9471b4c32d94a2aa0f046479b5301a45e49e2141c2830a2b169c8cd428382ee0a0c5d380a50aba20b4554897523b61d343ad83110f022afc53783ad04d21ee43de885b116e14549218ba30ca2024c9a496dc8f7b211c1c34283814a476c3a6872b0b1e0c44a8383ab075a5afc47592432c4a29dc32d882914e9086e18883af0701024e1c886b704ce1574416874d075a49e41778849108e205c410962b050a0a0c47185030a02024c10d87bc905b1cac3a68361260220b43b256f58dae137c37c552b8da61be22bfc4ff2c5622642bf87410d1654aa973c74d0cb65a749739242ade71e14391854d2376057cb78d45b027158ae36287410aba1cac43f88b72c555bbe1f08651258954ae2ae84ff0e5654acb7354a3a946490ab76c72b0faa19845b256eb94ae0bbc51356e98e9a1d941b08ab1292e2ab293cc31124f15b9e3e988eb10f658aeb159242a773182c9dc9496adcb09a41bf52178d6a485ab71cbb30b8e2e9ab70cb710b8e2dca8b1d16325395b7e935878aadbb541c51e56db8f421edaafac75b04164c8cafa96b72872561c351826d29655b66137822cadaf0f4c1fb4581a29247dc2c056d5817e03eab69c4df0dfd5b4627086b50dfd46863c386110dd646823dec0350f7a07ea9b8d55909a516069b88580ac4f1afcb1356c98d4212a2a3ec4e128fa1be29fec72d27f95aee0ff9438a4730c443c0858f0b8e13fc91c54978e52525ab30c4e10c0e061423f4bdb89be13845ed55a78f06569aa83c7810e5613fca8355fbabf61774b304a2b87220e3451556a78de25aea9b3c6f126cd46662ab8600a2c71064b534897912e452c8cc4913a462244c42591f90a0a17643d586870b011b0e04c86c322c55aee06282e4ad232e0c2e38b80ad1f1e848ed495b93f22d6c4ad89572d7a2d8a89fc5d1227d591e9808aa6ac7b10642a656078ba2137c30055e984ce57a2afdc6e10bba1eaaafcc6e10bc21eaa980c72b06225b228e9c311076219f43c691d3260157de13682e4abd31b549a94195832a212aaf0c6eb0c950a66aeb841c85130a2414c86ac8fab182c1f287d489c71b8c27155618a0e1e1cb6696bb0a89466e0528aeaa28b1cacb1e4cfd872a4accb3f43278b664ad2162c5c10b150296af091db164a0c443c0874d058a0eac3d68bb3014a0e243cd879719fa0f0453882690db20dfc42488471172208446188c7105e22dcb4e8bb10a2a2ebc1938aab073e28fc35b82ef2bd2238a28ac8b70e56182c28a4cfdabc202943cb879d07122c94188874d058a0eac3958a030702211c67e96752bed)) (q (ReplayFast.packedGroup 6 0x5d26038806f0ce94e661b3880527315bf630886132df95d1e30786111786194c5e5574594fa0bbc52557438b862eb2ba0c60f0c2a0a54b9fc255041d2fce6908bf31a155cf6699861b1b395cee352860f0d2a184c2219739894e0fea066c4ad0199349e0848d26ae6f538cb9ac44909ed310e6218bb4902b099440a57338896241a621d19b1885491e2249246ae63466c5da51cda39a4f0aa8cc59b2a322e0a2cdc5a70b362e82b97ca6f05de28f27c6c6931f1951f62d3947cae5b111c08655818d265602899d12320ee1ec431d867922655cae28391ea8bb3119c2ec57298dda117426b572788a64fa23a3c6e10e8d5c963739622ae4710fc22484ccae43484cb8d96dcae3f51cc8b756ed95ea0eb453d5555807a55529f7c43f27de1504015841aa3d7012c027854c8db71d3c10f92090776243c48688c3106a47ac36d5679acf2432a98dc73d263555d6aba86c90cd20934841531b8cd2024a94ec5f3201125a63ce87b892cb25944b48078822f013c08b4fad8d9a1e7a0cac391013206547d6468d8b461a32872c4ad0b96136c277912a8ff3141c23396ed253906be3fc81ae9f5b0e4498d4d4ba1ca3d1428e90f6880b016c3e788670fbe3eb420249138c2a08d46a542c38dbe0b0a380c6e30e011eae0bf8e3e8bb31bb426b45818bb214144898581070e242c34487aaae3b1174b1652b98ca64ae2b8dc43d083d58de3a885e50f551b763aa86dc88db1cfc3c386a508da58da33fc7570cfd597eb2f84d6ae3311a406184d6a79b23e43c85215a42a0e12466d231120a1e42241c269119911ee241868108f5241e308860f0ced1c0648387010e0a4f32380d1dd0e02241a958c3b12561522e359878ca4eb1d4ca4542c3875a49e410f927505855c5e12c820ea3af020c05146dd8dba475ab8ac46b07bd5c4e040802eac1b1e1cb0651d18b364742b88c0870389544e2769512983f314c60f570f802a27c2b41c73f0686058c1a451b5a36a193cb41864aa21317dc884570d88c21442049c6e701265922b05d0890f3a42b2049c0930c954d162cc83952c15238e36c86b30f16240441082ef11c64d148f350e39e86147c871570b965200545775709802a2c72af8c60b2be15c1e8d58232ae0b198432a8bc4ae075c0c5785701ae022c82b81c01516555c0600a8ae6adff011411c48ed872623b4b3dd22f250957f6305967b11a257f28ecc74b23b157f636b95fcadfb110420e52b98d7623cc2d192b8acf71e04b3d56fb83c609d2935d26b11e50c9e1d98326adf3005457056f78ca20ffcb2456ed8dd21064b1e81bd09ad39067fd8e40adcf0ed4b7356e98b324c52427c3e512b24bec427526ba4d62562b73c3bb15b559861dd9304abfb1984afe44f5a53613d4b3056cda53a27eab5ec41309994e1e36784a0a57322ec40951d38aa24e1a466c3b307051ea61c991d28e131ea43d386890e11224e1f288cc8a434c5447f887f120221bc27f83e52572224c2f98520ad6f21f445455f187ca1aec2d195f0a6db243c9b655f189b62332402c805107d47ae1ad83ff2be1473e35885af07ca47ac4ac48d98d62163c1f2845511b213848e752398ea648e2afdc7532bf55ac636a87a8a2bb137ca3288fb22b947ae8f59614ad53170431156a186224d1ab4dc6532a5552ce20a94b2ad331d4c8e956838882096433d47438d66519239fc73f0e861ee2a65c24d040a532ab3fc4130a99598637085dd0f45591e5c48b850cc22e2a27dc4fb171a16845c044fb8b6613ea440c4db08a62202b15c4e122d1582637684ccabf3021c96055f5899a578e21f841eab93021c0b9559984325662a74c0f5061148362f3920ca5df1b5497754d588ce5b72938c4db0b9649c2a44c5cd0ea2232a3a3c7470f4551f694d811909fe53a2a3cd6ad09f151561398bbaa87f05a403c843f0892133aa15c50b02f52b26012802902f52036062846722de104c8b8423984722b223f7c7ef101a50aaa1ac07d01694f5614d8c38a6eb1c8c148858502f54d8e222803f009203ac44e52f981e20c22967ce03031a3bea965c5c30b3623ac8fb9360a56f087c5e5528f8be642d292ac0991495175e28285d724b5478630f926b262902160549177236e021426951638b2a1714a6a4fa1ad1e00545c74db788aa1a4244bc3b7112d3466398967e87d310cc1f44c0582fe57225ddc7872c11290e06c8fa08267017c09949878ea257e24adc7872d991b6e3a786da92b31cc495b49338f064d8a479c73523c1239e3598c04910f1af49ba482d808a515226ac35d09a91ef603784f88e1701bc33d468d8d76204a345d28f20623c240c68e128d0b49e492a969c8cff0c44b5892788aff0eb44f544f1889213c229dc899113e2384918868d0709029613794ac802b00542d380a489f7166c5d54093849a4a3200ac4fb012613f48ed80150e5659fc1ca88f922da49e410d8a6d13fe0f044148b97173213ec1ca86b32d5113ee27d80a50aba005404984fd105a2a9a281c1e7046913ee052855d002a024c27e84ff0e1613ec8ed874d06222e745c887431732140c2db879916b6138435a93d529462e545cb92f90ca2490c47888b7118e1be4b7a868916de1ef428ac3ab1ad5140e5cc831117d628ec13383910d6e162c228846716de1b5ca234093812600543a6875b06221454305867f0d1614ec1b980a5060a) (q (ReplayFast.packedGroup 6 0x46146d088391aa21f2c06880e101ae344c65e81b703b135460a697651a25089e1d5869d044e1ebc1c54d3d9a761f2a113c25b0756057469f8045101600cc308913d19e63684bbf823f1b3605443e580d11a7a36641838d511b2e18ec11383b11651354635386110c2610f4aa6841d26ca04e269ec0e301be03646898c9f197a06dc8c44d3b847e35fc6d04d378a561844309852f0a6e366caf18d968443088465e8ad181d62ab6167926c900b460468942218352367a0e8c045047e1f2a080c7730ce1001600280f502020d4c67b815b100a0742080c2212a4636843af8100900b06e40db8d8f17ce32f2110c22106ba1c4457994a50ef11cde1b3880503ed088607a8005056a09741834101a94a366a002c0051b420404307861102432bb4577865315e104061108353069e33dc5688d8e800b088438e860f0c2219c412e95230ee219d4a70974b1b36112c2208157000a0d4c67b81010a8a04f2002cd9906ba1c7c30786150e22048418d800501be036464f8cbd272e34c41a1422186ba2024110835319ee33cc39b480f81aa036c65e8c9f03860b3c03f80d1018d1cde4078d1306ba2024110834f1b1e336c69583210e3e1c441a3814f2ad608f4022860f0c22295c5568aaf059e32f406a9219047220fc13b836b0e6e19546d04cf38c1e18442128839255e368241cc4252f0210b4baa8d96901f0d744048221069e363c1a98cf701ea54f2404c71f0e225d041a2957c8443336c0a7823d1a56077c1908221101220e41b24121847a55f469581df0442202441c880f1a2604846798cdb029e0d92679c7c32afa34ac4078d13024208f40ef8221101220e467b814906c90486190812102c2336a407cd9901c6054c69581df2a7e08f4022860f0c22088440487bf084a4abc55e4121863655f4695832119b6077c07a81d10f8604840cc8cf701fa0d4c0a48cf3101e04aa002cd99047a01141b38839107e2024110800503be48646958abd085200f412a919d1b2d34d60dd92349a6701fca5b4d3180fe028a03ec07d0c22184c9c995791b3212b425b87e51b2d34a69548d9699e708f41a98220990b0bac65d82e694c70ec45304a5d97ce1844309841d1b2e12dc52e83b114c52f9e3088615056a0b0411a8d3e926f03540708cb68d7b19545f3461f8df64794a45438b87161ed2289c35519e10e2e598838b0c3e2bdc1d680210756321434e86a70e3e183c308871117962f0c53e8a4b0eae1af41338bd12b425d1c3698343071222d442488c3118e48b21c5caf70042183c308861504262f2c5258ab7126e1d5c1c58d290f3a144a58bc611162e183c58986531631187e30f8af69977184430a8c89849e08c2624cc491a19221e4438d368c3f187c3da4ad7807618543098087020600ba459c2670f25221e1a98cee8c3f008430f83c52e8a0c046aa461f97a6187c0108389190a183c308871117962f0c5258b3117a21d5c329826706220dfc42488c323e2085c44387372ea61de2443c69d0d4e0b8c17281c1078d1cdeba5959a8a271854010860f042618241868bc317a6292c49b8737191234cc5e897471a6a221c3b888b31a621f4c2898b8e8caf184430a82530461187e69e978b0c3e195c6bd4937956e5d345e14657990a1c7c388865719e624dc1a28ad1837e4d2a49bd573156d195eab98c851aca1c7c30786110c2a1c440218353029234ec118823505b645ec8bf823704a632ec6a883431b1a035c49b8ad115ae195c9325573990a184430a831b2ae634ec118917f00e6049456c5573990a359418d860f0c2a0d4c679810910b601cc0ac82112ae5216e0df81388c3f187c42d8021156e0e5c525485b956e0e6c5ea461faf163214353871f0c1e1a5430a871106860d140f78bc32f1e1944b8b802117aa1ae4bb0861f055e216c1768bd111aa1b4c37d578f990a1c7c388834517a63214388923f0ef14ade6768d050c7633e28f0c65323c131266248d089a7b184430a82b5046a0f1495b8d3c990f35946868181190e263c66b576f80ea01dc1b85745ae8a2f42642d76f190a5e2630793c8990b5dbcbbe8d7f0c223214bc78443088a2f2cbc493ab0bfe2ee2bc7d18d2edd3216bb78c8523195e360b3837100de50a2642c7b500425dbcbbe8d7f0c2201c403b8443061250a4bc28bf319095e26bc48da2af0b5e1468a53afa75e10e421b8daca75f4ebc6de578b8c222f2a627c60f0c26313abc4cdb50c763512bc3c167237d5e16684863b1a415e0e23783faaf0310cc21c8d9aaeff05ac3ba8378aefb184430a94bcaef710746cb57799b2e186c69657779a62147466857758eea05acbb9c37900ee15d2bb8c25b2b115dbe5e897471afe36845c78d7f0f6e1dd46de851d18d2339abb6d52f1a412f4e8ed8bd2a56f4adc53e4d7f8ee635faba7d74f1ab94ade95b8af6aed70574aa692deaed306ec8c0576796620eb457b576581ee50a2b9fc60f0c2a5cfabb1cd0b04f6343aba9c9a113465294690975329ce1e746c657619346263abafcc911a1609f4683575d841e0cd4157575b889a241abaccd5f1a6609f465442fb848e038417d575789260fdabaac6110c26150420f4d239a46186c69f552faa5e341a56bc60f0c222b443298ad6aea7060491f8ce6adbf5b7c30e5751991e33ec2398cf6ae9f335428e8d5698d731ac6e0574d83ea292aba5c60f0c22) (ReplayFast.packedGroup 6 0x184c03e87e7181e108c25b8d9680fb02b46cf800519b600ec34e86a5095a135c21e81d12a2e217468981a300fa4f842f441cf8ff6073a0e8c6110c265c6a04ac42b1b36004c6cf800519b61c74307861529ca16f41b28cf703a2151c0108c9f008634dc0a582f91362316c527888f012a486411b81f1041e34aa215c005247e336a1b2c4970b75004e0098d991b3e001466d85f3247e366a009c00519b6004c9e58d128027367c0098d9885f3157c31f85628027038c0028cdb020648fc6cd815505f2073c3fe883d06ca0c6c0098c691ad10d96002812319b50be60028cdb0076067c0d18cf7197a088e0258d26802705543088615002608dc11e82311a7d004e0028cdb02060d941b5875f1b42195c69f8353069e33dc6c7815910b5001634e80131ad2053c17c80051aae10ac64f803904461d8468980e1030602046ce8c711b32367c2fb87771b1e1ebc0d2838b039e271c3fe91ef107a04241b2835119ed1dde3b08d13000a355c07080131ad210ac64f814f0eee233c07e81091b3e33dc0cf8d3724ad1dde0028d570ec2344c07080131ad2053c0cc81bf039e33dc6cf87fb01fe34dc3f593e28ec300146ab81c31b1e10ac64f80ef0d3a1a9c308861503b601cc0ad823119ee34fc1719262885705fc68981c3002600140bf8d13081234fc6ab8d690d3a1a9c6c782e3057610961a78a5888131a7435386110c2a543c0e981b503660b9c11a4005802635a430886150812327c0bf80051a2510260098d690c2218542048005800a322469f44099a2606049ea8d7c85f3004c6b48113048e090c6ab88091a55088e0098d690c1e185418d8321063e34ac6be82a10425088630a861300725c4a080c24f059a47ea060c8eb0ec1004e00980c11a25031e15683a080275d9400940c1802605fc0c18c9f18e23672057c0210b81004e0638d572efa34fc019804500262004060823b0442344c0a68d99015e088c6c782f9057a32f415a8101038249b4067807100da12b49e08d9b0eea15d217ccd99020202bc93242278f3a0e92111c23b008a0aec0809264844350a40638d572efa34fc0e18d8f05761a7435382e30d4a01c40748cbd044206c467b8d9f1afe1ebc269835514ba2c5c6d04221997a366434e86a51b3e134c0d684b313d9070e0da81d4836f464c3ef40c7818e5e1c68940c7818e4f5430a860f272e34acbbe8d3f002620046be80cd939209dc61c40c782fe327a060cd990c1e185407280d901be355c65e8c9f1a624e5c6998d7d1a5609dc4e440af884a070a009d77d0fda044c0198d3f008a030467b81451a76089c3e580131b32037c1108c9e8027004c69f80c119ee051469d8033008a1fb411387cb01a203fc06382b501a21fb442f8449087a112c6cd8d971b423024298863b033202bc20480cd1979004e69f80c119ee051469d8033008a1fb411387cb01a2044c0db8c9f0442004c6cc42218e3e183c30a80e501b2038c6ab8cbd1a26096c9cb8d3102ce463a009c7ed0182089c67b8d3f1016217c0638449087a112c6cd8d971b4214c4111863b0026101a063cd3f018233dc0a28d3b006601143f682270f9603fc38f87170c221c440638d9b2a2e4aa46cb93ff18120d540cc8d8f0442355c0708804818f34fc0608cf7028a34ec01980450fda089c3e580c702d603fc0a288f7025e06641aa8d8f044220946ab422799ee18443098425038607440ec8da1085a365c20e841f098a14ac6cf8cbd035223da0ecc25f0eee5cca0e8c4250e3e1c5c308871103b2366a0dbcd3f018233dc0a28d3b008a00cc0e881b683b310aca8b8d2883a31f7403880d10f96070c07680f7197a344c0cd94348387183c30882f91b3106de0608cf7028a03fc3f681b70332367c0cf8804836f04b4063cd371b3d03063ee815d036e363c11380c11aae07444078c9f03b232f40e182cf018e008c09c480f8182355c12d815d02261c7c3078615272e22f48c741d98fba06dc6c782270182355c0ec842502ba557c69f80450066034ca1a8199027e159c6cd81511a7907660e8825b02ba012cbb58079033206e40e180391a2632f464f880f28690746308861300e203ac07c80f1197a366464f93d3095a12c4bbd40c1836e363c0ae8d3f008a00cc34e86a70c22184c176823b03a20b940e18be703b201c406080e901da10746898d991b2e0534a9a41d982ba06dc6c786a70d3a0bb40e882e503862f9c69f823b008a00cc307861103b2344c0a687cb084a20e46a88cf283b305740db8d8f0d4e1a7417681d105ca070c0ec4be781a2209607081d91a2507460db8d8f03a2034406e80e101ae327c6898cbd00fe06e406341d19a7e08ec0db8d8f02ba011401981d117ce354441287ca9aa320e43b98da097cf06dc6c78d3f008a00cc307861117ce1f2c212883919e74f946d04be782ba20960a6953b1a2507460ae806f06f234fc01987731b4220e40e881510eea366a113c1b71b1e057469f80450066183c30882b5044e355c11d82bd197a070c09c8023018e01c406880e901da344c6cc814d0f960be621a8abd1b361ddc9f24227856a096c69f80330c2244f4679977f060e36846cd80d102a207420dbcd3f036e0ad45f382bb197a355c0759426836f34fc41282271aae08ec0db8d9901ca0be4080c60f0c221bdc0808da0836f34fc1138d570476057402280330c22)))) (q (q (ReplayFast.packedGroup 6 0x34b46d3851f07d9203e66981831a911f9e00283e12ef218ec69145818c2a13a43079397007200141f0861116521604a7384fb2e79160630786111622318463a83b10ea60c442c047dd8c22184c3f24777889620e2096c777025904aeb0f812a824f049c0288055000a12b4262880f1b4e04b41e787778fe2218420144e981c2038c49b89ab1ab601fc27485711abd13a607089ab126e01240c1898f19a90fee11b8249049609143ee8d4e8473183c30887e6800b00149cd80050c1e184cacb823887ef32940bf8cde84730fdc27483fb0471152630786151ac64e5c55c423987ee24d411f854909d21ddc11c47dd8d4e183c34a86151a4a5d74a924777aefa334c0bf8c9487f70fec3078615272e5df46b1454987ee13a4ab183fbaefa2ae21fbc4e918d2152400283f70c1e184c67083fb093a1f7465345498eee001430786132f0600141fb8c4f0472276c1fb8005189e4ebc27489bd0a9220b443c8c6919b921e66278c6919be12bc672482d87ee001462793af09d226f4490823902aa183c309803300b621e43ee8c35000a313c6528ca129f232aa2a4c921047205541ae8005189e183c309918d07f601d424e8c630a92016c43c84e5194a05fc4164549806600d4018854919192486bbe892093b7034435e8c6300fe56424ded789000924d64de8935195926f6002957107ed13a600283f70c1e184c27489bd186a32b24dec00507ee13a438887790472313c307861307f612746538ca519321d7c2ff8bb489d313a449ac239000a05fcabb8ce689d308e400284e902fe55dc66b44e98eee1c443bc80050fba13a4abb8ce0905b4fac66f47dd82fe08e23bbc239000a0fdc627954e87ef0014a8683f68cb3183c30886748a93324cab18c9887ef001430786130d2a0fdc352973887ef08e400283f70a92038c07086bd1b5e356c03f80a3031236022a4c0050eee463403880630c1e4f243ee83f7047200fca7389c9126a1c749d795090c1e184424986450a92549c010882d185e276c2d98c6718da26f432c865506ed276e4ed8ce3030236249ea8c6b173120b64e49545030620b24edcdaf0306337a4e4cdb9030633824d5c0e101b6325a490c047008a3502416c8251b4d1af607189da8a2734e42898d6683a7183c30a82110366074a16ac611158e27b435e866115a508e600289ab05aa001430786131962565ca868365047113a63af8bb48473348468b8437199e13a464880df047220b40a781511a1a4d8c68d482d9436341c0808d0903be34841228035007e040468480eb0092185430980871a4e00bc67480fd105a20f61aa8aad1a2108e668b84e91922037c6678d21086e286c6838245006a012401f86a70c1e1a5430886150e22342c5f9975f055a29444908a530d7a349c674814505ee0ad40c6818b1a3a343c9cd879d0ef20ea418d836d047208bc68444e9999e13a40a88a4289d3345c27480e5107a342a447cd111a0e040468481df01fa01fc0738ccf0e3e1c44674835527aa512468783490ffe0c8c4e48391152920f66679559093a34742b2d3d5031e343a274d5591a42286c6838245006a345c21b883d2432223c3e7887508de12749cd8d1d199e10dc30786111a3617e428d84e9188a159241ec60f008e20f2521d39b1a35286e6908a1b1a1a5434388939b1a361de43af8a4306ca2022521cbf31799286ea929563066a333c6878a1b14861274aac4a4398f6343a50dcccf031e34724f6c61115aa2b1a4d8d53117691cde13e8736935750848c6485f994212dc655485b8d3a1a94269483da79234523eec7dd000920e63078611255d20966dc85311a01202e02f81da8ff7456c47b43f78c1e184c221975685ab02b4002869d0d4a18443bb83f70ff6020416a84d3238217a43fd84930e3a1844002869d0d4a02b404082d509a647042a695710cbe00844058611000a47049cd85da901f36fc6d385371a01202e34e86a5015a134c38e858b181a305c2d08ce31b7e36bc68081a911ee28643f881b50fc21ebc6c98b3b14860ed41c547fb800a1fecb9d918c900b300461d47fb815a001434e86a50c22313c26991c10ff617a62f48db3096236a23fdc005273618448e0871d0a8a139c2ed8b6e8c3b1cbc35c96de8bb753ac2ed852d0a5e33e22edcda50a6e33fa273c15b2afd0fde3bb8041015a001434e86a50e3a183c3088d1f199e00cc1fb84d31a2e470406c84b31a2a46bc2ed858d2736346caa8854502a214b46088c132ae232440c58d0f0f3a305c35c872f262a240445c861d0ca6196427345db8c22470466783f71a2e347c352871d0b1634740c685ef0bb63242249c04b0925176e38e85db13561534249c10904410fde30786130886313c1fb8d1d09261fea3fecccf1a3a1fee0c68c908fcf1dc433847dd8c1e184cacb4777aaee00123b0c2311a91176e34e86110c2a303c61d8c231836176c1c58a1b0f5e2afc0da8a85046a2bf410f8d088bd312cc25b8da28abf1c74025804f0a9110ae024934c83e3125c2e0407d8f3a1ed2009c497236d0016352871d0026162c0028cdb020601f49fc8c9e80fb004c6ce800519b64f2c0c38d128027367c0028cdb002601f491f8d9b0bea344c04ac161193501f66cf80130856366c0f8800519b602542bb8c71193e0d9465e807d00e64faa1b2c04915ad07c6295852d03a2365a03ecd9f0c22) (q (ReplayFast.packedGroup 6 0x47bc0b781d480a30044066800507c2183c308861500a2345c029822100aa01340278cb101ae342c9cb87772eda5e144e84053819a014468b80110206025c65880d700a6342a04bc005019a00440288d1718e234740818ccf0a3e1c7404b86a507da345468f858b0a9a14dc2d08c2c80a731c468e8565199d014600880cd00a2014c068860f0c2a040204bc011019a014402980d10c1e185404b8d17020303640728cb11a1601541b29397155a223a04bc01101a2191401080cd000a0f8438f860f0e2231c468e81010206333c28f80971896063c68782a12eda07641a394ed15810406066861104420154031804d009e2784658978501ae20e46854097800a346ca8b851903a230dc2988d1480ab00e430a86130855004609380dd025a07e4a8b81d10022356467780dd1aba14c40698cb706ca03740698cb7019a342c068800507c25d3c04b8d85036612b4961401183f2049c06980cd01a204bc0088cbb06be33a4658883d1a110046097812701a603340688011020250a46584011825e07e43bb812d2a2e0744066805100aa014c068800503be0d7c68d8d092f0a34541e78531080e0d8c432801115890d7e8c0825b2ee20c1c0108225957e1ed20efc1f90eee04b4a8b81d10c224adc2ed8b06825f07e43bb812d2a2e074409380d3019a32ec09781df0e221de41af8d0c83bf32ec3bb951703a2089404a81de86bf184468d8d212f0a1d7c58a4225ae7e00843bb87110ef21ee2097ccbb0eee1c443bc951703a231241af84e9025e5cfc0fdc0210f7104be38887790c1e18440fd8cff1a0a4adc097822483f71c443bc84d503f513a665d8cb91a6a144a26ac00507c2183c1a98d411a9a348c298875f18c90d7e65d877702c2545c40481d103be0d7c002871f0c1e1c4467f8d05199a33ac678812f09a90d7e388877903f6088c1af8d4d06a635e21afc5db1861088e002860f2eee147431f8ce72a8a186c63241fb9ae20d4c6a341df800a1c443bc860f0c22088cbbb81fb2756077c6de42238e3e1c441a3860f0c222bfc5808a990fce478a0fdc0050a3a18fcaa28b0883f304b409380dd01a6037c06680d11a2e33ec6618d5b020235140fd8d6d06a636b467d871d03f107ee0808d451b5a33ec38e97691b220d540fccdb30a8e14bc573412d824e04b406f80cd1a2e0374a528d5a83bf186c588412d81a24a5c096412f800a0f8430d8d2313960d4c675412d824e037406980cd1962342c1f680cd0eee0404bc28d211a2a0124674844901a200141f0871d0c1e184468f854d0a6e31844db952f113a09544048165248d049e09681271942323c0668c910e3a04bc2a381df1916035ca528c9683bf03340d98c90825f32ac34e86a50e3e1c5c30886130e22074421192a9194a134c9098077087e06ec8fd8ca7193a325429785f306aa2c12096c1271942033464880d10e3a04b4b258546825b1c7c38b86110e22483c9544127991e00141e78127191a03fc655853703be04bc64581a9096e04b2097c537000a0f3c0668c9100a2015406894a7258612b409684030356219c64e87f505b604bc64a8353230232620efc537000a0f3c1ff80cd19220664096885f0366322a093cc8f03f2049c65280d906ca322a093c3651916035c64b8cab0eee32b464583ff0d3a1a9438e860f0c2212dc2a684d71822304c3298c14819b015406d80d509d203346318c8b0eee04046568c9507da328431d812703be323a0fcc5371955077e00283ed19420f3c1b28c8d1956067c29b835f11ed049e06d80cd09d2318c3bb8cad01aa322c0808c9507da328431d8223000a183c308803d139e186c64940cd89d2038c09386bd1a6201240808d811a8a077c30a860f272e34bc4c780cd19bd077e0718127000a1854274860f272e34bc0fc861b1b6a1af40808d4503be012401c807f23de03f4028805301a218443ff849319f651241a9913d1ad907e6071861509d2183c9cb81271a5e1af40808d4503be012401c807f23de03f40fd8d9103f21ffc2c0849319f51606028805301a20d54a2441f983be014c0fc8277296d07ee27481270d7a0344556412789d232ec06a812703f6160465f800509d21ddc66586150c1e4e5c659861b00aa014c65a863b100e203c33388c510025dc413b908e901f096c30a860f272e1c7c388875b117a4eb2403ccc51996183c30887110ef232e4112c75f190107ee06a81270b0232fc00284e90eee332c30a860f272e32cc30d803901a2184422481fb195e32ec65a863b13a2227465c8353162107ee224880f000a03540938581197e0f3c27487771996185430793971966186c01c80d10096057c44e80791972093c65a863b03f621641f4846f29e907ee0ef805500a6204440388a5044a07ec1b08666901f049c2c0869d0d4a135a096c05100aa04b22c0c00509d21ddc06a81271996185430793971966186c06881d1087a50c4664804f198e17c424980390e3a183c6578547113a32e465d8cb506a62c2a093c12707db13143ee412789d231c40028049131e1c74249803900fe47bc07e81010eee185430793970c2215341f694e7024e060c6668ce519a2334c66e861b0c7614dc63041279a0236fc0cf812687db1c74249854d0d2a13a49ea87110f3e01244c786a50b161854307939700fe0404068921f01962afc1c58581101e54a4002863b19ba) (ReplayFast.packedGroup 6 0x27720fac265072257443e49278802f07d400c801b00d21b8c00b82b90ca209ac4f189a70b422754329883d13bd09ae00b895704d6246c00c892712620ae432885a1131a20644bf42b9931a145c49881f50db2266c39986b304d6246c1cc82ef0c3d09ae00c806500d20c1c0fa826a856f1ccc1c796ce802f21644af8517131a087426e86b500ca01ac42c846f09e624c401d803d007e1dec39980170f1a1e2c15b8477209a0c8c7a942b7807600e401e8de70646386200bc4dd0d6a1b94229806500d6216423784f30dc6005c00c80cb003601a448088f910e6231c37f86f90ca20ae425d8cc107fe2324b2482b7045e3a9a15cc4dd0d6a006400d806905720af4464822d1a85219635584a490bf1cccb6148598b0226844c6821d126235ac28b86b307564dbc4a246858342069c7ba467b8e5a55ba135c3a32bb508764cd81f58d0a1b8c135801900ca00e401e80690f62087418382a900d201ac33d8019124e25fc498891b132a263433081f48fff0064493891b05de1ffa41ec22d2bc920b635895fc8d0b20b4371826b0032006c034806b045a1a1433d95e48fff00644938985128a24ec161c26905851a16416838900321ffc4ca8927130a2514342893a8fff25445e6893f002a26ba333c6670ffd20be36c95ec905b1ec437148258232169c2ae8f6883eb0064032803d00d209dc17781f5060640fa371c58113411b7610f86dc8ccf198432a89dc8b03145c3338517131a00640328069060e1b8c3d08039007a160448d82ef128a24ec1e296b3244640f22c0c5170b0200640328069060e1b8c01c803d0d9a576c1568389128a098c9a9893a8feb00f401f96410c6a1abca6147d388ea42723d4c323064238d2380c30f261516062c0899a8c67161c0bd45a1807a00fc31945818e021f4c4c685a10b02489417787a9127116062d087010fa600642c089248b431c043e9898d00321684496892512460ec4b5245a1931a1acc3fa85a112711fd638087d3131a1b5401c803d07761ea497582ed07120aa448d47d38e4a1cc4397832913591ea6380898d0d661b5401c803f24120eec4879305118e1634acf86fe8e130c1c1564701931a0064384892b125a24944ac88f922761c02384c98d0e12253442189390e625982384c98d0d6616861ca83b50b411c0695889228b0316044914667877624ea2d0c2690e01145e00c892688770c343fa4363a2da44ec2ea83b70e110d7e7848f650bfe3daa00cc0190a2e09b421d8667127626344a2899b25621f141b140198a2e00641cf835e86c70d8c01c803d291625641c494ad12ad16063a987a88a2f246c4a2839112762514333891b2d661b544c643638e6a1cc44bf826b13350ca601e803f0d8e18da00cc43b105a199c0338065007a00fc034806b12621ce400c832912fe09ac39e86350c6e1b1c334899b131a0c24349869b12ae26142d78363075645f2194c91b03ea0ca44cd85810876019401e803f00d6255c1f2897909f216844c64329923607d4305843b0cce0e64942890111fe23e445c882f228224ec39c877d0ea60c343e98517065116060fa843b0cce20944b989790b1e171c2c081f5007600f41cb81190f3a3c3a2c0c03d20a10066498882d0cce00e400c8017003600f4136898d0b0225fc41e89570d9e4f1c156838905da21644cd882502f5216635886d5007200fc9428901118e1bfc26c84a3094a163422e846112be45644b94581807a00fc2c0483d931a10ec01d803f07ca20f44cd835f023216c43ce8f56907b182c21d87390cce1df48e7895924d6257c47f86510ca626149bb893b12da1d4c9b9483980ce01a41bc482d905a2652412c6cb007200fc412482dad1e199a412c4610b6e12a2408c2e723920b82407c0432591201e38388ca8e8f17443a347ff8cb6273a2b0c56109511fd630592588fcf07d4a16475f8d661e42360cfc106463faa333c66713411af6a6b857a89d31acc27446bb8b9e4cba333cabf0032005c0b945a189c241322c0c73d2641159636782ac8ac3117427b451f82a63cd2289c0c517ea4d92274c5cb22b913563a4865b248510ee033806500d201ac4b2442b8d721b0448f43ed8d8222ca1f5c41d0a990f9e2d792cc86c71acc902426b8e8209aa1afc26d0d9a2b0a111c43b2dad0766076843d07cd074e15e82f4824f01bc039951f2305040653e80af876e298204bd38b0e7e547202ac7830745014e146931280a31aeca414011819a0144674801101a200141f086a50d2a015467d80d9195e55648bb84a100a6076a02ac0cd00a233a40088055092e02bc9c2405580a2340400880d103f20084322405180220144068864480a301440689297024e0084080805500a2004438f860f0c2a1c44a8b81d103b207e46dc8da7104a025c9cb877706861de46e08be9044630c204bc0510042049c0fc81d9020201540e9809683f31a9438e81df8b1613ea0e9c6950d4e0aac38f8711012a0d140e941d980aa545c0e88127000a00840288011053604b427d8d5f1b72369c06b8825198e556423781d90a3a025467141d9800a30bc6168d850b8a36fa097c3eb0ac104b638e86a50b15049e010801103e20152080c05101a250a204bcd5f01ae331a02ac01100aa034400283e10d4a1a5425093de80ab004406893df00a203440ed801100a20344322805380be00e4010809f0b7a))) (q (ReplayFast.packedGroup 6 0xed49c046218b8e24443d385c712225ac49bc45b586220e1a111c2230b6a59142a2459992621532293c6012c861be223ed251257d0a1e17795ac832f1dfc6db4127806200d401b80331e2a375c24e8f108077260c4bb8993131a00ec4b88197133225dc3d8899f0b8e488448591f726c2258a01dc1971332049c48c896b12ee00dc01985b712c62554143897d13161b4c35a847b09c221b4438887f11b600ec2a786f90ca24b14ac3949c850f18844c5419792ee262c35980310066258c4ca9465032e240a093c91912d625dc0938971050e26644c5859912c50a1e4c5828712aa11ec434913b0f62267c45d9220850f00c401a86cb0d5e1ec41c4899f11764884487890d1216205c43f91f712c6149c27f87390af224bc347868117d60a1a093c91912d625dc01b800522a211f44cc873b2c1a48044ae89771316137c0188035006625542778621209e39647b1897d03ca0ccc3f182a1024e083223ed15112ba00c401b920112aa114c35f84db08fa21bc480899a931b169c4b148bb8b8e17444b8915112b9188631088bb08f524664bb89a1133224643d8899e923326344b14287850e246223dc031006e11ea4c6c5cd0aa2263401b80330b4e00ea4d0c9a112ed266e35f85a9133526864d088ff12c61d0c4c549a1806621fc4b187310b4a474a4cdc791132b0e544a145998e62166429392fb2d852636a4a887a8c431ac43104985872a120a310c035006e194c310447b89c211ea4bfc70d0709149e27f852692f308cc11a8077005a107200bc017248d11b600b846c822f005c08b4973802e5c7a406c017101925b600b943e92cb005cb27495f802e55824abc01722dd254e00b947e92a3005cad2494f802e454a4a6c01728cd217600b885c90a7005c429494b802e3102242c0170909251600b94e69283005ca78493f802e53da49dc01728dd24e600b93c4926f005c8b04935802e4e82498c017254923d600b88f4925b005c903492b802e47d2493c017233900be00b802e80f3005c03c49258f0e05da3e9c9250fa6429c239909e8fa711dc3e949259c6238b42388e289247421c84284b11d59247e157827102e5246e28685070845245e37087510b961e8c8aa927092271bbc373822e9213005c2249232919311bc87245218e6a1482462c73119f9006e21a801a83f316340fc42b7861e0ada45cc7212b05218601a96fe8dc71cbc43043278e620c9a1dfc5a70dc50be626e82f880d7164403540af877e02ba32cc44b0cb122ce3088912914b1174a89467f875a19fa192c739064922762848c24911f034ca1a43438e7e0d0a1a4c73f06910d1639f83448fab1cd43ea48798e92528a430c77b2681216635096c090a31b4c9434843a31a469241ec77b2c4d0c96187832490731ccc93948378d3259da41ac75122ad1d163a295d290331e1ca2647ff8d4a4c5a3fac73f29191fce35a96148f93091c42847c587ae565a3c6c1a9028a03fc29b800f1851006e2f9801a8e4f28344fb839313cd1c163828a0f0ba62df2382c5d50ba227ea381c39d0736289a372c39504351b8e39c93888d5f1cec3cf41d384764b5c0e946679c22409423990168c3f1dc4962449b8a62126a2d0cfb509623ee20cec1a1033a3a222c0c5f9204d14a63a187c52911100e084949f25c50d1e39f834685ef08ec021814b0872506417b400f8fc2218405b800f0805148e01880df0f99145e01880d30f7d13ce00b86f10832193cb6e97190456481c95281370a9912ee3b58290885710bc21b911886d300cc0188dd4812f059404b435d8d621d2c2ab96be860727fc50489f908a6137435a8303141e17849f491ed140e243c1ab86eb06b90c0e50489ff06d20c0c50143998e96155ca4b436993fe280c456927113f90c0e2e586b506050d764f589f704d21e0450489f90d6a114c36b8a0f079217848f683b5121e3654348430390e60c0c4848a0686af1b5c463887309ba4c1a194c8b7106a1d341b093fd06ae1944aec430389c221cc46396f52dee0be622986d709710ae6043918a84d708f41a9813186d21fcc098421d857e0af483740999d6a3aa415d8ed280d7138495f85c32422229c8cc4069804e00ac0bd40678d9e09c404f82ac80cb005c39091eb184a00ba01fc1bf25c100f627084dd167900ee29487030a4500e636682a9055e078c108401b82a214bc0d482f924ce23da00cc6930d460ac200bc0170032249c4a2803b107200e42c08019003601a41168945131a2684493893b06220eb401e835d106e26143b995e4807b251400c8927002e00ee49d821d007200ec01e8341071259ec93c4039802e1cfc00c80650072006c01e803f00d2019c492894f065218d4991822d1272252c48b830312a20bbc03589530cd22ca404c821f1c3501ae00c8067124a00fc00b894f2646245c01e895105de1b6439f86350ca20ca410e87271086479a033c017007e019c991897e80cf246c15c821d07260e6410e83930a2e006400d8069045a10ac4698067127e0eb493c9231120a1e34393826b13a5019e00b873f0b02019c032806900d61b6417786fb0fea19444eb89d32bca199a215c21d22921f0493c878d0e4e25021ccc0170e7e00f401f897f0c6a19a43ff898c8573087400b803d007e1abca1e842a84d700f401f80170e7e18d4328821d0e0a1c9cb728bcd109219a4461893f2512) (q (ReplayFast.packedGroup 6 0x314e330953680ff039c03f8c5327a133ee7ba86f71f0933e67f286f7206533360218ccc942328445014cf78dda134c2678465083d33460218cd099e712dc8614c9581c2325259ec0e3167933be41486ef25b5335666a8f0299d70b4c1804ce7869e3dca636cc6d192933866b5882919c132760a68c9c99c347042a64c6d81ca31b266dc2490482091c66e90429977336c65d4cd799ba335a50cca190426337e30a872299bb08dca5c823e99b710bc21b90a099af090c125903e99ab3be437b8f0a99a73c8437b8f3a8ccb3f6c37b8ff687b30f6420d461b806a186c21986648a2f145c3ed93d299a3011c0228f86999b01140208e7a94bb29745fd4ccb9be2380c1b38dfe9943136480d843708524ea481046c18d820c7c1908fc28d0b1a146508e7c998f17dc2ff90ae8a3f2bf428f4cc1882a4f9a0a2c14f029a05147bb4b4faaf64f4c0cc8b4e950b01245424cbd809a01e265dd0ab0866427265cc7710f7132de6b587b486cf0d4c1b34cb59be638cc715853715a532ce65980db01c638b2659ce0101be3f82644c92d22e1034e6448e8f01a63802653cca7196a32ca508c4e109be284265ac0df01b2371a659ce0d01a63a5a653c0db01c603546e74ca18336067c75b4c9fa28e045cb9484f6993b054c0a38ee899330f040e24c978092039c03c4c95a76e4ed47584c9393ee0ec45074c8f84aa096c1a34c8d9e5a39a425b8f268d0b1a140cd8f8e9913036c06a8dc8884b3c5c7908f2519121092181c30313f5322e5948b1d22d62c82644cf17058239a24a8c315062e252c4a883de8ac3158427c487190e228d2640c2ef14f129fe123814f14fd31ee375962291b72edc46d8b7a929b1e143738219129931160a68c4498eb13745b94c73848e29fe9ad82f493bf29fc4ef8a8098db035c74b4c6b8cf25c9403c4c678f0a5172625c04d189531960208e8298c7035c06e8dc698c31dd43dc4c53957e032a627c1a303363efa625c94b005e07841a44c498346066c7794c4582a205147bf4c41828e05547774c3b8c2a1a5438f9143068d185e3c2813d8c2e04f261bca3f05de29c261ac0ed169530c607984f8985b22ec53e4c298d92309639e862e98471b34ac582ac983f05a4ac24c1b8f0a1e0c3da4c198b8a17445d64c178d2a1a9425243338e7e0ccc391423f847a08fc124823b20c108fe11e9053047e41fa11ec23d0496091c82e4c13a0fa433437b90d6982313fc3f74c0d87722982005c2bd00151e3625b878c981327bc0e48aaa980337fc6ea8df11c0637f40a28353047a0c849cc426b829209aa5fec9c1252d2fce21484af0f19074e7ad8f5303a63c72580c4b716012f9e37696bc912b17142ab88950bad2d3e15a83c29697110c27c4b3d81aa3b1a59dc17b2e2a00ba59bc50525b2175a599c6b5118e21bc23c96ef0df12c6659788dd15e92c5e1368b158c1e1b243564b118da61d5c32986f9294218f2587d16d22760c441d8927496171cfcb384b058dd624ca00bc049002d2c06069878c95ff095414a830895fb05440aa81571df52be6043808d05cd000602182e9016e00043df4ad7889613da56ac531236250ec9f14ad381fe4f8a563c1690ad92556126825312a9008e014802304e92b162d3948926aa474a561c551291217348b44ac18aa252242e6962a955b50248a5963694871bc452148ef870a48ec4774a63804a298a54cc1e904612a5680984771c192a4674b8fd1057a3f82547d2db2d5a01dc27c4a87875a0ed457d4a8581d601e24f1c29113c52996b88817a88fb099c23e41958b5607240ca4a6380460c621b1c363114e180a52ec65317f9294e1868753269d29468a596b0949f47fc0f3966a9487031496d49d59396536c1fa89d48f93054c3e4457da3ee15f250dd1692d6128660f2821293db0a4439189e3a61205ea4f0c6d90dae1b4c54349778316061478441f585de07d23d5c7ab1c0e3fe40c58efe8f571eac0c0897693bf2a3c26e8a84912308f444849dd9c923d1c0bf900285030a0430d8a4093b700f459b8b4a807b00f459a84df16650eee1dd8b4f161e0eb454843bb93b629941dd8adc93b70ed41d88a5e93af165493f49d583ca18da4e9c2ef17fa0b0c57c41af8b9e04a40d749d18ba6173c60c49cfa50617542e885cd143120166298804939700ac016831883a7109c0e9497faa9255340bd433b80ee0cea402c805183e31ca2bdd14923ee24642bd868f12fd26f6b8b8342936f1944b1a49af871a1c024d6c73928f905d62c381748f571eac79e457d88aa15f24d5c315041d269e0f586ac9343170c8ec86f72331267e2839194933709a41da8382933311ac23648fb8c0a23ec3c847d18fa24ac24cad6830e7e01cc12b951d0689264e0368370931b1914252498b8b92072491b857c93072c6457d84e1161d25f67a38321209525de77f81851bc125ae77b81851bb1239679e8f2f069e3c623b2c3610e9a1d9242bc18b1c05190642b85370c81208e03a932a84bf096412f834690071ad4270952a816b0eb415b400d81ae209c41188030fb6239400680b492bb09b4b6c4955868624be18a822c923316542be48db8dae137c29348bbadce298c52c487196ca0bbc533486d8c1e1cf439147ef8c42171c98147a78d92420a095c033029a03843df400b84761fbc3ef80b500160034095477f88ce454463893708d03) (ReplayFast.packedGroup 6 0x5a4a181c3050f621dd46a485c1074605dc2c58721068d00263c2830513821da414887b10ee20e2418186cf00121bb46b5845d04320eac9368d670d5a5ca43d3826f009e4f240178d11082a16349ba836786163514588400986061b3c19d89c1060a0c1c3c280970ed20a443d887750ee25cd41ee821918ce002425286331a2100264e087af24da5cd419d8307252e0c143ad854f088a4bdc2b6805f2c921ebc1d586cf0f0a08642378291071209dc1d196510636253c230963f1ace1ab42c693750466098c1858367047e34940a28c650a46308437d8d450012190237dcf3302fe38e237ace2d02fe3ca2291c9e10a461bd437b864193c2369c45f8c8b070248c448287911792236c57a8a7b173a1d5c10f864089cb48643e787f110ea1394646817f1969148e6a28da711a61bec19c84df0bee2b8c82d8c1306a63e521b3ccd1047e34940a28c6518022a443328ca119f6148c3e788410fb20d9c04d8e8c87bb1e14a0f85bd0b0a36941d143038676270418283070ed21e141488771228e0c0c3768d6b07aa49b461484d329820f72181c9c1228e0c143c280970f621da43ba877106061eb4633886082fb51cc0be42a38546359c6f785892b3121863c2830507aa30a44e0929706760c1c20d82331ad2239c0a283ab071209dc2e083a3063636646a4834706161c842c584cb19f231946b28d35184241d469e88609b330a8c6b38def0b125942181c9c1228e0cec18283070f0a025c94b87690eea1dc43d788290d261a8c6b482ad1bf634ecb2e92c30f6209dc2e08829060e0514b2e82330d1639441818d989bf70a442229645261a4d24aa587229b33394411f8cb318ca366220dd2f3083659221eecd4907ba37ba489c1e1122537ce0c68e0c9a2334442514cdb853a4a0266bccd719b640e4122907e8c2f057c30b4def961628d267cccf920490f56222964507ea1e9c1ea8d669bcf1e14148483b9e06062c706480183ee0e543e6c8cd070107f64fb8395141907de4fb81c9164900261b5883b108220040fe81f70cc600243e64d35807a0e0491889050f2234d26f1d5b91c9605fc7a44de1830206146f34dd99622374c6ebc181030a0e544b58dc51bb60af453d46078c0e374c1ca8af517922f0453d8653043e3f626e9cb29165e47845934dcfa9a212aa6dbc7af1ad650542554b119b4e22fc4698db7070248c4482879115ea2f245888bc09b6f2ca45938b1115b5181e6d388a911a6181c19c952b1761369e8a487c107021e445974da58d261a8c34e8b0b055936863918d6700ce252a694c6130d4a34a26cdcd9b0745367e6fd817f1de13676706818d2049366e4298346843b087404c4d999a4e40446ac87cf104e0bd415d82bf1d19365e5038653140936566f381871ec536461c6839b165d363e1d68d4c9b1b05fc0c18e569ab33f946ac8ef89b0b027c0508488997736147944b01997642a47948eb11c5a428c5808f90860706941814d858306429a4fac153238527ce4fa865313e535966af8f6f02fe398a610cf131f8a05fc70c441babca106c016822c97f70a3414f86ac97b72f6c6108bdb09ba2fea202c6950d4e0aba0c7c18f080a392c0c48e62880b06140c390fc831f385480281912065015e6be818f00ae06040c484250dee3d8a02bc23f00ae1bdc202418f9afa33546bf818f1ac935f66be8d85030206247b74d85a1fa060c7a44d7f9fba1bdc7fe4d7da00a3c2c0c790329af71a6499d4d798d265a1a602cd7b1af230146ea81911e0d030639688df018135ee6bd8185030206246f54d7b9c8e060c0c38dde980b063c6028e109af338146028efc9ae31394a7c84b31d8932768028f0b031638521ecd2f307b1051664e81449ad310fc2104d67851e4c9a633c15f18cd359611f8cf915210f663c295e52c920f643234d638d9e129a6afc183030e37ba6aec17f0306374a6add55b038935660c68e009aaf063470a4d5584ce511a6a8c6b10e525244a4b4d4f876e4922640cc81148d30361d78c0c94bf40ec83c83211e45296e52d84e114bd353657084e115d50a9653d8bc1165e5bb45e4826910a102c615280b09a931a64b1041d383a639ca6a3cf4121ce43d47d290f31d8e390c2168b009a8b1acc3588bc09a872ca43298b269a835cbc2e28d3f94d20bbc51b496d80ee018c4b6863b837635aa202cd2721b643d483290b521e6439c7a08ec70576053c216863b096e00cc06b84049a7b10cc216911699a705340a98cd29a6f05340a98f329523349c66a902915223fbc80e8e971a7231b47e88033029e10b431d84048d831b0477a8efb063a3bf2698cd371a623d0419090469a77057caad4d39a04e3a5c25b901c9a6f34c418f831d1e2534d65b484e1176d34ce399948a9a63410479983232169349e023804500823a9266fc295060132ce01980370062378a51ad59327e6337a035c06b146931966598d2698a7011c6324145828a3b9c0a48efa959f314c5678bbe9a5b5054ac44d2b846e08cc11f4d29883e582266bccdb19ad32ce0708cb29a4f32cc07280dd1c19349601980350062375a691cfdf1fce06ac7ba417d804e05f2689d5e52992465a688c4490ac1342e5368a6700d629e2215c4df09c22d5a214c42908550d561aa90bd1f5e0d4c836435586aa3e641a78f8886ab0d441aa905e9a0b0d441aa8fca99ff107467ec61324f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cc08886228d0b02ac4e0841b0d0a19943dc46858dda1dc43b487af02fa139493682db2bca578c26684670ffd1396a6087ff09a5106e91f866501561bb40048785083620641828cb70ed207041e085bd0b8253042c2846702e2250424a84e488371994055841b00121a141ecc3a518090626400896d03120f624b6ce0103223f92400d08b1fba061c71246fba45e51b21b4c6fb06d2376c0c28f228df73f74700818b1df11bd637681c109a611a40bd4685ab4602a68bb86ed09a64a4c23480a88b7315b4b91846708ba16e2332c7b10609189622e86cb094d139639186250d59106e56389c112d90ea654e8aa5152e0054559433f989e1bec74540aba47e02aa11fcfb7219641d476d813d8292181a055c9c1001202ac09e8645138202ac1d483050ed21ec43b8973500120cec1848785047e4b0c1d283ab180a16342de8585067e4a2caab86b30e460c2c400433f99aa1b940c595bb0e4d08fe00480ab060a1ec41d2877513820ea4b9a833b06121dc43ad8199157e070420d82331ad2272c11f84e50dee0cfa272c369191a3c8c6eb8b1c86d305fc0c08e24847f08fc66a8a910dca199418f8368889b128c9cd844505221dbc0bd963f28e64c72055c0ab13825cd419d881900121ebc34986a1089a057c03c84451319113600489c10c8a0c143d7869313825cd405586a1094e1bbc004844d2cba4b0c414833b0eea08cc3b4869d1bce35a423787b10ee21d6c18487850b7a1614391850102e6298c18d8c65028a334411f87af0dde20a44e5868503ee00ec6eb8d4713ba1bdc21b85f709c91a164e5823f15220da437b86848a031ec41d2444d8d421a4c32f8c1f094904f60df9336815700244e083050f6204f405583a9074a11321d4c1b52c9504f600489c101560cec18287b10f0a14040af856d088a04f41d44501860a1ec42e089c1060a1ebc00487710eea1ec43778bfd0cf20cec41482331ad22704961833b06125cd4280868b1ca2069437a45018a0233e2432c69b10c927a69cd89128edf128c01384630edd0ea64e0929701560ea422644258646109209ec15f0eea1dc461d813c93cb06240c38e42923f356448f81870306376a4e5cde31939193e32793e703d2465a342c6851a451bd611f8a1106aa2a4437a89e505de27a24d5cd5d1ce9247e718817f1e55244e34a86a50941233634a86a50951148e29183448dcb35fc802452393560d021eed02521e2061472c43d9830a38c21e8c6a719090cfe6f08d468607233437242cb85824162004c00906090a36a018d8480af1e14b284009a47e0cfc29180a110320cec3d887690eea1dc4004878500ae1bb46b5828d092e0b2c1e881d12aca5ca2165c45d0d9e0a443569651119e09bc4b9428d8dda1e1422e93db06760284949956507b9015e19f852301424a5c19d87b10ed21dd43b886cf00125cd402b89130f5a0f7419e828d23aa0b2c1a083d9078235a4181933709172b64604886087bb206419d86cf013e1e141e8829109160d04a0182ab07ba09bc39189cb005d122e36780b109164c444954913867e01fc29180a1252e1da404f87af0d3a379c46d817291cf252c1a2448b84224fcc058802d00525c343914057867e148c0509735252e206419d87690eea1dc404f80090f0a30a43d383f1093a122c97b829704024f6c01786ef0f5a244c9d2805690eb5c2c5c3432394be0c8c18f90388a0321d45af850116b1236e69d81c490eb21d45db85af170521d62d185a917192066031805f0ad9148e19f89c127bd0e0e1a283410e3e02c219fd23f060a1dd419d89c100121e1419f8449228e5cd42b68383060e5004a2b880929590e0e00489c1067e451c36782af04de09c415481ef06760c141c1973508ba10143c2941d089215b402f8ac709b21ebc1d587b10ed21dc42a79651052249b40b9802f0bb233644b984150b1a4dd49c7830b0a45181e1a9800a8a4735146ec8606867f0c1400489c106760e0c3d783ab0f621da43ba87710eb61e142a7929710321b3c43a84612c7e12942c6939b088a319ca0e86ad0ada0c1c131827104de017c15481ef05224dd4936802f123e0c2c19f83f107a6066466c82112c920c6c1b48dd31bae148c6a3436999a208fc632814506d22a443328cd519f6328407f921900b220fc1a98ccb03163f3243ac9c1060a4a5c00487b10b7a301240cc30500121ec44e09297089b170460243838dde0c1c6bc4009a47e00240108c610c2211341c182a10e3e0d1c01083a2889b1dc42264383a47e0024010869d0f5e318419d89c10756184430995e327361a94307869507124a5c40c84a9094a16342de84d908925cd42b685d902be0704a87886125161acc3c8890111f2231c8b681f726720e0c34486f9067207244f948618c22347c6868d1519d23424bc2853706a62c1a40cc69d0d4a1a9c34a85c11032132c6718ca902fe3472151c7ad07461cfc1514841ae1e282a3ecc04318a51bee0cf8ee48cf31bbc3d686ed2cb9190618a83468c2f08fc66887ce889b1134a1b867880131e144e083050ed20a4494b800905260a9c9ef82a30f5a1bb430b88cf0dde59721eec3d51b0a0f5e2c285bc87ab11141eb80c885471e1435684612ca10026182876900122afc15183038dde1e1436796572b310a8e1828009157e1bbc3b487850522025c19d877107aa30a41518303053a) (ReplayFast.packedGroup 6 0x4ae60d812b06ce4fec040914d184210b6508817a86cf1dc40058c74851f337466b412b8016306c4f4829127f2002c60d844c822f1e5c3b487b8801b002c08b81c5026a0424083800c822f002c3b881c5021200360bd808118e9002e224842d051e003421684490ed2002c030806f09f2117408b84130a7a130c09587850f620e8c1d282051b421c7c1a3412b8f6a1e0c3cd8c8b0ac24634b284117889201bc27c97291351002e216877126ee1da400681bf07561fb422481990712045c27c8c3101a204ac29e84c3097e561c34f878507821ec4119821d07460e9499183671fe63e047ea835300150d9ea7e83670e451a7e3da87830f3659440108c3b074104ae216800d037e153438c871d0a1604ac376971902f504ae3b487b50f365a5c1e241178ad21124276845d193e045c497400d8fda10b4224958d1ad6071493487b3026a14fc2ba877126ee1f8427c8c3100de03445218771038a04243d98199043a01a40bd95df2e321a4c34f869d184a37bc728812b001a58ec708421d89961e0c10e802117d627b23f6c42d08921fb4147c57529c61edc3dc807310461e5c3cd9729082614f49eb828f19161582147c6ed0f0a210c8c680c9232a0a3c05547ed885a1fb40df852b10e21ec4540891f27f6307c3224a81895a13b407984cb21623f947188f931d6a3cac5a7915b15a521c63b4842d0fda11243da87830f3621c403784f91352130cb288c8b231a23324d4c44900de13e422e892fa2e20f12438c42d0fda1ed42b481bf10e2045c079891e90e31da42a6871d1912247a3f6c4492b1a35ac0e292690f6604d429f85750ee24ddc3f08c31123d1f8608484ed08ba01e426b91710d3e1a74391881d04c20cbcaa547db9b8e063473347d9983224ba3ebcc372e8a171cb9747c985c24bfc96d91c9238e21c401680c8885b5cdc3b884ef08de1124a1781990a561f247f487d91e0e384474d8ff31fca40cc0a780410fae23dc7c081bf0a82403480f8b07057e10b428b47d78fda1fc43eb87e101360bbc44747d9ae6e1124a1784fb0f621a2c2cd9691171d1f26b9b87712e6a0344224942f03321f243ec926902573944345891f181226ac54a824900820afc21684b701761f6c0958deb1e6e054c28b47d98f925cdc2778449285e06fc3ec854d0e3a142c0bd808d13521ec4151c2a30d9e0e924d4c68b13562a5425b892fadc22df23ecc0692e6e1dc43b484ef0892505429e841d0fba1f641e09195150224bcaf247d980d210743da87830d9632723e4d7370ee21da4224942f09f61ec43e4926903061a2c54a81871b8a17c425b8b728f931124a178199037e32843ec891f03061a2c6af8a95030e37142f8842d1bba12dc4d487c8994301a427784fb0d961e0c224841d0fba3276b288c958dd60f123c6cf9d1d7e3cdc86a90c50f1a434a646c351069e3e2a3c6c42d0f19322ead1802119131e0c631c29127f107b635581ed12592fd625784b31ce12b1e6698d36952b363464542a185424644037820e801705145638a95031a3e0474d800b1fa92a567738ef70016399a4f2d3d106f655648bb845d2b4d199e30986110d4a1a74afa44758cce11d454a42ff85fe0bf403c43dd8de22fd464481e905c90bd684690ff0dee43ca006cf071d363fcc7e382bf048e0c8400682f481b7035406d8dca84f709ec13f8dfc846b093411a8315068506461ee89e503211996aa5831903d60aaa215c42b0cc92d8e12a8c628f671e5c3b487b296c32d8419c85911746194c5d24b6196c2194c5b14945928a3482645cde5030e3d72642cc851b3a3c0a63ac91f18121bdc63a8c859b2a05fc0c18e5898eb247c60486f719f237cc66a4207840e1e9a636ca3f164a57a45754c678132296c5128a612bd229f2631c523042905f60be823e98a7040c0bd4c4f89521aac0f6892a960f2c1c8184c21874a307e150834707452fce100863681b303645f94c1396f62db458e873125e930266b290331aae3c2a19fc33f1d3d263625b901e81a726340694c0193825cd259acb352b7e572a59acb35030a06046248dc4966b570c73f89dc96231a2c58895c7033e367a588cb110346067c0c18e64962356ec0c695bc960f407c25b8e9a958f380c6e38df10c0e37fa540c78513c511d623a84711c11297e1c8839514910c7618e8a5e93bf252c1a449d39502274c59a42b796be16c45c140e5944a292451882b7144d037e06f80e501b2372201ec03d1b1e277a508c021052127ce0f3822c86471b3c14986ac863b0c8c790831d1e1926360708c6292db1b3c15748ed8d9e09bc15648718d265b22400cc9518d908fe853823f01ae3b6a3ffc0d700151a161a791c48ccb31d45af41919c1a06447fe423f847e429a2dcc25725f9106e031805f0ae50f6614d95b085971bbc499421d986e5cbc2c8887082fb277c04cc21d01320b2c84c40ab865e4bf2004d23f083602ac37680090f0a16e4224817d0b1a19944e0833b060a32e463084f924961da43d7848f2c320eac1138523042a596456c8a9d144e0f649668ab482fb106c05587ff02f90f6658f8b8d147223b45c2417d81561bb42dc841b0f5e11244e084f908ba00243328cb9158e05f43c284d703a20acc8d693f507b116e620d80ab0dda1e1433289c10d0a16e41828cb900ea1da43d784e5010e4b8c16d95e51a52584a3ffc08702ee)) (q (ReplayFast.packedGroup 6 0x2afc180829b05160a7408b8cb919be512c3c2834b05da0e242c685bd08c20a8c66d84a510521b441f082a506722edc8f3861d0e6230f2152c2a509be2b8c5ba8b1d058629a2152c7e9054a2bd2242c45f2c090e1e25984af1d290d2e00584492866534422e895b0f061b2c1a584c719b633aa1a5c00b08925344a19845d070e256c365895f0f0603e44e8848512120954422879d069612a414d91d7098626a24e8c061009e45c418342c7858e0b44356495f8ce6569c9be495b80161124a688cb700161124a1994d108ba1ed41e783a488db571c2368fbd03363b8a3f4c6b30fd21d7a1c3c00b089250cca68853f02be15041c3878312b61c8ca2d895f117126a61808ceb22e1257e29f87830e4611742a0949b2dba0c041cf89e292b71cec2ba438780161124a688cb700161124a68943308ba15041c383010f6a0f3e3c287ad19b50e1e16791708017002c1c3871f27361e744b487b518c20f3c28085c1247e307c60b43cf801625a42b485670f3a1ed41c386950e3a1a9c30a8613286216f42e091eb0a020e8c4ab82ad040a01e427687dd248a0f3a1c3c00b070e1e7465c424389c2137202ccf2520f640f482b8f8f06a6090c02c495191765d12476c31507411aa64a8895a8d2f1a5c35484a490cf2ed48cd8be290cb22ecbb38c2c8fe32c2caa5405981fe0162032c4c3134e0192317c92d2c0511964929612880f1e742e04387870e25a400543cf8a9a141c2de400f91ee003c3f8405b808e1f2c02d885510ce0f3ca098406870f002c3ce838703aa17042de92970f6a141c2308501036a06c43678ce126690e1e1c3876900161e742e085bd0f0e141cb0688ed2e561404148965707464d24585831500ce05cc4a584650c5e1ebc6d2849d274a49a459d462f854606fc149834b10c912d693484ce870f1d742b3800b28621da43ce85c10b7a125424787870a0e18bc14883872cb205cc35184b511da36dc1138def00cd23b603e800a896b1e74151807c870f002c3ce85bd0a0e47ac3b48787052258342e0848f08c212542b3943102e20e1c3f68065129607ac0f282ad28850e1e005879d0b7a05c428391eb0ed21e1c14885c1092a123c317960d0ace50c426c9415001a37bc1c3926916760c544769442870f1e742de81710a0e1704230858d07120eac03e82a307460f0413189510616278425a86b30f22240447c88c722da1be41c38d42896b0c2c53d8d4518262f245978b1915ea1d5c10f8781096916765da919b1705002e2ce800b125f045cb3a459d801605da290c59d0a412276ae295ca846b4ccc11a424f849e47ca28fc14d0a3d15fe1d7857e90e317544e84633811e18ca143c6b7050d214e35996f487a31a741e8446588ca2f9a421c14d1881100e0de8402840f19bc10347ed88ca227231cc63922651f8636c95ea85ef082ca654035806a0bda3e9c72927711f2639f895e89bb309c26e8c028deb0edc37a446d833e068c74342838a0e51ccb95858b08da1a943c385690ace05f408b87b50522344c14196f28f67133c0e984d3009e214a251c4a3074a0e8c6b1934908be542a080ca13142e171c50a40af820202bc1d98b308f1b1e1439bc5692de11bd652883808017002c0b597730eea002a34fc1c52b1a04240174685a2ee0a4c26045dd97722dcc2ee8ba08a7b1a7404b44c5830e32b2226c7910e625a12204d21307890d2ea8593c90a121532147d30d2b0e153210ec0f709ed05f63b8810681db2ed4b478c42801b03b4b9a400b8016021c0e081b3247e00346b58abf00fe032c076869f29c5003600581bd00921ecc3db87b50ace1dc43c1879b001a159c91f8087037a06cc0be81dd22ee31d20eec783085905f63c18087009203b4b9a84f919161314688854d231a0f5449881e3098100360b7850722a24874a39894112a61c8c2a6841d0d4207a4325400b80164f2c005929700ba045c0da800d02de05c4283921d240251ccb45894112a61aac23687b52c1a079461183a0801b002c0b4929700e215d4037940b0eba06d40d88199001a35ac55f87b110521ebc27d8233283e05f2006c00b02d24a5c03885750ee21d7460d806f022e502c0da81b103320e243da879b001a1c7c390810f2ca21534226817b0d46561c0128c251bde0ab48e482e103ba4ddc10e8c67047d087610e80c70fa6274c52641dd85c204ac0be400d80de01c4a05875d03a600341a3839f00d211341fa8ac92285074e267885b24f900360da816900e215d43ad80d100de502c3ae81b1001a0b8420487230a1214f497f87c922fe08c41fa81dd051e10ac580812b0f1a3edc827910b1ec639640a7835106421cda095c2b7018f16542d585a717c100360b480710aea502c038875d00d211341d083f527ba30a4b2887230d461bcc29e82ad06961932005d23f0016487435286ab0d3251cc900817102de577c00694e327be045c3db899f2e56252caa580c6801b002c8a8920109de487435286a128e6141c0b8816f0f0e1d6c3b485670ee215a4b958723005e11b4aa581e9051e4ec43258261254201e42a680fb037e453413b842b1a4e20045488cbb158e074c0c191312196447483a910b08661a12005c00d022e002c60d812b099e14f442d82910e464fec34f86f50f6d1a7e3b88c748257003460d81bf02561edc3dc87ad0f3601a4b2886110e3a15341b3c43f0839) (q (ReplayFast.packedGroup 6 0x29841ca8a7a8c3b17442e68b6e8c0f09bc01744b5a25e17fc89a44a3896a128a2c0c5ad0b4e2e32264c4c90b0240b226ec5ed0be217bc81144c98bf617f489541ff83fe5a0a263d37d25b913165db839d147d12d62f685f11ffd128e80185fb21f1128687b90010bea43ea0d3ce9d034e3e0a242c73f0a0e1aa2232c1011799109e322868a87f70c4490a43d98d2e12acb2843cf9b3e3e021b1cedd2152433483b86071f710ce64d58e9a852b388c78f817f1fa90a2e2ca85ab17ed090660384db185508ee1248241047640da112ca83150e2ce20cac32104fa28a2080d7031711034e0028433084e36aa04dcae306c22a8a00bc1010d4a005c04d921c802f005c3d8819481371e7400bc00b1766040430986150d4a08941458005006e159c8c6871f0d2a15a4005833d074a1dc463081d5247e0e8ca88846f04ee30841a38c911a42343466784a5052a081421983fb029e005c0698cb10082498404d428bae56255a112c00b044a2eca0f6c049009e133a080c1010671045e27f9252820304043d881010f0a045c2b3828b07460e9439f878d05360a540bb85072e562664b06854d0522336c19e83150ee24a349e481ed1b9d0a2e0808785022e0bb40058389157e064c14a809718c20e8c1a3872123d608944cc8cdb0dce2cac1ec8a8b16060b0c626422580160d8a0f6cd6b125a0f3a0c9cabf060104060058b890016045c232873b02020a2c0f6960d17a254441858b2b1412064c1e383b70b4e16dc80641ed844a04060058b8908ca1e7439d81170ad2159c08081952c1a5cac4b982ff11d904060f684650f3a1dc439d8567001604040ca85072c1a454490e94732e5625cc2d386a103d20a0c1e2864b20de150488289c5222911de1d88af088cb002c5c4838900162f3c39881ed16565a645784117822e0ce60058bb2822f045c3d8800b08ca0ce41b1c36317110ce6283972b06720cf44cc83a288cb002c5c4811700160d8c1ecd72b0a0e2afc3c2838916562f3c53b85a50e6209a41d1873f16162664b068af102e20cf418583ad12961e4ca5786b917790d8e0058389253e2cac5e78ba70e6213fc8e6929b16ee1dc457893c326ee0c4447f934717890d2e2d69342867b141c16243398a0e1e1c1d183a50e7e2c2c033846485c744ec8bc8aea859f046478442cd8efa1d3c972922085930db403c42a387622b8a08bc7b50f3a002c1c4854f022e0a8c8a88bd117122cac5d98a090e0a54442d383628547045c112c00b05462f4208bc7b50f3a1dc408b856700160654283960d22a2487418586ab0d4211acb95897303d20a0c32581bf178a0b8c5e88af10db629da0cac00b044a2f420c9c38917122cac5d98a0916ca169c1db9511032a064c5228119073e2ac2151cb8916562e9c5d98a090b360edc608422597122cac5d38bb30b362bc41d88c1083db002c5e8410196560ed453b40aba2961a02044c0252d5d016e37095f0807b171c2c986008017002c01e805b0f720084112405b83da1ec4005803d0112159c2b481ed05460f643078611255e5294ba0852b0eea1e7402d9151015634745b08d20815700f4044800b0ace15a40f682a30c1e184495797410eea1e7429594a507b2016c8a880210602216c16780ab018a040202dc00507c2183c3088613083a016c5ed976d27d653f202dc00507c22af401b8db51b5e35b46528d171b46092c0a98477019a016a151c00507c21a9434a879d094107b601e860f001618442b392af011200141f097410d4a07b41ec85c1243a132c6e08daf19525cf44ec41ed800a0f849ea8c16820307b4002860f0c2204042fe847114b904060028ca91b7e364c239810083db34842628dc08157183c3088db516c236ba044c03d0016022405580210f620892055c00b007a1c748f5871f0f7215a448483a3247e323a044c00b089200f407c800507c21a543da879d27aa158201ec0ab007a1e0c04486ed0f3a045c3cd91512ca102263db803d0e7615a42b380ab0f060d2c00582a30de20ce402480eb05920b340628aff0f36022439b84c90a9a1c8428581ec86731bc426787b3009e0bfc1d042a3815612148a8817700160d2c01e80ab294a121439d83010546454406181dc854745440bb83c5096902ae01e878300161214055822506720a743db86ef157e045c4979650815700f43c18097090a002ca52834b01560f642158c8484071bacb2840ab8ad2159c01e834b00161b2c0be80ab05360a543d382a2815715a401e817d0d96159c3c1834b0016128c4228255067a2bfc055876f00ba0e84101893110d9128e15194b723ae009ca8595ae890b1e7401e4339a6fa50142ba42a597de2ee2151c485094d00f601e8cb7054a00f41a5800b0f6a1eb419c82a287d7104c0174101834a040219cd26f059e4932152c03d196e002c152956704b600f4062830119be01243da8785079e025c6cd42a5807a0d2c151c3a30e7e1ed43d687850f650a0e32583ea807b0d2c005803d05460e9414e82950536045c3dc8cb90c620a0caeb85c10b0e542c25242a3807a05da145c1692469089633994e3244e15d201ec22500161ed43c280970516337c1808c61281e17041ec834b0546394401e8c8485471ed43c2829d0f5a336c1d183470e420c5c8f589992d29090e12184dd09be2f72145c34b00161ed465c8abf06020a6c251800b0f6a) (ReplayFast.packedGroup 6 0x154c1cb811905de42249c58f2296c32ba45b08b8097bb3e845724bdb94d602ac5524bbb872228f25bac069290d2d9e51e83912d662ba25b1c2ef14d90a1635b82ef04ca0a125b0c01517512d3e2d891e8912719846a8483390662d9a324c60b1125093e127825d2bc908ae139822a881f1ba4207866b0c9120ceb7c8b588c7b0ec4579415d82ba51721adc311267220cc1ad451391861b4c32d961b0c7a085c1ff8512938f0ec457443a7855a0e9a3afc30f0ebd266e87690e90a5e3e8a060c30f018123869a48a9c82f311dc0bc478ba4f22bda399c7310e662a922d9c7310b661e2a055c38d01551d7e08c924e822b45fc08a40a381461d7c46dc7b10b390ca61868328910b5a7444282868ebf028c46d8bb7164a2afc5388aeb24f248c44828d19170518ae44286f881631b3c05884a48c3f0ed430f40ed8b362e0a051cb251772028c5c1859b138d028e0518bb880a31cd402840a3972603b405187b50e7618ac2db875f133616dc3c180212342515c5f58b732cca1e045c18aab176213f4187873911c118ae3158a3f0722266a315c0a30f6a0a94315497d97d62c1463d8583133118ae366802104da2eec1ba875123ba25f448786eb176618ac5af8b7306af1ad41ab497d97662d7c5b98bb108565c9a051c59d17261ed40518a710ea225f41dd85b723ba242c8a4873b0ebe274693c8aea814729c41e283bb0146274418089dd212e2e0c84d852d0a5e424c7c795872976424428e8f2493a31d441dd897d169e477448788c317062bac27e89d1175e4d2498c865125122ec25a7c751135e2aaa477c8ef0d1249fa29dc7810a75249eba48675124e112c2674b0b8e7a5202051c0a30609277661b8bb2938f2ecc36a8ba124fe2e4a055c3b5015623f2226c4fd023211324cdcc6d176525f636a937a91b72edc1ca8b248ebf0e241c88fad147d043691889050ebd028e05180091765028e69d88db1382043419d8309060e1cec0518bfd0d9a00843c181dd2ca20b44b8849779a3e33940bf8caa91b7028c0868bfd0b7a13ec91f8bf90d1640c47b693d5030243ea3eac97d21751a1616383c4814725dc0b8810d17fa1ed43b489c1067648fc18383090d9a09b45dd86851f5a028c31584748d0b1e1c2c382c705a6236a315cb93177217845b9410d8f6a04343158bfd13821cec3c1923f08ea19140108c628c5704345fc43d581020774322410d821a25dc0b887b50e761e0c91f89c110322ff43b8847527be2a042db93cf0d96162c4b983d508923004342856d28aa057c4e344758d161e74222c62b13b904364bb81710f6a1cec3c1923f138220645fe8771021a51cc4b98475279e1b2c230858b07aa1124600856d28aa057c4e381c10d0a0eec72843d588c2122422283d48c3f53cc8a5899a88eb48fc9ef91472bbe247c6048c850c3e1bdc63c8c3f17fe0f942d884751caa05fc7ab410d92ee05c43c1923f13822ff42c6879d0b6e4dd49ef830b06d227048a3854f17262ee45d98b5f17061d4427e85e10efa1f545b98baf2c224b1461b84451af204324e3c3c5038925de1c589c7128118ae4bb8e13030237b2253d0c116163eca1eac4610b0a14341ea83f9255a18ac25348e18c1a2384af9874f18bd22ce6bb8cc91ac2340c09e88b296733b3485d8fab211a04f48354b0b86a641c209ec0d702792c1e15f82c120b52c0e34e81d109ad2c062158bb28b3f31bc2cf8bfe95031e1c34c86a108c256d24f4ca8109dd145e4f485ed0a2d2bfe4218c451e092b4e215938c958f1cfcb554a9f800a0f8460b4a95959e2ef4b828bcc832b06548404a91880a0ccc15441959c7e42cc86c8f3d032a4112545cb1f0aa22c82543cb8d0aa22e72541c25704192a066969657280d297e03a93d88f53377c3d48e1694bb09743bc46a98d522e322fdc7110ef102be05788bb141d145e2fd90b0817313348d984ce800f145c05c80071c1529468468ecd057a41aa526c7a70f6928ae3b5815d2ad9187630e8b9f0b962df2514cc491ced288e76a8fb30336403a364c08118a50ba61748d4a8a37273c62f8a230bc6309a28cc6c917e50ba687185190a363cfa14bc733061e48520abc29716c5000e0a5815680030ba400087bf0fbe000c9d9449981e612648db415782ae3dda06ac0d51fc63a647f88f7f027a3f4a513c153028e3e6a24cd3130931285e6bc96508bf742bc2fd8fe693d342c485685f51fc923b64f488ec942b1b2cb1f4a13945628cc1cb8a9e94231d9c39149ed84220aa2385c0f327bd090e038870a8483090c12040e19c7637e41a98e2081ab27b407080d51d6527b67f180d71d3127a64f485f50bda40324f4d10f0be2402a4f0c1491efd0b96221843d07bd08ae11582e493b32ebc5c183e516bd274e22a859f25dd274639a860b0f022434470831115d512d626484b4938b14143f749ab8b9a5d0a422c845156247e4488948893531b5493f495fabd22b9a4adc73716fe15745cd492fa7220e4451344a389c2168c56144a189461282476d00f222217ec889484595524afc55047a78d5e1eda3c9c5a70b562d623c6d6b70c011dbe5cd970116fd1cde2ab855117151c0e1218c7c8d731ccc97a46a9873a28e2164c36f05911a5e3818a49072e2ad226eca5f14620e7459744b589ba12d42fa85f72251137681590310be64092264c4dd0991095612a91428c63)))) (q (q (ReplayFast.packedGroup 6 0x11ee58e8b7916da0054571434b86961ec405a434b82f2028c5518b7d16da1ce408c8ac516ed02d605a8aa7016a0d2c55a439b89be22521a5c0a30696172c2d680b507362abc3aa840108f62aa429b8b3688f702d40bc80a307462a741ca90ed1ad2246c2118421227243e4038807505ca076c21dd0f30bfe400a1cdc0b50f6a20a454e8a970756453c552434b82f22a8c05ac34b173a028c2d687b5157e2c845368b990d6602d457343298b4e1544194434b869610ec3da83a31b222f3c05185cb00122a1c87c434b81460d2c47f887f077e2e241d1843b02f2028c1a58901118e0e6c2d685cb0f6a1b5c35984df10a623ec3f487b905da071c328839b0f0a43ec17a8d8b09de297c24b9417088910ee0bc8b7b02f2028c1a588ff10fe0efc5b642f989b621ac90d40d78b2a15ea023d48912221f1c48788c710e621bc37085cd0b5611eca3d87f305f24a6490b913f243610cc023824901ae1564a7d439785de1fa21acc5950bad0ca63c683be861b0a8c58e417982f210ec1d4417982f210ec0518329072e169c2ca830d078248f45c0430d82f2028c21d868306520e5c2d3830d0b1a0e849c887e3102a28e2186c1790876028c19483970b4e2e2c186882906b10ca65738b9b0e9a0d84396832914da0f044148b971732144c3b1432995ce2c841b0838d24f20eb433f884706522e5a1cbc17908761a0c1b980a30dda0e5c3a585570e5a1af437e88290aa60e849c8875f0a660d8485d90b70b8600245d3475fa9aa5844b5c843d245251e22a9c6bd02f210ec34183970aa6028a380c2ef2c151bf635e817908761a0c1cb80a30782154e2ab939107420dcc1828d871b0642dc5f9875f0aa51af60bc843b0d060e5c1868d6a8a772e94537430d82f2028c21d83c1061a0d6643a84650e5a196c8ec88f111d6230c43e83bf14d65a74572430d82f20f041d5868300421b34396874b0876028c28a8533061a00245958359174d14ce5748adb06b30e3429d430d8e5a155c3a58373061a0d843b28d731ade434447588e90b86237c418853306b11456b9286ed0f0a119c356826f1982255a1cbc0a315e60c3437e8a47072e2cb413386bd0a2a0dfa37ecaf3165a0e3435e927914f20f0406295a704da4d9c414846726ca0bf456482308d7b211c43f83bf17150fee134839507f5144e28988f08d071ee421dc1790f62028cb29843b156a2a745588a9714ae1a062d68395089b043493c443b82f21bb43d783ab0f62594c051843b173a2c8453685ad107110ee2c0843b16562f3c41c8a76887716046c8843b061e1a041bf88fd0d0629ec535855108991a06423923110fe24141df8d33171910ee2c08d91165e2c7c545843a8a77165429d466d8aae43e43ce91348a771414187853a822f2e6c396895b022e2dfa2bed391125e2a72292d72f174d11f65a389af151905e60bc87b688771acc226432592be2c820bcc17908762e6423e8b910146171c2ca86d5154e2dfc5fb873914a62b9a0bcc525014610ec23e81790f6a1b2c1d087a70b1a15f45d38ab11656284c192457d8b9a1b54a44857d24fe2aa22bec90d10fe242c9c883bf163e15ec5c045378aa22a92292c0a3087611f40bc87b508ba569c2e687510a6e19b45548ab10b2a26a223ec1790a4a11f40bc845d08761ed4b5c95a712de0e245ff8b2114da187c3a78b9688fb05e423e85258f6a0e84b5c447d814610ec2e6875102f211743da96b92b4e0e2429b866d153a457c52b43b59b222a741ca8ab4864b0c3c47741798876028c19280c702f22e445ad8b990b8e0ed42b78ae6876b15f44854179864a10ec051884502f24e4423e8b2b174e29141da8b6488fb031c36a89d324fe2d9a0bcc0c704ee11f45958ba7071a05e223ec5cd0ea2031c36a948913a6243c48880ab24fe231c3e3897112ea2d74a3d96d109c2092430086050aaa15640e694fa876b0c3c23e43258876028c19283b517322a9c51d8b212722257a1dac3a10b9a1a0437894d52c22021421e882320aa0494222432588ce10ec05187b50e76569c3408b21154e2d6c5cc8a6d16fe0e342d586d5076a09a438081190e721e94383882b10f623441928525136e51ea340c7510b9a14dc2d3866d15622b04550466d8b9a1d4408c83bf0e7221ec562913b16561a0453b453797b62c7a1f9c73d0cda0fca296c52d0a6e3e9a21dcab701462e7c21d8b8f077e21ec8b68a4b072e2cc41878267070910ee5fc8b31156e0c3c1c68781173e1e0c1c580a317a21e2c5d685950a0a170c35e857b29b20eac469889b1132227c4379231070a5a0434186890d1e29f4062945726ce2dac17684e108f21bf41f08651185210ea3c5cbf916622adc1c68b9f0146119c5c795a7077e29f443d916d0f1514ee29d94d89803422c09e906897ff1b3c0b8816f08ce1e1c37491a704de25cc4ab8585082a2cec24784cc97f32adc0518bd50b5a2e7c9a188ff10fe0efc5c743db87b6108a40ad64717122a94535881517092fde28284ff16fd2fce5528b8b06c22b92313c62722252fbe1778a6a97cf2f9c79b8ff302fe38f25f3d2cf0306061c6ee435997c20d645744be39c6a4a9c7f54ba597c22aa45d38ae9175219ec5d248858cb622125f0caa915d20d845d4443b95ee1d6455b843b1785045e08c811693a72cac59189d31635154e18083a1165a28c45308a9d1656) (ReplayFast.packedGroup 6 0x3ea204ec047013a01940918329008e0274032812301b501963768d6b08ce06fc0e084d3277e01943d8949b263d01968a88d6b03821bb423384d3037e4efc26b817102de5cac4a085070f0a1ee4b548769092a123c032899e8247011c04e86ed0a6e2afc3c281230f62073c564966b02ae1e5c3cd83a1004259420abc0e30fc619c40ab41cf81c61ec41b986ed0f0a1e743cc87952ca2183c38e802114322b62091cd910f72011c04e83a31ad614dc3c280e30b7a30140df80810bad027604e8329013a036e55f8a57152e2ad45588a9d0e661acc1fd409d8a6e011c55f878501b61ec40718425039e1eb40df809d0f2e1e6c1d0802104320a44b2881230a0e48744cf94e3267e1fc43558a810e1102763f18c050102048ca719737267e0c1c9ef864529363eb40348ac9013a542c14641cf884a011c07180db0f620dcc55f88292d1614ec0e78bf3013647442e29730839f08f42cd81ce884b011c07180db0f620dcc29b8abf0f0a1e743cc8795084a1eb40e0859f08522fcc04d855b02320e347368f47095612ccb9b8f408b3f184410c829126ea259431989a6884b036c3ce804701c61ec41b98537157e20a42128135037a10a45f9809b0232167ca62973702fa596c7af8bf5258a2a547b3459f823212ac1c6855b965a0d8456d44ab9dfa3d1c7a185f50c7e2ed2214c1cf02323cbc7358f391df606146ee8c711e6617dc2598b72884b20a455f965d00e2538c7a7432195a62c0211ed507039f29ac5728b8b170e19ec5c44157952a35f204dc09b16f1048e2a393bf2855038e0928123271604ca06dc537008e54e42cf8137037e036cb4583a302f6020460240db808e14dc3dc859f037e1ebc34e8829037a04d409b804b2a721d6c55f87850f4214ac0cc858d0b7a17042c2857708de0e8c6c880e327de31842b387690ee233f44cf881d2a96349c3ea81270d82032406d84971a622cf42fb84290bd6228c4318d7081b71b0434e84ab17c6272c3d480db13d208f47fd817f086623948d440e382e215dc2c280470f5e1a8c34988292a7214dc55f87850f4214ac0cc854523820c8424b855b184a18f4212876b02ae1f543608d310a3e038c2fb85eb1142073a2b1c4350ac5156e3b3844119fd10964bc91c12a721d6c612863d0e4a1dac695803b0d061094038855b230d10964bc841d005a1092341cd2b00de09842adc64503de09dc341855b1fba331c843468397622bac5d78bb3137e29c22adc80127762bf42ad8a510cff17d42f98ffc8ab729ac494855b29f5109603c8211014210943ea86c11a6217dc4ee463d99fa1de4bb7841c8643470434e8445095627a4a0a843d06d235e41b8841d13ba2f8c016820d0d8217d4190459f8f7214dca9c80470f0a167c1d18d91180a02042eb8507243a05bc9df854d087e1da43b88d132541175e27d8ac902f6362400f82910ed224d22cfc7850b7a16140b793bf0a9a10fc3b4877119fa344c20e45378a6e06d46b5457b8d9602d47c64537836a011c41485370f625084a5f81b11e9d14de414978d157e503c08d87b9046606c402387af105206642a9940b002e35e434b85368adb3cdc7ce8ebf219e006cb3c428b8516167a190cf4306424122053c829014e3d3a2a9c54b1e9e151c220962e8a6f1d6c3d786a10d2614ac29b85072d164efc67085c1266a4a5a29bc5bd09f63ea4834826b217114c687c85311f5514cea5a8eac8887110c10e405381e2014c24644c980de264a25cd74929be076a243c16b0ad9115e22b84c90751115e26c84b50f3a400c2f98ffe875340943ce8ffc82f342ec94790b6822f017440540b59046326a056d23b22c5011e05180b5008e045c5cd87b1008e2e640bc8b6f09be0ea45c885950b8a02d408b8b9b0e761b5c22b8aa70f062e7c5bf8119253613d444d92110e9e21cc4538b97097a12e43028611015a0ffc0e3961723a2121c7af411781461d6c0bc804716de0ea45c88457154e17142ca8116890f31c423a43a9808e02d405183a917361ec40238aa716fe046405185a702f202d430e84870b6e54e47b644878146011c5cc8179154e2dfc08c85a716de137c1d480b509de14cc3ce8047154e2dfc08c80b517361cec3c184871b02585c7a04533aa723d8a1d4c75b008e02d40bc8aa716de2e6426f830512b62dfc2d383a921de121e1c68b208753297c27781250b6e20921acc5ab0b4e2f7a1a5c34b17ae138460a434b89be4dfa191ce0f031a3c12023c323008e02d4194c7b107510c8e02380b50f620c8c051834b0b961cdc24383290b2a0d644d692111712229c26f91988653172c5d38b8109be0ca2243cb8b135a2ea2191c04701460d2c05a81790f62172c1828737064613bc569912a86471cdc2e58dbb0f0611842db95392d7244d47b583a10b4e06345c58b891cbe1cb49748b870dce0c8a023c047156e0d2c0518aa50b4e2ac4055c4df1585011e1a580a3008e02ac1df887b22762f4c3a389870c7a2cb2055cb8b17ba2c7a023c0a30696011c0558551077e26b443d8487175902ae5c78b810dc2275a023c0a30696172c02383bf10f644ec8f6832909be2f42023c0b50e76028c1a585cb171e2c7c3a8830f071a2f6c0558047279e0e845c491ed2342137c4858b8722924fa43478384808f028c1a58b59008e2e2217cc5ab05f1144e7b4902b02fe39721a5c1790696)) (q (ReplayFast.packedGroup 6 0x1f6019858702de04c42c68047013a01f4041815129361e643ca95390f6e5cac05e8acd0246011c4a0960d0632552ca1c830124260c8205ed72b0a0e2504b0687870a8e151418c954b026a561c0f594390c6e4b743568779224e190c95740838066011c04e81510f2a020c2a9972b0ace1dc44a0960d017a141c0df854d02de53243c38cfd06320f140f596a72bc2107205ec03302a21e5402385532e562504b0680830ee21dd4a9c807d02de04c404e87ab2a965324432826105c202f42cf408380660544a9c87950f3201f40b78131008e141c04e972b128258342a38665299206f40df82e1010507761c6812280fb027403e4137887210cc80a4131808e00cc2a9972b0262005c4a087692c1a02740b783192a961ed4a4d879928724532098c047006602743da85070a8e04dcb95894129361e743cc8795229a4f7cb0680f10cc9015614982a70d5900ce0198be900a901666408bcc80ab027402c803300aa1ed452681b10d9a1b2c9c287e328420ff405a811b042a53a434d86932f1a06d40d982e70af615f45648195045a22ec1aa411d805e24c4b3f40ed83da0fac26740998a96013c49a4055aa3200cc0238553002e02743da873b00b204743da879b0362151c38e854b2f1a046c08b8055071206640da81b32ca210b456484c30de208b4a07809901da29dc3fb823f14b632342b690d2823b00ccbc680470aa6005c04e87b50f3601540d883d10a8e18442cd85470a165a52076d0991da642fc7d8813d20dd00ce0198059013a1ed43db87830e7603b452685990d2a1b2c602882325a103b6a9c8047013a1edc00b87b50f361cec3c1803300b20e8428f8021011a023c0408219023a03b456484ef10b212a407c82ad19ea13243bc411d874206fc3458e5108fa569c43240ed8986152a020c351026100ce020803300b202743da87b7149a16643c1873b0d2a1b34602867325a1010604e87b70f6a1e5c3c1811d006602743da87b7008e005c3cd87830082096c07681dd0a8e147c38e808f0d09077602380330082096c076809d0f6a1e5cb8881c503ba5372076c13506e10106023809d00661edc00b87b50f361e5c3c18779008206fc0b685470a960e8438e84410a75010602c8033013a1ed43cb87b7008e005c02087790f061a2c23e862501da5a242a5840d082610641fa830119be4c8495740ed837a133c42d89e30a85010614d88bd14ba4be2019c059008200cca9c8c048067154c019809d00aa1ed439d811c8067027402385eb00b212d402080590aa603b43ad891f190a00cc3b98c090dee1772019c4b5008e14ac6428513086a053c63281990ac6223444580331e0e1fac0de88f7079d17ae00b87b68bbb12d45d9404180b2027402085998f6a293436686cb22990106040809d0a3e1ed2019c14f10023fcc78390251fca40ac74d8247006610d40204553813a1eda29dc3c505a20bfc00f96948a3f1e5c0ee83a088af4b1c47b4387870e34e2217cf831fce3fd47eb813d1d390dde2f98fe28297311457f814b1dcd05560aa8457225a10cc88d404180820dda0aac435085d053e28f8afd029d000e0aa8002884b10947bc448da1ba006c7cf4225844a0eec4c184e116aa0eb4549435582ae0d545898afb15361f9c517442d810210b202cc0590b75053e7f8814f02a63c12217c42f086e4482218c3772c7210c488f4457886210e488f43fb87f64222120c2411ffd10b65648935026e05ea1e8cf4f2ede154a041c3c506021eac4a8836880b302743da87830f2a020c02c80812c021a7401088a50c890166041845d008e02743da879d01c61e543cc878300b20f4437895a72ca215f4aab8d0e87a3011c04e87b50f3a038c02c820c863b5d143eb96e2841b0f1443287aa80b3020c04e87b50f2a1e643c181b50366016437883d12ca1016604e87b7008e1ed43ce87990f2a020c0da81b1159206ccbc6811b01c61e0c3ad8199281e59ac02c89c3142d01661198ac90afa083459c831d10ca01641d490b2863b115c18e438d888a0e342fb85f31c1e062c7824083813a1ed43ca87990f06020c1018083008e02743da87830f2a1234040842d01021914038805d0a7606fc0348ac9083a166229dd17701020f444f193748107011c04e87b70f6a1e0c3cc8795091a020c04093a50a75175e5758bb9174257ec5b9459f8ad2159c03c459b8a96190cb17455b8cd2309229dc06915920f1434f4083a816020a101c6110405123604e80470f6e1ed43ce80e30f061e643ca848d08fa1112246c11b284206d40d981b1043a2a7c5649651091a472437582e1294a3d3a246d421043a2a7cb28811b281e35e454f8069159259441ec820d0de656a41fc447d8fb2177222bc9dd0fae5d145e285c70e9e11f21c6c4570bfe4eea099caab071a2c92041d4210236045c0779175285204cc09a87790a8e152c7a796fd0a12190c041848d0c0e563a0a8c09d0f6905360a68efd02a23ffa0a6c155029a3d0a29bcce71eed048e09184ab9bc220ea0e7d0b51f4a421c0e78ec68853215c77d44259dd605fc6fa43fba16e3e9c764813d20cd0ea67618f9f027a418a194c2bf1d41048e7a081230751047608e812527162734b0b425184a24722146c069083a10f48e083d90fba2a7a120cf4302fe391211ec26f1261073e09e906482af0904381412382fe390a06dcecb1802) (q (ReplayFast.packedGroup 6 0xe4c1f640d38c1e184425c408b8d4e183c34a82ad2eb22902021c4731959003e683976d2ec62902003c00507c21a5430a8257228500060218001000e1c7c30786150eea52940458343001e10140a9408b8002011601981d48087001c00b8bfd0001003e000940b000d000600780010d4a1c7434a80432ad231c435781df1b1234740c08ce28087000400386a50e3a005c02183d101e6162c02280210f6245dc2138b031009011600380010892005c02184870e3e30841e840438f3a16f40038017008620644a04043800e1dc43ba86110c26005caf1871f266e0e8c1a387b500121404102950f10c254445d940119b7e36bc2fb8d1c80030004007d23f000d000602280070d3a1c7438f87170c2218543098711000200cc007801723d6159cab483450592124ca5e80e70f660a0a007c001008a001c00283e10d4a1a5430886132bc6028c007956907a225dc25287750f3a16fc4a0804b009a21842fb83f6801f000401980070e3e183c30a80810eea0d141508346800300141f08045157a001c3ad80370e3a1a9c34a86110c26000400b91eb0ace15a4ab484930022153420e885b06f6039c8bb8c97056a0bf413b82372356554c0218257028e321ca7d88872389000600283e1008a2af400380370e3e184430995e30cce0004ab483d112ee4cdc4e78011071600243ba879d0746051c1d2834704ee2024102950f0c2e2184aa38af1104e022c17d88868003001c33386110c26578c022871f27a21dd4249800107161ec4610833b0e3e0d1430786152a1e08442454001aa4e051c008800507c22af4304860f0c22273c68f8ce51b6635dc6d48dc31992340c258824b033600040078535143a287c1a68619059901163b88007800e034c04a80d3000e00141f086a50e3a1a9c30786950c22184c38880450ef2558ca14807101d203bc07a933503aa216c1568033083a0cdc2a294bb0146176c1a58ca51b6a34bc1408d80808b034c003800507c21a9438e86950ee607540198045094a53942a380a30c22184caca94e5022e176c1ac8db91b7e17cc6d741178e3e183c30a85c100421e744de40d3800e00141f086a70e3e1a54022836501a617ec08b865908961ddc037807304b215841568125044e0d0a08bc00507c21a9438e86952aa2129442d96fd0a8a028c09d85db1442303c5f685e92ea232c40cf8cc881a731a400340458986001e34e871d0d4e1c7c00380450bf607540cc8033036206d40d9825f068e195c2a387af05d6196440488b310b6045c4a08804808b001c00283e10d4a1c7434a86110c2650a4038805d01d203dc99a885b083a15140ea84e7014625042ed80c70b760d2c6d74007800a1a9438e80070b160f44218849307d6151c01084fb19c636fc68e8d010a3a17d42978c2e800f1c44022956903e21e742de82210ef2001c2af951712824b82003c0452ad21c440f8879d04421de42e08977000a00dc1f0869d0d4a1a9c34a86110c2a074449080d30f6a1ebc280803f0746004401c85db06da0cd4a5e82ad157252ac56883070f9e0ad464c87df172627fc0e485d3000e32c2110c6a70e3e1a543bb865904be09641d341f1808a55a400283e10d4a1a542528406808b1d6c38e86110c2607c424995510a8e00e405182212b2a108c256885b13ca0decaac846f0f6a35ac16d85490089088638e84930a8e554400283e10d3a1a943078c33099a176c9e88c5b136630bc60783e3044217a407e8cc3199232fc6578ad5198907c60f88021002514ee19a82ac8987130c4c744319392346a022c043002200141f08abd006e56ac6d693a70861010e022804319d914ce031805d09f113ae27684eb12fd147e08488ce8a3331dc5da44c3803e017c08f443b9cce062c6e341538236083a0a4c06300c2241a0a3c1471a1a05246744147828e054c6784435849a1904116442dae122de21dccae309be2bc21d9c3b907662b72214c73f28b91036b7d864104e90ff64f8857f13ed0fd638d810f2d290fae00283e1229a568c48943d78b4e29aa1e8d4fd0ff90ce67b1818b1cb1085619c82150fb50ea67f683531f9d0e362a88b0886ab125c27740038006289c4f08ff0865318443c3846727050b9e0058008826304c429942a792d6062c6ff429ba9c64f7a149c7c327164efa147c2e110c905fe7a08e4302fe3ff212dcf3104b63c92130cdcd1c3e37dc09e8e3684b73bb4737813d1e3509161eb854681e303c402995b4847f091430d42259eda062c7304215830e060c6e2419592825154406415197c656cc2148fea8297219405e413185760ca205ed0b30752420204ed06321020af47614083a77619fc21d407d809e0f4c4ab40479c3a3c640bf8fcc8073210c0a54033813a011c01987870a0e00e48a8921d240213bc34c86ab0d421a940b7807d0f6a1edc526873b23ae005cb06854729921f0c0d881bd037e0bac72884b5077501f60198047007205bc90e86a50d3248048a884ef0a0e02743da87b7149a5cac39d83a1002e15144b9960d0a8e53240d881bd037e0b8425a958707761464277832113b2440201cc0470066141c03e81b1007252942a3403980fa06c40d98be9036a00cc0b78131008e141c3c3809d0332045c3da87b7023650844a0949b0f3a1e5482a828f0a8e5834a348771258a00e451a857d032a532417081cf11760892020c1490081) (ReplayFast.packedGroup 6 0x4141a341d7964a32dc1e08a610db22cbc3598adb0b5213840eb8b290b421be43288d43269200ca2d0c8d511a623043e0940d2512217c593865111c1075e27085a914c21b6435986ed2aea2c9c98a890111fe231c43f86f90ca24ddc59081d7163d14c62e18530874f040c1d34397873a0e5a1b0caa715ce0d845cd44bd9652200c3288c291a8502ce2f386e1016612f22bcc5c71136243c40385788b3710f4a174599810e22722c0cb25112e2ee2223d3232692111c3b89484866718a43e283328aff538c00b89c08af70cc414b4575821206c4992456d85224fe2258c56d1d82433425890c68adb15b475d84af1d7915b62598cf28ad7168474445638bfe43422afc5f70bea43222a9c26505de1f822a4c6d90cb618acb4e45438dd247fc14c91fd13e5004600886210e0e1c348fc89190d1e1a1cb51453587621d4c31091f912321a3c343884d0b6914c62ca92768a5b005c3bc43bd99260ef41d78b3085ab1bc437591c0824b3ee4866835320ed03c616a925c80a703c402981248a3310f4b244449889215d228bd2df2c511456436873d0c6a531cb1482fd0b7111e623783e12b0e11e4228850189ae30d426644bd897a21cc9b644f18cfa2c3c9e644e78d261b143cd91b5069112e625c8a6a899709c430344718e621cbc6234213842611c2261c73f28d5130643a8bc68977271c59144b994c2296400a8a78894b1dcc4aa4499a9760d121cbc6d9072d124e4198b1a8923021c248448b933614b4298448784c60a62109c5e5042511c65cf85e316f908ae3d5822b08890fd692a8b6a800300041fa4429800210a2029c00100a503c600080f080ab000402a415d8002057221fc0010a2902c600080b0887700044f44439800228aa199c001066510ce0008ac688630004a2a4427800228420ffc00103fd108e0008bfa8837000424c43d980020f62202c0012951100e0009692858f000416343f7800256d21f6c00119b50fae000965880af000402b43e38002359a1eac0012ca10f46000894c876f00044cf43a780025a521c9c00113290e3e00084ba85130004144438b8002465204bc001012d0dee000960c86cb0004b41435980025bc21a6c00126e90866000821886970004b2b433b8002515a0b1c00102c50cde00084c085a70004169429180020a4218fc0012a390bf6000950285f700048de42eb8002150a16ac00128b50b3600087f485430004a2c429f8002518214ec00128bd0416000810485330004356429780021c8a145cb6116450a0e328866101262c9a12fcb79110a29a212bc42d15c5093e1d7914e8473584420184ce846f4d241058773068108ae0d58424827704ec3d542219d723a8c1a98e80836f10e40db42138bce2dba107c12924163e0a0fdcc4b28a507e651495bc83e307c4ae681a3033e3a120f8d329205904ee09d844483bf2e2c08c8ab282cb05fc0b289ca83a30924a7d419b88ce58b20b5c3951655059637b836882a72fbc51c414996c628ea0a3c001053a0b1a0a1c8291ad60a6209dc1a5035a04b621d8e90824b0a7cad8411780de093a07fc38f052d03a62a7851681a707b431740cd8b9e15aa045c6eb0455010e2db8a14806f1c544ea4021863e29fa008c5950fdd001e1db8aac800b16544c54001804200dc0088007000200141f086a50e3a1a5438881250f3e502ca1184a90b16002c1454021802200dc0fc94210c1e0004308811b0cee00840458117016a4e146de8db50bf2010a045c011000e00141f0869d0c22244c466942f10ba563c8bb9517231500de0458007019a370400894a5024a004430786150042046ca05820f006d033611c808b81d24f2c008c0d3000e00141f0808b1226004446680f30e2203341ea84fa819b001c096408b8022045c008813b000e000400283e10c1e185418294e3267e051c690808b1b6a1124278857522a205940b584cb004230ec10991e318a1022e000800508e217f44334037800e00141f0973d011500460038d1d019a04ec000830529c64cfc295803700f2112400086110c1e001c99f81471b82004428c4037800a001c0a38dc1086600dc3088615028605940b5815f19c635d468080ff0496203c1a98760828f0004bad413b800a0f840038149119a0004308860f027614644d281470042568a0a3c0010c22183c09d85190b02051a0a4c13b028e045e00086110c1e14642d585a7022d051e00380010c22183c09d95050a3104ee0a380071289045e000860f0c222f92074c0010c22183c3388007000a36e46e08ce30a3a045a069c0010292013c026804b0e3a183c30891eb0836176c4dd89b3136a26e432a902f2f09010e00080051362010c4334007824a0084003813b00021c7c307861502360754107932d068600ca007c0770f79001e00381470002183c3088a951a4240bc2ce4007800e000438e83052a5a10fca72854c800f003c09d812501a61c7c010800706920112069c0d3001f003c09d9568801f003c0748c38801f04ecab481470276003c00380e980420492007c14701d21c7c09d8345001e2b6400082d52ab903a609d8147000203a40fd800681d304ec38f8349010203a20a3c0012a4104ee0008968801f1a9c34a82ab000a0f84307800e800f1c7c3078615000e084a092c0010f71010e0218db4822f0004a994007800e0d12074c0010d4e5494aa0918681cf))))) (q (q (q (ReplayFast.packedGroup 6 0x3f8a0f4c12f0f62005405281e701ee01bc41483c100121bb43c2864b2c9209344f9822d097e191c0f487990f36130c051857d0941079e27c94410a31029600a86ed014a0f0406281e724522a3a0f3c0c507825a348938cf6818317b485240a584ca002405180a5018212d4a10863b19ed03062338699025e028c00480150dda1e1405a80c10f2e0f52060c79f03ce1282052c0a51ad5008e01183a1023e1032052c6ed002a04bc13280c10146065c00487b10f0a07ac25a80a50532140c13780330e7e0f52137c58b28e625cc38981e3038218dc26b8671087a0aca052c12f002a099405180090dda07ac25a88230f3612842be80a50f621e142c593eb0e420d141c98378814b028c00486ed002a07ac25a80a5087a0704ac04265825e1e5400a826508ce16ea132c6ed025e1e143cc82990066086413a8315069907ae05a94248183472c280406b99020524177806b0a490296a318069083d005609796530f6212e400a80a50066024c6b583ab10361adc09796530dda1d343d8873f0b3a21d42a9884911e2030458f82832485005605280931462005451c41e78e7e15f2052c12f0f62291c09787b12ca601646b583ab0dda0294365878508ba0a6413180930d6e2f1c5968a790fc22124060c39124f1029609787b1014a03041c88b2c818304bc3d88a46814b04bc3d88b2d025e1ec40498abf14f201641614093aca600cc0978ae5014a2b842d88af10d6a296436c87b115e61cfc2ce8d4d018221e43628aef0126194437c88d511a621fc45b91f7228a56dc1328ae681832bcc5708ae525762bb2052caf1025e00cc06080a3014a1ec45798a5915ce2bbc57284d50cb623c496588c715d20a1c2db8beb1459045e2fb8376814b04bc37688a51052045c05293e701821b2c3d881e7087e07ac1c68ae483d7167413781ea859b0bdc1cf82cc84df2b9c2e18ae883d72bc42ce830507fe42bc5798ae715ca2ba49de872b0b1e59f443b88ab11d226820f3c12f014a1bb4365878508ba0a640468274814b04bc06086ed0d961e1422e8299114a1ec4016802903ce09bc0f180a503d6192c182859d081e108c3f1838915e212e4572895b145a169c38044238f0a103cb9286cb2b2e4c4c627440f8f2a16dc288829681831bb409786cb0f0a117414c8a4f025e1ec42ce812f032e1bb4a4d845d0f621e145788adb15e612e45778ae515d21e0430687490cb618fc26a84ff018223c44758a97118e579c39f8287061628b411e829687e75774991438d8c7e0e345da412f81fa2bc407e8b89081e03f41f98065174e04bc6b583ab2dd223e49a28b2a825f103c1f98abf01fa04bc2328d6b075629dc92f8b2b171220e418893a315622ef42238a44843f4c043c7412f957e03f42328a770dda229422e840f07e6019494f8d6b07562afc07e878503da065c097847116a2311c63f831104d213fc10f412f825e2cac5c496c71489103e07e8bce843f1b7c3ab821f27ee4d1c1ff881f2cbd0fce07e8bcf01fa2cac07e8b89173232dc07e83ab229e2bc2179c45d05e5045e08b830685e31cfc4a582968513423484485f51fb908a6367826f0531081e2fb9086814b0c0414483ed084602920f6d66b23fe10642078229197a04d494840518ca601420cbc049009e07b4b948532825f11744528207162903f607e86ed0f721ebc55f83ab025e2bd453d8269032e2f0401983f305e22f242da969f1092194441093492c3a29221f9c12f0066065c5e080fd0f722afc53d8af50dda00241f98b6903ea2924aba844d26910fce57a80330e7a2afc53d899d0dda22941f982c916161de4226cbc9072f1944b4f4207840e09c4137859f126d0bc620c9350832f1ac430580fd0f722afc0978a7b04d21b6457a899d176e1bb43d783ab0f021e1401982f1175616d4424884b11861a440cb91f9281a11445b4853117922e742a9966b0832292418a823d26d50bc60978abf14f603f40328b9d15ea1d6430583110f022e3439a84fd0e1e48c458c412f8dda1ebc1d58abf01fa1acc09782f10e5e0e5c52c85ad25690e5e39786b3157e0c44340863125e90bce3678298825f2afc07e8aeb14e2028c0328395025e1132178c6b30dda1ebc1d58abf01fa1e14178845d05e60c443408a73072e1b1c24342f38dda1acc3d783ab157e29641348395256651b2178c2f114b21b6417942f18d660c4417886890db20e5a178c3110d661a045398a67072e00cca3684e104ce24041788a24872f18c4a47946c86270e54980946c85e71acc52c8aed1a9a00cc2d6946d072e240451682f1918e52649a4423d8d9e0a64138823c84cb019457441d7894a4dda07ec7b9164a32dc1e083ab165e298407e8a3103ae2c9c3598a6115b62c7c98d946516522404410961c83af0bbc1328adb165e1bb43978851165216b447140fd964a32dc1e08a610db22cbc359877b15b625244a1894707561bb43c281d716361174367829904c609c413785a12aea10fcb3593e729662c9c5918b2107fe00bc30585930b8614143ac80fd262a1b8c48088ff06261f84348888905e20bcc22c845b0a721eec2ac85550f7d168622e8a610db22cbc3598adb165216845938d430e5e503445f88c111621f0446a876d2d861be41f0858d09b24e1a2d0c6ed0d9e1e1422e829904de09c4452894900660fcc39e93230592082c1f8802f1296) (ReplayFast.packedGroup 6 0x112c2768078864f2e4c2f28bb88607236c5db8bb30d660c0c17f8a0317060c9c592430397662c941c283950d661e2417f8a0314e2103c27d830315d5103e17f96250756115439f840e88ab0e54b3a83b70b1a0c2c3e6440f872a2bac55583110d710c661488318870b236c5db42ff97662afc5388b2511b62edc13480330d660e5408682ff2462241427d879085ff0e544e8410d8e7e141c1db82d7061648741c2858d02190bde2e58b9085570bfc13686cf12da0aac050820500f107b620c82f7292607b21fbc50f005d0d5e36a845508d2103c2bc4225844a43ea024c5c70bbe280a002c049000a2cba024c3f706ae012455f845b164101261fb87b106ae11bc02489db09de2cb4238912b0aae2c82238c3f700122caa024c78508e20f0400a88290d9a0b2c0248485873e00ca238c3f70f620d5c2378b2b165a2c844fb8adb09c200242ab812922563eec411813e87ef0d5c377878508de2afc1fb847f164611c42c88abf090a07540fb9030890b2afc3c286ef0b7611fe8a887950f320faa238cb230b9227da1fbc3f7157e0d5c4fb85d316390fde23784ef13b62afc3d883570dde1e14596846f163e168c2ae912f22561e743cc933129c6025c1fb812286af001446d8b4c800b2c942388b211656138423f85a90d7e1e24377846f0f72001458e84ef0ba61b5c58f8db112b2031c48083e110de231c1ab883d097a4594b6882791461001600291510f1211bc2e0400596561384002847f957e27da238cb250b521e2459584e1163e2564274855112062c743e3812f08b61802002cb2308aa0012234c5910b2e2e0a22dc5cf13ed090e04f824288b30a44467425d8e7e4d24105951504ba0aa2228c27108d20a620c7c18f2b4d113694d8acb018110fe463886f0d6a11fc37f809105da4da2031c0631fe23fbc2f98ff487df4c8caea83f32b0e0fbc2a696c50a89016e3be805a88473a642f98e9c867b141c16b833c881f164422a84e1166508263378209210500de20c803686ff0c441bf440d8d96100a178c10525a9007600e82f0847b007411e4401803a132a0cac01d03290f7600e859e823b007408e43a9803a1212164c01d05910e8600e83dc85ff007417f4397803a550a1c6c01d11cd0de600e89de86ef007459d4329803a242217bc01d09e50b5e00e8998859b00744b942b3803a1f22158c01d106d0a1e00e8956850700744a94275803a253a137c01d1295099600e917484bf007449f4243803a24ea0f8c01d126d07a600e8930832f007447a418f803a24b2092c01d125500be00e802e80f3007403c4117998e429208ac1151a0a0ea208ac5371ef5024e66390a880c7157c2b190cc80c3018488885ff221901862fa910880bf256c0f8405d8e7e0edc2de404f957e007c0978b7b163a29a457186b306262dca026c4610531007e00e80330f0a1ec400f88290dce0f0423d80150d9a0e7c17b82cd009e50e40268938809f007422e91a704520136a5984ca80973f9c08b8fe0803f007c3d880330f0a012c58e8b25165a005404986cd073e013453083c10092569a026d2e7163d012e025809315c5012e00f87b10066012c02684b9072e1ec49a48acf2d3d013600a825f146d012e019878507821bbc025801508f5012e366839f126611ec024c26d26ca0cec2348114803f1ec4260401d80ba063c00e87a100c1007600f801d12dd007e00f8049009e01742678960803f268c4c885e1003a01740f4805f009e0134025806303c2137c00f91230ae61dd43b88401024a193449e418f803a07a40f089910f6a00744b78049009e0174267818f0b9625820c7c01d00120124027805d099e258400fc05d009e012402584df031e15aa00ec01f003a5cac0bd405d83d224540cb805f00ba076cac6419780ba14cc03184f70486065c22e804f2dba0f12121c01f003a05ca0f5c097068907a600f801d033205ca0f3c19f1d2507860518a0283771ac4b4d41b9a2d21e8a0c7c49b22450186024804f099e017c02e804d00c2018c4bd896113465c943d88c6b1312265c4c8865b09be18e489284b71dbd014e13682ab05620b4402941078ee651da063c6bf28e25192060c6d72da502962e2925a810b141c3c3886c80d7043c0b94037806e58f40af9377020e1dc49bb4037a6ee05f429f850b0e264ddc8ff86e92c464a4401b84cd261e5cb434c892d03c218dcaff4037a5221c64389937723fe1ba4aff882308ba1b1c26b829905ae150a011d0bb216a17dc7f54015825e1ec423280330e7e04bc0118abf006e0054376808500ca35ac3d88785036a0f5456486c50f3659ac3388a95031d00de00a802300ca16ea011c0150dda008c01b94c10b76008c01b86ed298204bc052882907820c0400480150f62028c25a81b900d6031c5ad84e1214e030485440c78602031c7c990b10a5e42b2035c52500d6342a02bc5f30bf242c201bc023014a20a400481bb006e12d40514037814a20a40dd80c3004604bc1e097250012005437687850f3a1e643ca80a3010615f401b872106ca16ecb7d8328806f0a5c17883152965008e09787b1002a02940f3939d00e2208c41483c103d2090c01187850d8a1bb410c874107aa0d341948037063e1032011c12f0f62005405281e703d2090c36286ed10461d049ce879f00ae1e14376821910520f04011832881d303a485690af0be2)) (q (ReplayFast.packedGroup 6 0x12d414981c50f621a843cc81fd03f20b1c1e241fd8d4210220fcc293038a1ec40fc82dd078907e61498c69038a1ec464a8003033212d43ce93eb27da0e2c0fc80d50d925ae49ef41f9900218740fe41c182061d6c149803306361a8425a879d01061e643c181c1037a133453296b90b0a219463495590a8e11dc15a968905a6018c001842b0c3a396c0fc90a88527468c26684b50f2a1e743c181772d720a6c3d8845905250a6e01e80af03921bc41908705204d0a4e25a879d02ee16340ee8103269605cc04393bf009105d610c8175053107ae3ba81ea850b1494ba289c5090d09fe21894d5082a0a1a13cc103071907be330872924861f4c44988eb061607bc43e88830691094e9658398849300041a241fd885e17fc1b141f981ba09fc63941b78722035a089c11f069100c6124803101ba06dc447410d873a126207fc6f10431039e53e920301ce29d452c875323ba1b845348a710b9a171c53687f914dd039eb588a7680bf13641af85f70be63c12024c05f0091038e07b809508a9031e5838eab05763ada054c9ab1722171c5cf404383f206040c595ba807b280c0248a0d008627e44fe8a090e862404437803d0aa227fc05480c7140a148434696cd1401031e05480e713fa280c01e855113fe153c0248a0d14121d0c47c9211008619a49bb87b513f61e14b24929b2b0e104450092410a2902a602480a90f6900f64fe8049141a280c504874312061f1c47c913b008627e427084c30c02031c5078705291200f407189fe818f27f40248a0d140628243a189030f8e010c4fc88f92422240443780e7015203fc4fd80c725361a3493883e1140228144ff855b0a0e1a6416240ff93fa01245068a0314121d0c02184c313f2138405488290dce240443786bf08f203fc5028521109e28043fc89fe81ff0eac02189f9009227f450680e70cd230a44f383e713ed02a607389fd009228345018a090e862404463886f008627e427086bf0e62130c50388030ca2365c07f89fb0dda35ac23c83ab185202a44f340ff9406010c4fc89fd009228343a18901118e281c36996d11006365c328886f01ce1afc3bd84c3018e114c8b2960f07c209e461489e681cf01243dc40e3acde2802054c9f701ce0c444f84049940627f402489ff008627e42d88a091582044c5074091abae0072024c1d5008627e44fe85b11412138405489ef023201240718091140216ec8e88f631e0e1ec441185f508923da2048c09100ca13ba048cf031ec602442fa87b10f3a3d8414d812281233d9423a84ef0dda1dfa024c9fd015227bc08c804313f2282427086b503aa1e0c507804914020a4c04886c50e8203fc38284ef1ec903fe3fc8a0710f2282c0428291061603fc4f586f1080503fe28386db13e102464fe8119008627e450484e10b621e0c50292bb07ca120450589e70e761b341118f531eae3d6478084ef0f3a17d43f68f55052231c45668401055d012602189f913fa0d5c02480908153010c4fc8a0909c21ad44fe80a9141621e495d8a07140a1b143db873f0f061b9c1f540a98f62010c4fc84e113fa16c450786d513e21d4c1de89f723be316423484e3121e1a3c133838913d6279c052c6cd087d024646c8a048087282450189fd014a283c36a80a913fe1d442e6852929122834487890d0d96205c43f888922e60ffc07f8a0108c216dc3d383890b4e0efc56189ef09b22fac02189e70122279414289eb015613444fd40ff940627fc507858f24fd02a60528a0f13ee280c4fe80ff13de1ce408680a914010436052810d08fe2832086c9f7014a283c36585b70f4e0e2423489f081ff283c4fb8a030e7e03fc50089f1077a4ac41bd890b22921f043a18a0d0d964f3c2db9663073e099c4f340ff941e27dc501845b13e102a691c89f0814b280c4fe80a9091603fc0528a0081ff283435989f703fa094c07f810d13dd094e133826913ce0d2c4f540a5941a1d0c47c921111fe169439889f70f0213fc05289fb08ba35ac1298a072d4227c2245c9fd022727dc3d88840815302a450189ff0aa200242d381770f0a280c23085b7226a172c2c589fb02221bb420640a9940627fc2a88009141a1cc42d2874309d223fc4fd887f23a6044c245872703aa0e9487b8241002602a2245ca0d09d227ec359878513ee0cec4f5831313e10fee2e2828a8083091c0204225896612bc767418d844a3d1c0c68e4881c3122c24340d5800603541fd818501c238bc6fc8dd10ffe38820fcd5bd189239940cf81f885033de46f88f7d1f0a0a047b844cd80c2402c94e900e8997132c60e85c31829132e2e585c518a9065e8938196898728342d789f882730e249e78138897f0ec4188875309e100de20c80370a9511fe3c487b480cb1bb43c2806508fd11de595847717a112f60d981d4894b419484382bd1d8d126e838909b057a3b521efc50d07bd121e0a48b98818f16bc06344718dce193a234c3b10fa1100e4928402847b1c6411e40118b8e004222dc5c70a690bfe17f80a2885306f4afc439d8e3610a2129d37723fe094c20c80370dd2135c16d822d245601b44c0438b8ad201d409a8f4e8707537c493405580aa0e0a1a9c783012d04fe7f58f7906a63f3209cc139072a0e4452a413994660e745a9410b827204fc285810b071507a6137801d03fe07a222ad4290689103e0929632870b) (q (ReplayFast.packedGroup 6 0x1862ce803d003615dc38285cf0ba62b8c21681ec806b00f4015801b0d9616dc230803503aa1674a4d8061060a084c1ae87ad11d9018601a859d060a256c01a859d009b0754997803c806b16dc3d8873b007a48040ef829f009a2fac01a81c9011501363d883c6806b0754015801b201e013428387b7006a0c5c18a806b119e22e414180871c0e16dc74984ef2b0e40248038157096611cc2ea8bd8809b21c428d40498b060b5a01ac73b06f500ae5f881d507561ec401596b9003600d4a71962525864f7c91f813b07f900d601583ab0f62167400d96b909de0a4c3d7402b805616741d5801b17e21e743d7968b03aa482c3778305019e0122015c7b117e1006e026879d00ca1edc39d804d0056539400d85b708ce00d49df93eb020601d403688230172575c0b9841f010e1ba4272403586a600ae0308035009a006c0ea80650b6e119c3c1858500560f1c3d580af0de202440438af92452066a01ac01b03aa00d4030c27300361cec3c184588057569c1e5802a806b111400d8065000e00f455585d5156d00ae05787aa80370194233878300660ae407683110146044c03880bf006a484ca4984d310ca0f143748061099a107c0d880ef00560e2ca27835703160b747618f9f21ba006c86d4035822601b49f5804d0b6e0194089806d017e1e0c003803304e603b418882b9016a356c1e294d52b0e119cad382b500e250cc07980d100de028c3ad8199095a1e6413f919f0b0a556c01c8195006a054406a847506d217d4123812d01764d643ef40358ee60cb49628039199a32cc4e5847506d208ec01a81e304de0a0409b8e0f1baa14bc22b426f8bea06046f441e39c8a17d47024035939600d412084250bea00c47484035939606140c5896b04f60a0478280351de906562028344822701343c1803301da0c4415c80650b6e119c0ca80b509f2208c5a5843d29aa0f7c1e28d5b0f320cdc061826f050e00a40f18112832b01343c1803301da0c4405182b900ca119c9098865078a13340d881db281e05842669429023606642db8357086a4f7c0d9838b031602f2076c2b9009a01942db84670f06025c07693df252e451c909820c81db0134019827305721e0c0f58171012e0c5c3cc80650b6e02fc4e080ed032a1c2c05a820c85731e7402642738f6e019625687b100ca007e00f846480cb075401e87b100ca16744ad83050d761dba026c2b90099022e5c98b25177220d451f404d86c20b34019947322a2119c1a4961129aa0314378972104e610f4026943301150d26051858b0e420f145f583010f6e21941a481332e8a121c2d385cd22250d263c19099213617c41a48fdf03d615fc94b436188ce162c2879151007a077c1b080af0792444c46781d51ca6061c80743618de2119cad3858b0a1e1e0c0b9835d081a021c7c69229078e2be21aec58b0a1e100a1a4d0990bda425a15cc2b900662fac00a42b98c46143c390871322a21ec4182859d0dda1e0c0ea81730806103425a80870d9a1e6c41185d909420c7c21e857d09ce0ae2193c73f0f3e1b2c2774225a20e089476884b722050c6625d8bac861f16b43c842eb96e62db42518b6e859f2c946a1947a84c30ec499e914b115d026e182895b2269001e003809b0f6d001e18d8007037700cc0bb4007863600cc01e80070392098404d831b006600f40ef809b063600cc1e381d5007a403ca9c8d4f03750a7e01981d50f0654e414888cf0d15098618d873b06f600cc3c18089063104ce0a98b88800f026c5d98bb90daa0c6c019803d026616045928ba1061e540400386f50e9e2e4c2f38bb10ff22dca0efc3270b9e17545cf41bb863600cc0ea803d01362ee40e482cf171d046632988f328ea06ea04dc7b104c200f414f811906362ed40e4857703aa0dcc0ef95391e123bec2e985cf01350a7e46d826103aa00f408c831b053e17243d881c92a72077c784429f8f622ea2130c31b0065046618d80330eb604642ce425ba93601942778321204d095e2ab848684672db45bf835d1709046608c803c81372f841b080650135046608c85cf0ba617248ed875b03da0a2c3b7806504ad07b65c08b6d00ca2dfa08cc1c903aa0c6c08c81c903aa1d6c1b98bf31fe9046618d81190c7e3c249c5902c809b1e0c365804c83a71b5c36a8b7c82971bbc9af801881db1cfc076831503a501e622580f700f1041e0d8811b284204d40f692130466306c0cc873f053e041c94b940b294a02fc43283c50eea052c0b3818b04b5059e1308e26820f306c39f829f020e4e7c05f82c9068904d642e875d273e038a083c4cf0832104c7c6811b284200cc39f8c1b0692047422e971d25260a7c1e2886506ae041c3bc8345068219d43908315062e4d742a3840f026a0992083d4210e7e306ca148167020e03bc99a80c9065a0bac1c5818b1d86436c24690de8717394c72685f31c9d0d5e7a68f4b0be63d421a4cf8d069229320fcc1f90bfe17dc770411d9836101c1a4811d0b760c46a4e841306210d263d8812e8623141c11cc171003904763db81eb062a0c5c2dd8287004e104c11c811c85bb437c0da9002800b001453041318e7e59d204ec1310139031e063849a85a7573c75742c5809e2dda15dc04f15110abe35186930a760aba14dc73f0af507f639f832b052d07e676e85f51db1024e0498fe683831ec40e094e50f06) (ReplayFast.packedGroup 6 0xac01a805300ae46fc58289cb1a862caa02bcbeb0b1a0e7ca03940f0245014e6bc82a9047a0bf2028c39f17d61cfc366801b0f06014452f941506aa0bec02b87790652014a02bc39f17d61e0c52f82fb06aa1b3400d94d300a735e41244051806a1ec41cf8beb0d9a006c3c18051078a014c1638b0526d2081410585bb17d616341cf873f014201c41ee877880a300d43d8839f17d6006c3c180510ace15a404b85bb06820aac102886507ba436c7a580a103163932028c0350f6206645f5858d073e1cfc00d87830ef2022c0288071160a219486d80571e96062c2b68e4c81172fac03ec01b0b7500ae5f5801b005616ea02dd2af0cea0814316402b806a2fac2c6839f0e7e014402d8b05005601c43bc85670ad20aaa038c73f00361e0cba494df15ae076c17d856d024500ae01a805b0f060e7c5f5802b0f621b3400d836f02c60aaca10807106aa4da4163807d06321714222407d873e1eaa038c39f06de0aaca10878317d6058c3b987750b1a048c030c49d013e113c20581e880b71e0c1cf80650f62066439f86cd003621941e2805700b6018437983d480b71ec400d856700b5019618a81fe80c3066402b80510f620e7c366878300c21dcc1b6822d0c96193420b8411279207a4164809f295635e2030c73f00361de4335805b80b611f4886405b843a50bc3d540578eb60e7c39f852b0d9a1e0c04b94e505f6058c52f937d0ef242f47d7931125e209ac836402b8f6200aa01ac7b1006a137c0158b1c80a32fac1cf87832d9608dc951940105f500d63d8801b006a2d5459f8b43168e13d43a98ade806b1ec45e8801b174e116c578402b96fa0a8c00d801116e1006e01a806500ae00ac019873f00b6006c5ad85b7279e2fac1c483251475006e02880650036015c02d8b6f09be00d43d0861d0daa16ac35a845316fe2b9c2b7890f10de2ccc4098b9480b700d43d087b7005600cc00d949b06421cfc01a80650daa01441bd8315059a163402d85d116ae2c7457184692562138c62c83890722243c534868f014a28da02dc02b0066006ca4d832109de0194028803500c20c34015803500a20194019801b293613bc19080610e7e0dec18a82cd0f3a43cc2c686d500b62c6c56d84530ea615bc0dc890f0a9e231c59982b3059d016e1c883b106fa28b4572844715da016c57040618e7e0dec18a82cd0b1a44340308a1a80cb015c02880350f4200ac00d8b9916ee526c2e886e109de4e345b28af108ee44342d58753037201862a7966c80af00d4032806100fa01c402b873b02721b845228b2b2d662bc203ec07100ca015c028803523da243c4378a4524362d92038c06500ae014401a802b00662fac2db8b89122e2d92032c05700362dda02bc057006a014400d8b1d00ca2c7a02bc03500a217343a888cb12164524487886f00ae01c4b5a807d24362b8203ec03500a217343a888cb12164524038801b2d6a2b8a038c0570a5600d400d807105d62d5a038c05700360c8401a80510b9a1d4446589110f8e243c463886f0f262b0cb03860516b2258c4b385590aaa073435a921728f645940e881850c3d015e02b807d00e216dc00d8beb146d01f603880610e764f3c1c4803500a2173400d826115c501c62db807100a200d402b8beb00ca28e2038c05100c21cec9e78389006a17341308ae500cb169c0554061adb600d202bc033005501465928051147e16745c1801b005600cc051850705ae05c4a4d844704460ea45d98321175e2ec408c8b5e80a30e4401a801b06ea5acc5754035805600d417f803517710136026858d0f3a5674b05404d80ae42b42f790ae806b00ac01a949b009a2e7c00d861d00661cfc9e783890b6e2e3c2d3855116622fac525826700362df45e884df0c0222a48a488b515ed013601580330b6e2faca4d801b0f620c144ad82c5157e0c0402685cb16fe2e640a485a721590136180895b060a026c85785a7026500d601a87b100360c840158465092611ec35a804d17162b9402884c10a922afc25c4051963e2b945c5849300661cfc55f84b9105a07d45c28a3907e64c8cac38470809b00ac24985ab003611ec232832100661cfc02686e7157e014431f80610a0e0edc16b8471062a05c403e83a880c3119400488c90edd014625c86d709261ad45968af30f0209a40fa8649148e2efc366839f2d7657bc991404d8056124c00d847b08a616ac23286d70d6a0c84019873f0f06130443c8051177e1b1459994b1115a49c43b78abf293a0fbc1808059229a52fc005809706d100d65b585ab00362df426d8453005600cc39f8b8f09de2f440e986b5009a0dec1858b31006a292c1fa914d0722328c6aa403597a62cc43c08b6b0d6a006c0e98b8f16fa136c01a844714fa2f0c1348648809b1ad40e985ab16fa136c30e8b9f110215445e1804d14964d243288526809b154417c403597a62e3c5b5801b16fa111c4be8bc325722f2a015c01b007a00d4026802b0e0a0c8427781d50392409a015c01b005600f401a804d17722e0c030858d16e61b845af8453000e2aac1908bb300ca28fc366839f241a02cc487843f14e1019600d802b007a00d40268bb9170601842c68b7316be1b0c171886880c32dcc2f38b5f000e2aac5f58bb3147e5ac4487886f169d01363d880610b3a01944ad8305009901962ce80610f6e075401e81c904b5)))) (q (q (ReplayFast.packedGroup 6 0x12d452f93ea814b00ec01a83530da2024c00d8069000e1bc418080a501d25d1429289d7090d029602b873f0d261e7c1a980a9096900ee3c180350076015c634873f02062aec3bc80af084e1e64025801b02f6021c046809300d2001c2dd93eb014a01d4339829d01560f140e083a114bd02ae00d8ac900761e6402593eb00e6472400386730b760294a728c690f3a040c0bd80870d9216340498177033202aa057c01b0b7602945ba40ab851e0b8414280bd02ce06147ef403b806a006c02b803b27f20c5c088879d00ae1e0c0ca403b80761e740498045088901f602b873f00361e0c101403b8f3a02ac01d801b00ae1cfc3c180350ada16340498ac9000e083403e86cb07aa1bac14685450e420d141b283930ee6450c24781dc8157006c2dd801b00ae1cfc3c1829102f615b436580ff0f3a083201dc01b00ae1cfc3c18035052205ec2b6858d01262b2400380170ad205f42dd87990eea0d0401d848f22860954a0a836901fe026e23a97450b8e149201dc03500ae005c00d873f0f060f543ba8341238e15b40a8856902fa272c12585670a9e0a440bd808701261d6c03481770636001c1ec8ca702460fe421b820907ba026c07d830105a21bac16a87ab1a4e0c6401d847708fa27d426f964d061a302a049c01b012605da052c79d0036015c39f80350f061b2c1ea856d052201a455d8c6929ca1de405283d926ba4e7c1a140a980ae1cfc9ca94e50a5a02966a9854a81371b2c003878309da03fc18096d4808b006c05440358f6e02943ce859d014a006c56481770f0601143cd80ab006a026c29e804a8137001c00a80570e7e1e0c6428291072e0c8201ac01b02ee16740228007002a34b401a868b123e2afc04d85248157006c0bb859d008a001c00a84b5006a1a2c1fd82c4806b006c0bb8007002a297c01a40a5803605dc00387b70326006c0bb87b7014a02ac0c483690f32040c02587ad29ca2992055c01b02ee1edc055846480b3001c00d852500b2121c1cd8d3e81571674003801b157e013c292805922ce054a052c01b00d2015c00386c9010219149ce838c806b00d402b409f800e2cac1c88a44813717141624093800e0bfc51f8b2517662ee41c8846915d5012e00d8783074d011600395a30c8a538c25a402b8b2a19b200fc04b012617d408b4007803e001c0158045164229b45cf84e315cd011600f80070036011404d8a6f175a138c574409b808a022e00d8b2280a7006c574404580ae2fac2c6802b003605dc0518505000e007c43287ef15ee015c5f5858d0a0a00ac00d817701461fbca6c91f91222001c00f80e7113e48c400f88dd1661001e003873b00361e0c2b6804501360e7c264976f04da1b3412f808b055a014c96e408b8136011446b80538136006c0458053159206d401580a3008a001c3c1879d071e12d40c78a5e8137022c04d80068117006c0bb8485008a001c39d802b0d9a006c3c1838f27f24da4bc3815d14c901160458045003e00ac00d8ac9013e04240c7880527f252ec222409f80a600cc0298045013e5c44045801b00d209e4532409f800e022c04dc7830e76006c04d82d10ada35e204dc01b0d9a001c3c1873b07a9022e1cf8056808b022c1cf80448117011400d81d5036a2b243668007097a046ca10826d102252948df8161046e0d1400096290dd64aba030d4051509007e3d88007800e022c02b40078036001c1cf81ba800f0184015801b0b3a001c0e381d500662fac2c6895b003e1e0404d8b9117022ea45d1874b09fa07bc5d3409b81362dfc29885c32579026e00d96552c9a02a42e1804f1731007e00d8b27163e2cb45908b2304a62caa003c59d0056256c003809b0f6e015c2ce8beb0b1a00ac0e4803d00360404145876f0736007a04dc053000e00ac182859d00c2006c81680a9013612b40278464813700ac00d80a9099608cc162916705ed01c637682f2800f001c3db8beb00e200ac182859d00362f340bb804f09be026c81690f92256061424b8e5e8137172c2e28c5680e31674015895a800f001c559406180ae2fac1cf873f0f064c8c10592a32d960fc4136827126fa0c7c1bc402b8056015e0198052805700ac029c01b02ed00ae3c186cd00561cfc00d83d4806b1cfc3c1831e805700d40158beb073e1cfc366801b0f0601a43db86ed05961b9c2b68d7904ba5014a0383f907b216ea01acbeb003600d400d8783073e015c5f5402b873e2fac00d87830056014c02bc1e908be16ea029cbeb003600d623185ba80571ec45f5858d003600ac01a8b8317420a9427f85d680a30db4128895d053100d601587b1073e569c1dd83c5006a075c11a4035873e2fac39f86cd0f0600d49a4807d00a21de404b8341040a0f7405084ed299e524a028cbeb0f060e7c03e94532b4e1dd40b181f1013e014ca0787aa806b514c8ff877100a100ae1cf8beb0d9a1e0c01595a7006a1dcc3b8895523fe514c028c1f1004e030c228827100a2082c951874480a30e0c03b805a806b1ec401595a7078a21941cf873f00361e0c9bb823528a600d43bc8097020e15b43d540358f6200acad383c510ca2fac00d877506da0dbc0f8803509d616ea01ac775073e2fac3c1811d099a027cbc38052805701443b98775073e2fac00d87830b7600ac24b806101420b22015cbeb003616ec028878302c60e7c3b9934906de) (q (ReplayFast.packedGroup 6 0x5dc424b848f01920114144814d0f0e11144e582411c82078c2c285f501ba0bf477e8fc30a3a09f448e823e80b3001c00b80ed01920162071c0c9008a020a04cc017009a0dbc3c3876b0eea0bec3c38099019201ea04cc36d06de0b34a28837b0146011406484a080531e1c1fb801c804b009401481fa802f075400b86a30063001c0da87ae802f0664026836d06de1e1c3b587750ee60264a3982cd004a00a4a28801d06f605740da81b3279603d432f80c9008a312c071819705c202740188865014606341eb80fd10520f6c00b40f5809a0dbc0da9669000e46fc15787ae81c3029c06180c50dba029204cd7650ee601341b780ff06da03d40cc87870eea161420282fd062a50a4a108171036606c40da8099102203bc11682a9008a0274018886501fa20a415d842101c2248a018cf9f1d8638fc86e90e10062420207ac0f5000e040655f830681ff0cd48df9669012a1594064400180020cf207ec001025d0176000805c81f7000407e40f780020912079c001076903b600084c481cb000407240e980023512073c0011631037e0008cb681b30004b7640d780024aaa06ac0012515034e00087b8819300041d240c780022922062c00115e9030e0008a7a817f00045a040bd800216f205dc001169102e60008b0c816f00045e440b380022d32057c00118b902ae0008b2e814f00045bd40a580022e7204fc00117a9026e0008bce812b00042e040938002320a045c001168901f600085be809b00041d1804c80d700041d1404daf1a000403594730ed61e1c178804d076a1dd43b984a117060ba4bb780c880f71164602406baf1a000400385c10ed60ed43ba805900d600043c3808314be125409786ed07d501ae2c28001076a001c3c380590eea1014531837100d604bca0a808280b31e1c3b5830305fe10e40f080578f0e0a44029c59902e5013600087b50f0e1dac148804d0b0a552c202404d809a014c541404d8f0e1dac148804d0b120ac40f28404809b0134a77805380660222026d47308021e1c1008b15059a1bbc46784c71af1012e16d889c808b000426e403b80022eda01bc3ed061100d61918183030e37a2015c0011755006e00086a8802f43c47658f451f5203648754015962e27b2008c00116420e545ce40078f6a000600081d5036a005c2958035000207540cc811b000e53a402b873f00361e0c0158011002a4f2c01b40158002075400387b1002a00ea01bc4bd0cbe2b240348291005e01ec046881110ca42541698f8f1d5e3c9406f87fb016d00460158017006a000408d800729d2075400d8045002a5a3401b89dd2e8a14942e3804b159208bc0638a6110ca0042022c045009712f40004045808a006c0008ac90236001ca7480570e7e1e0c01d87b1052205ec04688110639011600d80011592046c00394e900ae1cfc3c1803b0f620a440bd808d102221944ee97450a4a08b424d801114c100ee01580170002508405387b6805715d400040178076005c000802b0f62046c00394e910ca12f4170803b002e000401587b110ca046c00394e900ae1cfc00d8783097a2b24a6691c907a900ee0e18000802f000401587b103aa001c0e3801b002e201401d8f510cbe189c729818b0f3a0b7201dd3cb0001005e000802b0f62075405180350236001ca74801b2d1a005c84d85250b2a0a12015c03b00025084a0d81d50f6e0114025809f179a2afc00081d50146046c00394e90036014c02685250056121a029c00103aa028c01a811b000e53a489582572151012e01d87b7008a00040ea80a3006a046c00394e90036013c26f90a9009601642ca85248097000408d800729d207541e081b319dd011600081d50146006c265804f0b8a0bda01dc00103aa001c00a87b6806b0004003942103aa087400a87b7000203dca1480b50d96046ca10885d012a1d7410e80570e7e001c3c18035006e4e7c2a3854b0ef204d433a83470a12354c3ce86290836158201ac00101ee50a40ea80072842087400a80950eba136408d94e9038e015c0518017006a00ec02985950c0a22a43e38621075621945218b0b0a460e2406b8ada807700d400081d5000e508410e8015002e006c01d808b1776098451e403b806a1d4c00081d5000e508410e8015002e028c26c81c70b2a181445387c7227618844658476806b00040ea80072842087400a8017014613640e38b3100362eb400385950c0a22a40db8a4a802f00040ea80450145000601a87b10036015c39f87830ada0004025803b012600d400d80691592301404d879b00fa11d402b873f00361e0c25a80172bc6201414880d28003024c00d80072b46026ca8d80008137012c01d80930036001c180809b123d000602b803b0096001cad18c050f36006c0bb80ab014a247c69695890de2000464740ab800e568c00d80c5037a0764345800d01550296176803b0096001cad18c050f36006c0348ac902ee1e0c05281bf0d3e023407f94151021029600395a3009600ec602879b00fa00d400d8069159205dc05294150fca08c41e782150332006c14a813d17ce1a2c3ba80ab8a962012052c0570076012c00395a3180a1e6c00d873f0f061bc41ea404b814a012c36580ab10464faa055c0a50156006c081817b010e023c26940ab80ae00ec052804b0f361b2c00d86c9064e0c840c840a58076024c1a980a50153) (ReplayFast.packedGroup 6 0x69a035d21d0a0e0b5c00740538f42001a007c03303aa003c035803301e60056492803d01d6572421482a1020608aa007c06b0066249401e80f3001e147c150889c801f0eac0358053180a16340078059002a0c041b496eb01ae1acc07292ed05de23e4530916d2811005602c803302ee01ac0298c050b0e031c0798925007a005403b889d15a2572416f810f053230140698095084e01ba03bc03300d603cc029801500b2003c60280c7124a042400386ef01a602fc9228175012a109c339806f892a059200ac03d011a0b64960889c801f03cc02980150212003c0358c0500ee00cc0bb8587124a1b3c037407780d6014c04a8c0480df0b1c1e1400f8066575c200817700d630142c38089124a03f402c81110196003c0b2401580b201ac079803302ee014c01e889d15a20aa46bc8445084a067c6028587011224940378015078501be492807700de096496192e30dca0cec27c405381e601ac019803d0f86040c02940cb9af2032c15441119af20aa458a94fe81972c5410840c782ee2494389858500f502fe01992d2817700640d281ad1cf1025e411835881170ebc575401b849e2e0a000c007007a0f0407d80d30002035c3d6803b0036022c1e0830105ce06d40228096811701141e08301019206d4144401b8076031c06b86b7003602fc05d844d0115006e06b801b0186032c062401b8d6e006c015844d014d032e13386b70586032c05b4001807a034c00083c1060203ec02280c9017a546417f810da116350487d407d80fa13bc21590f080031acc1e0830101f60eac39f804501921eb417f81b5012e34fc0a984e90b66052448088f92cda0edc00088c722da1dc40b7817106160c54429838104ea25946a1409785fe005c07d8785211a0a247ee85f703d600243b880970be2421c18a80010682422c24a9415091e450a002c00514c20d2c58d40f18f260ada067c4cd057e07e42118e96819b1e1c1884035806a144a00cc1ab0031026e3c38290810b11ac1ef407185362a4202ccb8900b22cac04d8bb30b4a01c45e8816b097e2bc2038cbb301362cac55f8a770b4a1cc40b5821f15e1016602c803c80cf118406495d704520f8c033802e80b3026c595805900e22e9cb1891f912063462038c0591656066404d8bb30b4a0754a88913702d634645e888f922da40c48018483012a089c1a58a7680b32cac02c8b9901362ecc2d285c90baa174c5d38bd116ee1e1c8a88d6b07564b345228095118a098c038405997660664a88809b176615442e785a50c0622ac44480cd15e101063678d63088612a2011c7af0dde35ac01180cf01d600f2011c10d00b21ebc3778d6b10520c0c04290f30b8a436c04181990a56034c18097750eb61da484380230a4a01041bd8fa501e2150440e84a5022d02163d786ef060604346b5808509be044c53b410d860635ac3d786ef00b2020c069830116ee1dc437282f51a7e081a042d0df0bee3fe202ccd6b0f5e016435186ef01a602142b38119021a03ac3b89775007a49a408884b1023a0c0a08cd40709de50bc4b6410d90521ebc37786930d4635ac02c810d007a5c1c042926901a61dc4bba8111044a12c408c8302823b35ac3d78059044a20a437786930d465c1c08cc119022f29dc52c84df069e045a08cc113022e0b041a78edf03e63b5a08bd07320ee12dc75341138772137c1d68b2a822335ac162410d81a602143b897751ad61ebc02c80f303321bbc351869310524d24b839411067e04846068115094e068c11040eb81d6043476681a121bd03ae7fc8e91035a400a02cc07f00b102163d786ef0d4635ac1818085096a501c277896d01d6166c2a24085860620a46b587af01a6025405e949d00b602143f28110810b20a43d780d3012a02f4a4e805b01ee042418186a3005a044c39e93572a960212089d49d0f5e1a8c6b593c70b360446079808280b71a8c39f92a3009a110402d40eb8a16141c9fc405f86be017c7b085f51e05016602c80eb1af104360d29672820f0b94a684101905235ac7a740fd880225b207cce131c1a17cc70740f1837a033a076c027024a0f7c05e8488815b02b42da40dd8d9e4c44121802e81970eb4417837e81331cfc07840618df6261202cc14b1af101462e781c9041d013600b8778807f52ec1a2810d02be58a201cc785012d00660d481e6802f1e1c3b5804d0eea005c02c800701ba0db4076858505fa00e49df803f0f5e589400c91d50c5900e60268059000e1dd43b5801701ba025400b87870ed601343b9877500b2001c06e8049052202640ae803906da03b42c28405062a0bf42c6846f0d9e0d2c093805100c231c404091d5119e12740508155003a0bfc07e80cb079a020c00f8ccd100208ec3e5885501ea00442e5835f030240d47e483e9203101863b9800700b201343c3836f06da1dd43b5801701ba012414880ed0b0a101418a86cf00a257941a582fd0132006415483eb02020184a0282ff01fa03e42108083088a03d41c380ff830a09ba07ac0fd058903b63c3876b009a1dd400b8059000e03742c281fc81bb0dbc3c382fb01ba07f4283815d0a1e1e1c2c480ed28a6022417f80fd157e12d427793330dce08a2076d473059a00a44678087162200f206ec78705f60194166807a813301341b7811e80b3013404c801706de1e1c3ba877305f60254237805901c6))) (q (ReplayFast.packedGroup 6 0x212405688c3118e00ac070804d016e194433480e92de9001600880070002032417386b307120c3c47c916d1202231c2d680130756005401e81770786072401b82b511f600142e7933915cd00563598389061e23e48b692111202231c07d8abf002a2b8c99c8b1c802b003c39f86b32dea458c328804d16462ba41898a6e80271e14007873f0522000406482e70026003c39f8785009e1ebcb7a80c10ca20bb43bc804d0ada0aba009c03d03aa482cae4801880232bac0f08b2500362e4a006cbb902ee0ecc04580048007001c0068001001e0cc439f923f0f0a0a5c00882ff01f6000c9e580a88023040c01e934b03aa57241e18018801b0004064800f06621cfc08180070f0a0a5c0018abf007a4d2c0ea81772b920d2c078846c80130d9c20e84410ef1000e2c280bc800300740038017001a1d6c007873f00721de4000803d26960044004800315b62bac52c80c50d660182008c03d001e0c6c06a81f703920e541818aeb17260ebc3ac8129049e072c7cb8fa711220d6a004c03d001e1cfc0048adb018a0e5402b817680130ad401e8009008a00f40bb93bf000a00441ca8051007500267f5813f1ef20d440258ff880070f0c4aa8114800300343c28001157e4df417d4001801e1cfc00680390ef2005c00080fb0f0a003c39f8105023e53940368a5f0cf20bfc007878500fe038c25a82a91af6025419980b080032afc00082ff01f606640068785001e1cfc0828017009e137c009802100121de44aa800309de112ca1780dd002a143403840038006200404183630b960042010d23f27d603dc52f84b48027539400640018332003400780170002004c0ac81c48027004c006401d800e00343c28162802f00340b0800700271e1417d400d801a0754019800d002606d4022801702d20dbc1a283412c52082c003882929bd005e009800d008a046ca1091bf04ca35e4018400d804e003404a8c05229a005c01980250599005e0068095004e1e1c011400d801e004c0168027008600740068585002d007624a849f0955005e3c380172bae0d1402f8091021e050404c851f0a2e086445c8d5309550036013802d0b0a11843c38013006605bc0b8800d008a0094017801d014231c424e80ed002e065402a96290c86016a00ec02702de05c40198013008a00940178277003a028c0068199005a010c2c28445095603fc247932306ee07640968029037e005c3ad834502da0d040a8962904b255541c291b929a603441538369027a0af40108ee6805307646ad81c506de297c01f841529bd007600680330e7e009c01680430b0a004c2a280cd0566019c02683d30816007425593f12e924c8c022401d88c21e1c02280a100b60b2402a400d804e05c40198199005a1614230878700261d6c00e9295009215a4006849d00e600a48bb8001038900a605082c92b820f72006c4610b0a4a543c380330e7e05c41a6831b0332010c255848f19661fb403983a9010a5cd40069415020e2a6493480d1199a0004154820b05560bf4ba4814502a234ac4e5836b005220fa016c027180a02040168047006501260048006808f51cc00b838c805b009c3c3806e8053486432e866316520e540494027804e306c05e8074804f02f40bb81b500661cfca1095190052001c06f8785004d00a60099667016a0ce401482ff000d00a626f804f000d009e3d7821d0ada507a011c00f0e7e01ea009c065002602f200ac00f0e7e0a44034856d01f9004e0328013000e003c39f8785006e008c0138029010e019c040803d002a0f0c0bf889d0696025a014c00f00ce0752011c007006e003c00980250052575c0cc80fb157e005c1a0824d00465084a0784bd036208740e74023800e003c009802500ca012401495d705fe005c01b8785005a020c0bf800900aa1eb4011402d800e003c009802500ca00a4aeb8abf05fe005c1a0824d01f606643ad8571087635e4222804702a21ebc02781bf0b9609ac2124025805a0092032c013000e003c3c2806f00ee01941664077800e1e140378abf01f60bfc0cc800f00ea508408d940f043a01dc3679311045a01e4a22896c80f3046ca1080ef274a502c132942902b605e4a8c80da80eb003c39f856d180901be007873f03aa01ea009c013001e01d400b8341068a07940374075800e05dc17f80fb157e0c04a8c810c802702f404a8007006e003c39f80130136005c1a0834503ca01d40bf8645119e45dc24f806d00fa008c6ad4075800e00dc0ea811b097a53a42ba8199157e08b40e74013801e004c24a848f00ea0c5c18a8007001e005c1a0807d0f5e35ac37791c714be10eca0a8491013a450c03c8a5902a21eac1a7804680fb003c00087ad0332100a03ac00f002e0d12039c541010a019e3c385850471017e01e80910102021c59a4043800e00de26c805900fa022418184df006e03d40ea403780b2003c39f809b060600dc173923f009e003c39f803d2b92233ca08804300ad00de2308059001e1cfc04d8787277e5274a72804f00be00f4467810b039203e403a807300da062c0a180830f5a00dc033408980b201f404482ff09be013a044c00f0e7e026c3c3803d2b920754219801907860d2c064804500ad01f602c84d9064203ec37694c1001e1cfc04d95c880df1c8418b8282803301bc05d80191d02068c7bd4077825601f2037ca23033a) (q (ReplayFast.packedGroup 3 0x2b2403480fb00821b3c3458035042a0f44146804f0bea2632004c005000e003407d8001019209dc007873f06360c0c00580030eb6017407b832b065e58a48dd8575037e06f40a784411052002404a94af255e19d4a0a801f1002033c6398062801b001c007873f00020324002800b02ee04c4026949d088202540a1834b07850016002809f000a00041c48785001e032439f8291002200f40ea920b2b9205cc06a808f002602bc05c80b3001a1d64094835b1ef6085c1e191a3028e57da009c01101aa00f400083890156031405283af035e086a008c00f0e7e000417380fb05fe2afc05580c5014e030c06c80e704d2) (ReplayFast.packedGroup 1 0x164069805300060004002800b000e0c0c064800d01f62afc004806b2a32003c27784b5036206d4a108100801f1e14007873f052205ec043808f0ada)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37039 : (runProg 6 (evenMask 217) (s37039,get4 s37039 0) p37039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h32 h64 h77 h78 h91 h93 h96 h106 h111 h112 h120 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R u77 Z599 77)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7449,(R u1 Z4 1)⟩,⟨Z897,(R (R Z4983 u32 32) u96 96),Z897,Z897⟩,⟨Z1782,(R Z5691 u112 112),Z1782,Z1782⟩,⟨(R Z2475 u64 64),Z6781,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3712,Z7643,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1093,(R Z5251 u112 112),Z1093,Z1093⟩,⟨Z1949,Z5854,Z1949,Z1949⟩,⟨(R u53 Z2724 53),Z6908,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,Z7770,(R u65 Z415 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5468 u91 91) u106 106),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2091 57),Z6218,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2914 57),Z7074,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4447 u32 32) u96 96),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R Z1470 u13 13),(R (R (R Z5609 u32 32) u96 96) u106 106),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2321 u13 13),Z6546,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7198,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,Z7472,(R u65 Z26 65)⟩,⟨Z938,(R Z5022 u112 112),Z938,Z938⟩,⟨Z1816,(R Z5732 u112 112),Z1816,Z1816⟩,⟨Z2583,Z6813,Z2583,Z2583⟩⟩,⟨⟨Z270,Z3750,Z7665,Z270⟩,⟨Z1119,(R (R Z5340 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1971,Z6002,Z1971,Z1971⟩,⟨(R u117 Z2744 117),Z6961,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4175 u120 120),Z7810,(R Z490 u106 106)⟩,⟨Z1302,(R (R (R Z5512 u32 32) u93 93) u96 96),Z1302,Z1302⟩,⟨Z2157,Z6342,Z2157,Z2157⟩,⟨(R u121 Z2944 121),Z7107,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z713,(R (R Z4466 u32 32) u96 96),Z713,Z713⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R u14 Z2358 14),Z6622,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3211,Z7249,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,Z7516,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5121 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R Z5772 u106 106) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z6840,Z2639,Z2639⟩⟩,⟨⟨Z317,Z3787,(R Z7702 u111 111),Z317⟩,⟨Z1146,(R Z5380 u106 106),Z1146,Z1146⟩,⟨Z2007,Z6077,Z2007,Z2007⟩,⟨(R u53 Z2762 53),(R Z6989 u111 111),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4358 u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1335,(R Z5540 u93 93),Z1335,Z1335⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨(R u121 Z2977 121),Z7131,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u77 Z745 77),(R Z4651 u112 112),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1599,(R (R Z5641 u32 32) u96 96),Z1599,Z1599⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6694,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3331,Z7400,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3645,Z7586,(R u68 Z162 68)⟩,⟨Z1018,(R (R (R Z5222 u32 32) u93 93) u96 96),Z1018,Z1018⟩,⟨(R u117 Z1905 117),Z5802,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2677,(R Z6878 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z351 4),Z3837,Z7739,(R u4 Z351 4)⟩,⟨Z1176,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1176,Z1176⟩,⟨Z2044,Z6150,Z2044,Z2044⟩,⟨(R u53 Z2820 53),(R Z7028 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4428 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1398,(R (R Z5592 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2266,(R Z6482 u111 111),Z2266,Z2266⟩,⟨(R Z3073 u64 64),Z7158,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4704,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5664 u106 106),Z1712,Z1712⟩,⟨Z2418,Z6739,Z2418,Z2418⟩,⟨Z3386,Z7428,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3498,Z7455,(R u1 Z10 1)⟩,⟨Z905,(R (R (R Z4987 u32 32) u96 96) u120 120),Z905,Z905⟩,⟨Z1790,(R Z5708 u106 106),Z1790,Z1790⟩,⟨Z2507,Z6785,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3719,Z7647,(R u65 Z213 65)⟩,⟨Z1103,(R Z5264 u120 120),Z1103,Z1103⟩,⟨Z1955,Z5899,Z1955,Z1955⟩,⟨(R u53 Z2729 53),(R Z6914 u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3881,Z7782,(R u77 (R u65 Z424 65) 77)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5478 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6298,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2922 57),(R Z7079 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4452 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1500,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1500,Z1500⟩,⟨(R u77 Z2339 77),Z6554,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3158,Z7221,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7477,(R u65 Z31 65)⟩,⟨Z947,Z5076,Z947,Z947⟩,⟨(R u4 Z1825 4),(R Z5743 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z6821,Z2602,Z2602⟩⟩,⟨⟨(R Z279 u78 78),Z3759,(R Z7675 u111 111),(R Z279 u78 78)⟩,⟨Z1123,(R (R Z5344 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1975,Z6014,Z1975,Z1975⟩,⟨(R u117 Z2749 117),Z6967,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z512,(R (R Z4203 u32 32) u96 96),Z7833,Z512⟩,⟨Z1313,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1313,Z1313⟩,⟨Z2162,Z6362,Z2162,Z2162⟩,⟨(R u57 Z2948 57),Z7112,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z723,(R Z4525 u112 112),Z723,Z723⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5629 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2362,(R Z6642 u111 111),Z2362,Z2362⟩,⟨(R Z3235 u64 64),Z7253,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,Z7526,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5125 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z5776 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2660 u123 123),(R Z6845 u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z329,Z3801,Z7718,Z329⟩,⟨Z1158,(R Z5400 u112 112),Z1158,Z1158⟩,⟨Z2016,(R Z6090 u111 111),Z2016,Z2016⟩,⟨(R u117 Z2786 117),Z6996,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4372 u32 32) u93 93) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1339,(R Z5564 u93 93),Z1339,Z1339⟩,⟨(R Z2239 u123 123),Z6434,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u57 Z3001 57),Z7135,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z762 14),(R (R Z4657 u112 112) u120 120),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5645 u32 32) u96 96),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2405,Z6719,Z2405,Z2405⟩,⟨Z3341,(R Z7408 u111 111),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,Z7593,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R (R Z5236 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1913 117),(R Z5807 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2694,Z6889,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z365 68),Z3858,Z7749,(R u68 Z365 68)⟩,⟨Z1180,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1180,Z1180⟩,⟨Z2056,Z6174,Z2056,Z2056⟩,⟨(R u117 Z2844 117),Z7042,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1419 u32 32),(R (R Z5596 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2278,Z6502,Z2278,Z2278⟩,⟨(R u128 Z3090 128),Z7163,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4922 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,(R Z5669 u106 106),Z1735,Z1735⟩,⟨Z2423,Z6743,Z2423,Z2423⟩,⟨Z3420,Z7432,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z7461,(R u1 Z15 1)⟩,⟨Z914,Z4991,Z914,Z914⟩,⟨Z1799,Z5719,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6789,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3730,Z7652,Z228⟩,⟨Z1108,(R Z5297 u112 112),Z1108,Z1108⟩,⟨Z1962,Z5970,Z1962,Z1962⟩,⟨(R u53 Z2736 53),Z6936,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3885,(R Z7788 u111 111),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u57 Z1248 57),(R Z5494 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2131 u106 106),Z6314,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z7087,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z672 14),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u14 Z1508 14),(R (R Z5617 u32 32) u96 96),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2350,Z6578,Z2350,Z2350⟩,⟨(R Z3182 u64 64),Z7232,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3572,(R Z7483 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),(R (R (R Z5102 u32 32) u93 93) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5755 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,Z6825,Z2608,Z2608⟩⟩,⟨⟨Z290,Z3763,(R Z7682 u111 111),Z290⟩,⟨Z1127,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1127,Z1127⟩,⟨Z1984,Z6042,Z1984,Z1984⟩,⟨(R u53 Z2754 53),Z6976,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z518,(R (R Z4262 u32 32) u96 96),Z7838,Z518⟩,⟨Z1320,(R (R (R Z5520 u32 32) u93 93) u96 96),Z1320,Z1320⟩,⟨Z2198,Z6382,Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z7119,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z732 77),(R Z4593 u112 112),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1566,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1566,Z1566⟩,⟨(R u14 Z2366 14),(R Z6661 u111 111),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u128 Z3291 128),Z7261,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R Z7561 u111 111),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z5179 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,(R (R Z5783 u106 106) u120 120),Z1871,Z1871⟩,⟨Z2666,Z6852,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3826,(R Z7724 u111 111),Z334⟩,⟨Z1164,Z5407,Z1164,Z1164⟩,⟨Z2026,Z6114,Z2026,Z2026⟩,⟨Z2806,Z7003,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4406 u93 93) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,(R (R Z5573 u93 93) u120 120),Z1347,Z1347⟩,⟨Z2243,Z6454,Z2243,Z2243⟩,⟨(R u57 Z3011 57),(R Z7142 u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4676,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u1 Z1666 1),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2409,Z6726,Z2409,Z2409⟩,⟨Z3355,Z7417,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3677,(R Z7602 u111 111),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1935,(R Z5821 u112 112),Z1935,Z1935⟩,⟨(R Z2713 u120 120),Z6894,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3862,Z7755,(R u68 Z372 68)⟩,⟨Z1189,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1189,Z1189⟩,⟨(R Z2078 u112 112),Z6190,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u117 Z2848 117),Z7049,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u77 Z640 77),(R (R Z4437 u32 32) u96 96),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2292 u106 106),Z6514,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 Z3095 128),Z7188,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨Z877,(R (R (R Z4953 u32 32) u91 91) u96 96),Z877,Z877⟩,⟨Z1744,Z5675,Z1744,Z1744⟩,⟨Z2458,Z6749,Z2458,Z2458⟩,⟨Z3427,Z7439,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R Z7465 u111 111),(R u65 Z21 65)⟩,⟨Z926,Z5003,Z926,Z926⟩,⟨Z1808,Z5724,Z1808,Z1808⟩,⟨Z2574,Z6800,Z2574,Z2574⟩⟩,⟨⟨(R u14 Z248 14),Z3737,Z7656,(R u14 Z248 14)⟩,⟨Z1115,(R (R Z5317 u91 91) u106 106),Z1115,Z1115⟩,⟨Z1966,Z5986,Z1966,Z1966⟩,⟨(R u117 Z2740 117),Z6941,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4137 u32 32) u96 96),Z7801,(R u14 Z459 14)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5505 u91 91) u120 120),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2147,Z6329,Z2147,Z2147⟩,⟨(R u121 Z2940 121),Z7097,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z705,(R (R Z4461 u32 32) u96 96),Z705,Z705⟩,⟨Z1518,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1518,Z1518⟩,⟨Z2354,Z6606,Z2354,Z2354⟩,⟨(R u128 Z3198 128),Z7242,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,Z7501,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R Z5761 u106 106) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩⟩,⟨⟨Z304,Z3780,Z7693,Z304⟩,⟨Z1132,(R Z5373 u106 106),Z1132,Z1132⟩,⟨Z1998,Z6058,Z1998,Z1998⟩,⟨(R u53 Z2758 53),Z6983,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4314 u91 91) u93 93),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1328,(R Z5531 u93 93),Z1328,Z1328⟩,⟨Z2210,Z6406,Z2210,Z2210⟩,⟨(R u57 Z2956 57),(R Z7125 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z737,Z4604,Z737,Z737⟩,⟨Z1570,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1570,Z1570⟩,⟨(R (R Z2395 u106 106) u112 112),Z6674,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R Z7280 u111 111),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3639,Z7574,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),Z5795,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2670,Z6870,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z341 4),Z3830,Z7733,(R u4 Z341 4)⟩,⟨Z1169,(R Z5412 u120 120),Z1169,Z1169⟩,⟨Z2030,Z6130,Z2030,Z2030⟩,⟨(R u53 Z2810 53),Z7022,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4423 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1364,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1364,Z1364⟩,⟨Z2249,Z6466,Z2249,Z2249⟩,⟨(R u57 Z3015 57),(R Z7149 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4692,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u65 Z1698 65),(R Z5656 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z6735,Z2413,Z2413⟩,⟨Z3375,Z7421,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3696,Z7633,(R u68 Z174 68)⟩,⟨Z1079,(R (R Z5244 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1945,(R (R Z5839 u112 112) u120 120),Z1945,Z1945⟩,⟨(R Z2717 u120 120),Z6902,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3873,(R Z7760 u111 111),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R (R Z5447 u91 91) u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6206,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z2880 u64 64),Z7070,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R u77 Z649 77) u78 78) u93 93),(R (R (R Z4442 u32 32) u96 96) u112 112),(R (R (R u77 Z649 77) u78 78) u93 93),(R (R (R u77 Z649 77) u78 78) u93 93)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5605 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2316,Z6526,Z2316,Z2316⟩,⟨(R Z3102 u123 123),Z7192,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z887,(R (R Z4979 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1762 u106 106),Z5685,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2465,Z6759,Z2465,Z2465⟩,⟨Z3462,Z7444,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z7450 u111 111),(R u1 Z5 1)⟩,⟨Z899,(R (R (R Z4984 u32 32) u96 96) u112 112),Z899,Z899⟩,⟨Z1787,(R Z5692 u112 112),Z1787,Z1787⟩,⟨(R Z2477 u64 64),Z6782,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3713,Z7644,(R u65 Z207 65)⟩,⟨Z1098,Z5257,Z1098,Z1098⟩,⟨Z1950,Z5855,Z1950,Z1950⟩,⟨(R u53 Z2725 53),Z6910,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3878,Z7776,(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1231 u120 120),(R (R (R Z5469 u91 91) u106 106) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2093 57),(R Z6222 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2917 57),Z7076,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4449 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1471 u13 13),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2326,Z6549,Z2326,Z2326⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7199 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7474,(R u65 Z28 65)⟩,⟨Z940,(R Z5041 u112 112),Z940,Z940⟩,⟨Z1817,(R Z5733 u112 112),Z1817,Z1817⟩,⟨Z2585,Z6814,Z2585,Z2585⟩⟩,⟨⟨(R Z275 u78 78),Z3754,Z7667,(R Z275 u78 78)⟩,⟨Z1120,(R (R Z5341 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1972,Z6005,Z1972,Z1972⟩,⟨(R u117 Z2745 117),Z6962,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4194 u91 91),(R Z7820 u111 111),(R (R Z491 u78 78) u106 106)⟩,⟨Z1305,(R (R (R Z5513 u32 32) u93 93) u96 96),Z1305,Z1305⟩,⟨Z2158,Z6350,Z2158,Z2158⟩,⟨(R (R u121 Z2945 121) u123 123),Z7108,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z714,(R (R Z4468 u32 32) u96 96),Z714,Z714⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R Z5626 u32 32) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2359,Z6630,Z2359,Z2359⟩,⟨(R Z3232 u64 64),Z7250,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,Z7520,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5122 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R Z5773 u106 106) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,Z6842,Z2645,Z2645⟩⟩,⟨⟨Z322,Z3789,Z7712,Z322⟩,⟨Z1151,Z5391,Z1151,Z1151⟩,⟨Z2009,Z6078,Z2009,Z2009⟩,⟨(R u53 Z2763 53),Z6992,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,(R (R (R Z4369 u32 32) u93 93) u96 96),Z546,Z546⟩,⟨Z1336,(R (R (R Z5547 u93 93) u106 106) u120 120),Z1336,Z1336⟩,⟨Z2230,Z6425,Z2230,Z2230⟩,⟨(R u121 Z2979 121),Z7132,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z748,(R Z4654 u112 112),Z748,Z748⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R Z5642 u32 32) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨Z2402,(R Z6702 u111 111),Z2402,Z2402⟩,⟨Z3333,Z7401,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,Z7588,(R u68 Z163 68)⟩,⟨Z1023,(R Z5224 u93 93),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z5803 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2678,Z6879,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z352 4),Z3840,Z7743,(R u4 Z352 4)⟩,⟨Z1177,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1177,Z1177⟩,⟨Z2050,Z6154,Z2050,Z2050⟩,⟨(R u53 Z2821 53),(R Z7031 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1409,(R (R Z5593 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2267,Z6486,Z2267,Z2267⟩,⟨(R Z3074 u64 64),Z7159,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4714 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R (R Z5665 u106 106) u112 112),Z1720,Z1720⟩,⟨Z2419,Z6740,Z2419,Z2419⟩,⟨Z3412,Z7429,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7456,(R u1 Z12 1)⟩,⟨Z908,(R (R Z4988 u32 32) u96 96),Z908,Z908⟩,⟨Z1793,(R Z5716 u106 106),Z1793,Z1793⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6786,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3725,Z7648,(R u65 Z214 65)⟩,⟨Z1104,(R (R Z5273 u106 106) u120 120),Z1104,Z1104⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u53 Z2731 53),Z6915,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,Z7783,(R u65 Z427 65)⟩,⟨Z1235,(R (R Z5488 u91 91) u112 112),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6302,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2926 57),Z7080,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1505,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨(R Z2342 u111 111),(R Z6558 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R Z3179 u64 64),Z7223,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7479,(R u65 Z32 65)⟩,⟨Z956,(R Z5084 u120 120),Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z5749 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2605,Z6822,Z2605,Z2605⟩⟩,⟨⟨(R Z280 u78 78),Z3760,Z7676,(R Z280 u78 78)⟩,⟨Z1124,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1124,Z1124⟩,⟨Z1976,(R Z6018 u111 111),Z1976,Z1976⟩,⟨(R u117 Z2751 117),(R Z6968 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z514,Z4206,(R Z7834 u111 111),Z514⟩,⟨Z1315,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u120 120),Z1315,Z1315⟩,⟨Z2189,Z6370,Z2189,Z2189⟩,⟨(R u57 Z2949 57),Z7114,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,(R Z4528 u112 112),Z724,Z724⟩,⟨Z1553,(R (R Z5630 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u14 Z2363 14),Z6646,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3237,(R Z7254 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,(R Z7528 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z5126 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),(R Z5777 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2661 u123 123),Z6846,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z330,Z3806,Z7719,Z330⟩,⟨Z1160,Z5403,Z1160,Z1160⟩,⟨Z2022,Z6094,Z2022,Z2022⟩,⟨(R u117 Z2787 117),Z6997,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4374 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1340,(R (R (R Z5568 u93 93) u112 112) u120 120),Z1340,Z1340⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z6438 u111 111),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u57 Z3002 57),Z7139,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4658 u112 112) u120 120),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5646 u32 32) u96 96),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2406,Z6721,Z2406,Z2406⟩,⟨Z3351,Z7412,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3672,(R Z7594 u111 111),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z5808,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2700,Z6890,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z366 68),Z3859,Z7750,(R u68 Z366 68)⟩,⟨Z1181,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1181,Z1181⟩,⟨Z2057,Z6178,Z2057,Z2057⟩,⟨(R u117 Z2845 117),Z7043,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4433 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R (R Z5597 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6506,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u128 Z3091 128),(R Z7164 u111 111),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4924 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,(R Z5670 u106 106),Z1736,Z1736⟩,⟨Z2424,Z6744,Z2424,Z2424⟩,⟨Z3422,Z7434,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,Z7462,(R u1 Z17 1)⟩,⟨Z915,Z4994,Z915,Z915⟩,⟨Z1802,Z5720,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6790 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u14 Z236 14),Z3732,Z7653,(R u14 Z236 14)⟩,⟨Z1110,(R Z5309 u120 120),Z1110,Z1110⟩,⟨Z1963,Z5974,Z1963,Z1963⟩,⟨(R u117 Z2737 117),Z6937,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z440,Z3886,(R Z7791 u111 111),Z440⟩,⟨(R u57 Z1250 57),(R Z5498 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2137,Z6318,Z2137,Z2137⟩,⟨(R u121 Z2933 121),Z7089,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 (R Z675 u13 13) 14),(R (R Z4457 u32 32) u96 96),(R u14 (R Z675 u13 13) 14),(R u14 (R Z675 u13 13) 14)⟩,⟨Z1509,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1509,Z1509⟩,⟨Z2351,Z6586,Z2351,Z2351⟩,⟨Z3183,Z7234,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3574,Z7484,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z5111 u93 93) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5756 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z6826 u111 111),Z2609,Z2609⟩⟩,⟨⟨Z301,Z3775,Z7688,Z301⟩,⟨Z1128,(R (R Z5349 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1986,Z6046,Z1986,Z1986⟩,⟨(R u53 Z2755 53),Z6977,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z523,(R (R Z4263 u32 32) u96 96),(R Z7840 u111 111),Z523⟩,⟨Z1322,(R Z5521 u93 93),Z1322,Z1322⟩,⟨Z2202,Z6386,Z2202,Z2202⟩,⟨(R u57 Z2953 57),Z7122,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 Z733 77),(R Z4596 u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1567,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),Z1567,Z1567⟩,⟨(R u14 Z2367 14),(R Z6662 u111 111),(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u128 (R (R Z3311 u112 112) u120 120) 128),(R Z7262 u111 111),(R u128 (R (R Z3311 u112 112) u120 120) 128),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3632,Z7567,(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R Z5183 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5789 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,(R Z6853 u111 111),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z335 4),Z3827,(R Z7727 u111 111),(R u4 Z335 4)⟩,⟨Z1165,(R Z5408 u120 120),Z1165,Z1165⟩,⟨(R Z2027 u111 111),Z6118,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2807 53),Z7005,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4410 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1349,(R (R Z5582 u93 93) u120 120),Z1349,Z1349⟩,⟨Z2245,Z6456,Z2245,Z2245⟩,⟨(R u57 Z3012 57),Z7146,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4682,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1689 65),(R (R Z5651 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2410,Z6727,Z2410,Z2410⟩,⟨Z3357,Z7418,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3684,Z7612,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R (R Z5241 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z5822 u112 112),Z1937,Z1937⟩,⟨(R Z2714 u120 120),Z6895,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3863,(R Z7756 u111 111),(R u68 Z373 68)⟩,⟨Z1192,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1192,Z1192⟩,⟨(R Z2079 u120 120),Z6194,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z2857 u120 120),(R Z7050 u111 111),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R (R u77 Z646 77) u78 78) u93 93),(R (R Z4438 u32 32) u96 96),(R (R (R u77 Z646 77) u78 78) u93 93),(R (R (R u77 Z646 77) u78 78) u93 93)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R Z2293 u112 112),Z6515,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u128 Z3096 128),Z7189,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z879,(R Z4960 u91 91),Z879,Z879⟩,⟨Z1750,(R Z5676 u120 120),Z1750,Z1750⟩,⟨Z2459,Z6752,Z2459,Z2459⟩,⟨Z3428,Z7440,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7466,(R u65 Z22 65)⟩,⟨Z928,(R Z5005 u112 112),Z928,Z928⟩,⟨Z1813,(R Z5725 u112 112),Z1813,Z1813⟩,⟨Z2576,Z6806,Z2576,Z2576⟩⟩,⟨⟨Z251,Z3738,(R Z7657 u111 111),Z251⟩,⟨Z1116,(R Z5326 u91 91),Z1116,Z1116⟩,⟨Z1967,Z5990,Z1967,Z1967⟩,⟨(R u117 Z2741 117),Z6942,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z464,(R (R Z4138 u32 32) u96 96),Z7803,Z464⟩,⟨Z1288,(R (R (R Z5509 u32 32) u93 93) u96 96),Z1288,Z1288⟩,⟨Z2149,Z6330,Z2149,Z2149⟩,⟨(R u121 Z2941 121),Z7098,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z710,(R (R Z4462 u32 32) u96 96),Z710,Z710⟩,⟨(R u14 Z1519 14),(R (R Z5622 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2355 14),Z6610,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u128 Z3199 128),Z7243,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3582,Z7502,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5118 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5766 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z6834,Z2623,Z2623⟩⟩,⟨⟨Z306,Z3782,(R Z7694 u111 111),Z306⟩,⟨Z1134,(R (R Z5375 u106 106) u112 112),Z1134,Z1134⟩,⟨Z2000,Z6062,Z2000,Z2000⟩,⟨(R u53 Z2759 53),Z6985,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z541,(R (R (R Z4318 u32 32) u91 91) u96 96),Z541,Z541⟩,⟨Z1329,(R Z5533 u93 93),Z1329,Z1329⟩,⟨Z2212,Z6410,Z2212,Z2212⟩,⟨(R u121 Z2973 121),Z7126,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z739,Z4612,Z739,Z739⟩,⟨Z1571,(R (R Z5638 u32 32) u96 96),Z1571,Z1571⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6678 u111 111),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3317,(R Z7284 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,(R Z7575 u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z5210 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z5796 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2671,(R Z6871 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z345 4),Z3831,Z7735,(R u4 Z345 4)⟩,⟨Z1172,(R (R (R (R Z5418 u32 32) u91 91) u93 93) u96 96),Z1172,Z1172⟩,⟨Z2032,Z6138,Z2032,Z2032⟩,⟨(R u53 Z2817 53),Z7023,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4424 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1367,(R (R Z5589 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2253,Z6470,Z2253,Z2253⟩,⟨Z3052,Z7152,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4693 u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1700 65),Z5657,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2414,Z6736,Z2414,Z2414⟩,⟨Z3382,Z7423,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z175,Z3707,Z7634,Z175⟩,⟨Z1087,(R (R Z5245 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1946,(R (R Z5843 u112 112) u120 120),Z1946,Z1946⟩,⟨(R Z2718 u120 120),Z6904,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z384,Z3874,(R Z7763 u111 111),Z384⟩,⟨(R Z1208 u32 32),(R Z5453 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2083,Z6210,Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z7071,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R u77 Z650 77) u78 78) u93 93),(R (R (R Z4444 u32 32) u96 96) u112 112),(R (R (R u77 Z650 77) u78 78) u93 93),(R (R (R u77 Z650 77) u78 78) u93 93)⟩,⟨(R Z1446 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2318 u13 13),Z6534,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7193,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z888,(R (R Z4980 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1763 u106 106),(R Z5687 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2467,Z6760,Z2467,Z2467⟩,⟨Z3469,Z7445,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,Z7451,(R u1 Z6 1)⟩,⟨Z901,(R (R Z4985 u32 32) u96 96),Z901,Z901⟩,⟨Z1788,Z5696,Z1788,Z1788⟩,⟨(R Z2478 u64 64),Z6783,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3716,Z7645,(R u65 Z208 65)⟩,⟨Z1100,(R Z5261 u112 112),Z1100,Z1100⟩,⟨Z1951,(R Z5865 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2726 53),Z6912,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,Z7778,(R u65 Z421 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5474 u91 91) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z6226,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),Z7077,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4450 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R Z1472 u13 13),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u77 Z2328 77),Z6550,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7200,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7475,(R u65 Z29 65)⟩,⟨Z941,(R (R Z5060 u32 32) u96 96),Z941,Z941⟩,⟨Z1818,(R (R Z5734 u112 112) u120 120),Z1818,Z1818⟩,⟨Z2600,Z6819,Z2600,Z2600⟩⟩,⟨⟨(R Z276 u78 78),Z3756,Z7673,(R Z276 u78 78)⟩,⟨Z1121,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1121,Z1121⟩,⟨Z1973,Z6006,Z1973,Z1973⟩,⟨(R u117 Z2747 117),Z6964,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4198 u93 93),Z7821,(R (R Z492 u78 78) u106 106)⟩,⟨Z1311,(R (R (R (R Z5514 u32 32) u93 93) u96 96) u112 112),Z1311,Z1311⟩,⟨Z2159,Z6354,Z2159,Z2159⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨Z715,(R Z4486 u112 112),Z715,Z715⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R Z5627 u32 32) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨Z2360,Z6634,Z2360,Z2360⟩,⟨(R Z3233 u64 64),Z7251,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,Z7522,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z5774 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z6843,Z2649,Z2649⟩⟩,⟨⟨Z327,Z3794,Z7714,Z327⟩,⟨Z1155,(R Z5397 u112 112),Z1155,Z1155⟩,⟨Z2010,Z6082,Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6994,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4370 u32 32) u93 93) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1337,(R (R Z5549 u93 93) u106 106),Z1337,Z1337⟩,⟨(R (R Z2236 u111 111) u123 123),Z6426,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 Z2981 121),Z7133,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z756 u111 111),(R Z4655 u112 112),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z5643 u32 32) u96 96) u120 120),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2403,Z6713,Z2403,Z2403⟩,⟨Z3335,Z7405,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,Z7591,(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R Z5228 u93 93) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),Z5804,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2679,Z6884,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z353 4),Z3841,Z7744,(R u4 Z353 4)⟩,⟨Z1178,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z1178,Z1178⟩,⟨Z2052,(R Z6158 u111 111),Z2052,Z2052⟩,⟨(R u53 Z2822 53),(R Z7034 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z5594 u32 32) u96 96) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2268,Z6494,Z2268,Z2268⟩,⟨(R Z3075 u64 64),(R Z7160 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4906 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5666 u106 106),Z1729,Z1729⟩,⟨Z2420,Z6741,Z2420,Z2420⟩,⟨Z3413,Z7430,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,Z7457,(R u1 Z13 1)⟩,⟨Z911,(R (R Z4989 u32 32) u96 96),Z911,Z911⟩,⟨Z1796,Z5717,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6787,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3727,(R Z7649 u111 111),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1105,(R Z5288 u120 120),Z1105,Z1105⟩,⟨Z1959,Z5958,Z1959,Z1959⟩,⟨(R u53 Z2732 53),Z6933,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R Z7784 u111 111),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z5492 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z7083,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u14 Z1506 14),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2348,Z6562,Z2348,Z2348⟩,⟨(R Z3180 u64 64),Z7228,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R Z7480 u111 111),(R u65 Z33 65)⟩,⟨(R Z964 u91 91),(R (R (R Z5089 u32 32) u91 91) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5753 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,Z6823,Z2606,Z2606⟩⟩,⟨⟨Z281,Z3761,Z7678,Z281⟩,⟨Z1125,(R (R Z5346 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1977,Z6022,Z1977,Z1977⟩,⟨(R u117 Z2752 117),Z6972,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z515,(R Z4214 u106 106),Z7835,Z515⟩,⟨Z1316,(R (R (R Z5518 u32 32) u93 93) u96 96),Z1316,Z1316⟩,⟨Z2194,Z6374,Z2194,Z2194⟩,⟨(R u57 Z2950 57),(R Z7115 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z725,(R Z4566 u106 106),Z725,Z725⟩,⟨Z1564,(R (R Z5631 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u14 Z2364 14),Z6654,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u128 Z3246 128),Z7255,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,Z7540,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z5131 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),(R (R Z5779 u106 106) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2663 u123 123),Z6850,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z332,Z3808,(R Z7720 u111 111),Z332⟩,⟨Z1161,(R Z5404 u120 120),Z1161,Z1161⟩,⟨(R Z2024 u111 111),Z6102,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2788 117),(R Z6998 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4382 u93 93) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1344,(R (R Z5570 u93 93) u112 112),Z1344,Z1344⟩,⟨(R (R Z2241 u111 111) u123 123),Z6442,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u57 Z3003 57),Z7140,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4659 u112 112) u120 120),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1659,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1659,Z1659⟩,⟨Z2407,Z6722,Z2407,Z2407⟩,⟨Z3352,Z7413,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3674,Z7599,(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1917 117),Z5809,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2706,Z6891,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z367 68),Z3860,(R Z7751 u111 111),(R u68 Z367 68)⟩,⟨Z1182,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1182,Z1182⟩,⟨Z2060,Z6182,Z2060,Z2060⟩,⟨(R u117 Z2846 117),Z7044,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z595,(R (R Z4434 u32 32) u96 96),Z595,Z595⟩,⟨Z1435,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1435,Z1435⟩,⟨(R (R Z2290 u106 106) u112 112),Z6510,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3092,(R Z7167 u111 111),Z3092,Z3092⟩⟩,⟨⟨Z859,Z4926,Z859,Z859⟩,⟨Z1738,(R Z5673 u112 112),Z1738,Z1738⟩,⟨Z2455,(R Z6745 u111 111),Z2455,Z2455⟩,⟨Z3424,Z7435,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,Z7463,(R u1 Z18 1)⟩,⟨Z916,(R Z4995 u112 112),Z916,Z916⟩,⟨Z1803,(R Z5721 u120 120),Z1803,Z1803⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6791,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u14 Z242 14),Z3733,Z7654,(R u14 Z242 14)⟩,⟨Z1113,(R (R Z5313 u91 91) u93 93),Z1113,Z1113⟩,⟨Z1964,Z5978,Z1964,Z1964⟩,⟨(R u117 Z2738 117),Z6939,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4072 u32 32) u96 96),Z7792,(R u14 Z447 14)⟩,⟨(R u121 Z1270 121),(R Z5500 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,Z6322,Z2138,Z2138⟩,⟨(R u121 Z2934 121),Z7091,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 (R Z676 u13 13) 14),(R (R Z4458 u32 32) u96 96),(R u14 (R Z676 u13 13) 14),(R u14 (R Z676 u13 13) 14)⟩,⟨(R u14 Z1510 14),(R (R Z5619 u32 32) u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2352 14),(R Z6589 u111 111),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u128 Z3196 128),(R Z7235 u111 111),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3575,(R Z7486 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z5115 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R Z5758 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2610,Z6829,Z2610,Z2610⟩⟩,⟨⟨Z302,Z3776,Z7691,Z302⟩,⟨Z1129,(R (R Z5350 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1990,Z6050,Z1990,Z1990⟩,⟨(R u53 Z2756 53),Z6978,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z526,Z4291,(R Z7843 u111 111),Z526⟩,⟨Z1325,(R (R Z5525 u93 93) u112 112),Z1325,Z1325⟩,⟨Z2204,Z6394,Z2204,Z2204⟩,⟨(R u57 Z2954 57),Z7123,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u77 Z734 77),Z4600,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1568,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1568,Z1568⟩,⟨(R u14 Z2368 14),Z6666,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R Z7275 u111 111),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,Z7568,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z5188 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5792 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z6859,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),Z3828,Z7728,(R u4 Z339 4)⟩,⟨Z1166,Z5409,Z1166,Z1166⟩,⟨(R Z2028 u111 111),Z6122,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2808 53),(R Z7006 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4421 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1358,(R (R Z5583 u93 93) u120 120),Z1358,Z1358⟩,⟨Z2247,Z6458,Z2247,Z2247⟩,⟨(R u57 Z3013 57),Z7147,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4686,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2411,Z6733,Z2411,Z2411⟩,⟨Z3359,Z7419,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3691,Z7619,(R u68 Z172 68)⟩,⟨(R Z1070 u93 93),(R (R Z5242 u32 32) u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1939,Z5823,Z1939,Z1939⟩,⟨(R Z2715 u120 120),Z6897,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3866,Z7757,(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6196,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z2875,Z7068,Z2875,Z2875⟩⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R Z4439 u32 32) u96 96),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z5603 u32 32) u96 96),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6518,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u128 Z3097 128),Z7190,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z882,(R Z4961 u91 91),Z882,Z882⟩,⟨(R Z1760 u106 106),Z5679,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2461,Z6754,Z2461,Z2461⟩,⟨Z3430,(R Z7441 u111 111),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,Z7468,(R u65 Z24 65)⟩,⟨Z932,Z5006,Z932,Z932⟩,⟨Z1814,(R Z5728 u120 120),Z1814,Z1814⟩,⟨Z2581,Z6808,Z2581,Z2581⟩⟩,⟨⟨Z257,Z3739,Z7661,Z257⟩,⟨Z1117,(R (R (R Z5327 u32 32) u93 93) u96 96),Z1117,Z1117⟩,⟨Z1968,Z5994,Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R Z6943 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4151 u106 106),Z7804,(R Z487 u78 78)⟩,⟨Z1299,(R (R (R Z5510 u32 32) u93 93) u96 96),Z1299,Z1299⟩,⟨Z2151,Z6334,Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z7101,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z711,(R (R Z4464 u32 32) u96 96),Z711,Z711⟩,⟨(R u14 Z1520 14),(R (R Z5623 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2356,Z6614,Z2356,Z2356⟩,⟨(R u128 Z3200 128),Z7244,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,Z7503,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5119 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R (R Z5768 u106 106) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,Z6835,Z2634,Z2634⟩⟩,⟨⟨Z315,Z3784,Z7699,Z315⟩,⟨Z1135,(R Z5376 u106 106),Z1135,Z1135⟩,⟨Z2001,Z6070,Z2001,Z2001⟩,⟨(R u53 Z2760 53),Z6986,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4352 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1330,(R (R Z5535 u93 93) u112 112),Z1330,Z1330⟩,⟨Z2217,Z6414,Z2217,Z2217⟩,⟨(R u121 Z2974 121),Z7128,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u77 Z742 77),Z4613,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨Z1572,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1572,Z1572⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6682,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3325,(R Z7287 u111 111),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,Z7576,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z5211 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),(R Z5800 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2672,Z6874,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z346 4),Z3833,Z7736,(R u4 Z346 4)⟩,⟨Z1173,(R (R (R Z5424 u91 91) u93 93) u112 112),Z1173,Z1173⟩,⟨Z2033,Z6142,Z2033,Z2033⟩,⟨(R u53 Z2818 53),(R Z7024 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4425 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,(R (R Z5590 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2254,Z6474,Z2254,Z2254⟩,⟨Z3067,Z7154,Z3067,Z3067⟩⟩,⟨⟨Z811,(R Z4694 u120 120),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5662,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2415,Z6737,Z2415,Z2415⟩,⟨Z3384,Z7424,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3708,(R Z7640 u111 111),(R u1 Z176 1)⟩,⟨Z1088,(R (R Z5246 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1947,(R (R Z5849 u112 112) u120 120),Z1947,Z1947⟩,⟨(R u53 Z2721 53),Z6905,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z387,Z3875,Z7764,Z387⟩,⟨Z1209,(R (R Z5457 u91 91) u112 112),Z1209,Z1209⟩,⟨(R u57 Z2086 57),Z6213,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,Z7072,Z2882,Z2882⟩⟩,⟨⟨(R (R u77 Z651 77) u93 93),(R (R Z4445 u32 32) u96 96),(R (R u77 Z651 77) u93 93),(R (R u77 Z651 77) u93 93)⟩,⟨Z1449,(R (R Z5607 u32 32) u96 96),Z1449,Z1449⟩,⟨(R Z2319 u13 13),Z6538,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7194,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z890,(R (R (R Z4981 u32 32) u96 96) u106 106),Z890,Z890⟩,⟨(R Z1764 u106 106),(R Z5688 u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2469,Z6779,Z2469,Z2469⟩,⟨Z3471,Z7447,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7453,(R u1 Z8 1)⟩,⟨Z903,(R (R Z4986 u32 32) u96 96),Z903,Z903⟩,⟨Z1789,(R Z5704 u120 120),Z1789,Z1789⟩,⟨(R Z2480 u64 64),Z6784,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3718,Z7646,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1101,Z5263,Z1101,Z1101⟩,⟨Z1954,Z5895,Z1954,Z1954⟩,⟨(R u53 Z2728 53),Z6913,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R Z7779 u111 111),(R u65 Z422 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5476 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2121 121),Z6294,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2921 57),Z7078,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4451 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1473 u13 13),(R (R (R Z5612 u32 32) u96 96) u106 106),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R u77 Z2330 77),Z6551,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7220,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R Z7476 u111 111),(R u65 Z30 65)⟩,⟨Z942,(R (R Z5075 u32 32) u96 96),Z942,Z942⟩,⟨(R u4 Z1822 4),(R Z5737 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,Z6820,Z2601,Z2601⟩⟩,⟨⟨Z277,Z3758,Z7674,Z277⟩,⟨Z1122,(R (R Z5343 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1974,Z6010,Z1974,Z1974⟩,⟨(R u117 Z2748 117),Z6965,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z493,(R (R Z4202 u32 32) u96 96),(R Z7824 u111 111),Z493⟩,⟨Z1312,(R (R (R Z5515 u32 32) u93 93) u96 96),Z1312,Z1312⟩,⟨Z2161,Z6358,Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z7111,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z722,Z4506,Z722,Z722⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R (R Z5628 u32 32) u96 96) u120 120),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R u14 Z2361 14),Z6638,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3234 u64 64),Z7252,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,Z7525,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5124 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),(R (R Z5775 u106 106) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z6844,Z2658,Z2658⟩⟩,⟨⟨Z328,Z3799,(R Z7715 u111 111),Z328⟩,⟨Z1157,(R Z5398 u112 112),Z1157,Z1157⟩,⟨Z2013,Z6086,Z2013,Z2013⟩,⟨(R u117 Z2785 117),Z6995,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4371 u32 32) u93 93) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1338,(R (R Z5562 u93 93) u120 120),Z1338,Z1338⟩,⟨(R (R Z2238 u111 111) u123 123),Z6430,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u57 Z3000 57),(R Z7134 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z758,(R Z4656 u112 112),Z758,Z758⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R Z5644 u32 32) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨Z2404,Z6716,Z2404,Z2404⟩,⟨Z3337,Z7407,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,Z7592,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R (R Z5235 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z5805,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2690,Z6886,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z361 68),Z3854,Z7748,(R u68 Z361 68)⟩,⟨Z1179,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1179,Z1179⟩,⟨Z2055,Z6162,Z2055,Z2055⟩,⟨(R u117 Z2843 117),Z7038,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1418,(R (R Z5595 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2276,Z6498,Z2276,Z2276⟩,⟨(R u128 Z3089 128),Z7161,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4908 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,(R Z5667 u106 106),Z1734,Z1734⟩,⟨Z2421,Z6742,Z2421,Z2421⟩,⟨Z3417,(R Z7431 u111 111),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7458 u111 111),(R u1 Z14 1)⟩,⟨Z913,(R (R Z4990 u32 32) u96 96),Z913,Z913⟩,⟨Z1797,(R Z5718 u112 112),Z1797,Z1797⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6788,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3729,Z7650,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1107,(R (R Z5294 u112 112) u120 120),Z1107,Z1107⟩,⟨Z1961,Z5962,Z1961,Z1961⟩,⟨(R u53 Z2735 53),Z6934,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3884,Z7787,(R u77 (R u65 Z430 65) 77)⟩,⟨(R u57 Z1242 57),(R (R Z5493 u91 91) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z6310,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z7085,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1507,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨Z2349,Z6570,Z2349,Z2349⟩,⟨(R Z3181 u64 64),Z7229,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,Z7481,(R u65 Z34 65)⟩,⟨Z966,(R Z5101 u91 91),Z966,Z966⟩,⟨(R u4 Z1831 4),(R (R Z5754 u106 106) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,Z6824,Z2607,Z2607⟩⟩,⟨⟨Z289,Z3762,(R Z7679 u111 111),Z289⟩,⟨Z1126,(R (R Z5347 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1982,Z6034,Z1982,Z1982⟩,⟨Z2753,Z6973,Z2753,Z2753⟩⟩,⟨⟨Z517,(R (R Z4261 u32 32) u96 96),(R Z7837 u111 111),Z517⟩,⟨Z1319,(R (R (R Z5519 u32 32) u93 93) u96 96),Z1319,Z1319⟩,⟨Z2196,Z6378,Z2196,Z2196⟩,⟨(R u57 Z2951 57),Z7118,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z728 u13 13),(R (R Z4574 u106 106) u120 120),(R Z728 u13 13),(R Z728 u13 13)⟩,⟨Z1565,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1565,Z1565⟩,⟨Z2365,Z6658,Z2365,Z2365⟩,⟨(R (R Z3263 u111 111) u123 123),Z7259,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,Z7553,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5158 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,(R Z5780 u106 106),Z1865,Z1865⟩,⟨(R Z2665 u123 123),Z6851,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z333,Z3823,Z7723,Z333⟩,⟨Z1163,Z5405,Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z6110,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2789 117),Z7002,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4398 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,(R (R Z5571 u93 93) u112 112),Z1346,Z1346⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7141,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4674,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1663 1),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2408,Z6725,Z2408,Z2408⟩,⟨Z3353,Z7414,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3675,Z7601,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,(R (R Z5819 u112 112) u120 120),Z1924,Z1924⟩,⟨Z2707,Z6892,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z371 68),Z3861,Z7754,(R u68 Z371 68)⟩,⟨Z1186,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1186,Z1186⟩,⟨(R (R Z2077 u112 112) u120 120),Z6186,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u117 Z2847 117),Z7048,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u77 Z638 77),(R (R Z4436 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1436,(R (R Z5599 u32 32) u96 96),Z1436,Z1436⟩,⟨(R (R Z2291 u106 106) u112 112),Z6513,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3093,Z7168,Z3093,Z3093⟩⟩,⟨⟨Z864,(R (R Z4939 u32 32) u96 96),Z864,Z864⟩,⟨Z1741,Z5674,Z1741,Z1741⟩,⟨Z2456,Z6746,Z2456,Z2456⟩,⟨Z3425,Z7438,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7464,(R u65 Z20 65)⟩,⟨Z917,Z5001,Z917,Z917⟩,⟨Z1805,Z5723,Z1805,Z1805⟩,⟨Z2560,Z6796,Z2560,Z2560⟩⟩,⟨⟨(R u14 Z243 14),Z3735,Z7655,(R u14 Z243 14)⟩,⟨Z1114,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1114,Z1114⟩,⟨Z1965,Z5982,Z1965,Z1965⟩,⟨(R u117 Z2739 117),Z6940,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4134 u93 93),Z7797,(R u14 Z453 14)⟩,⟨(R u121 Z1271 121),(R Z5502 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z6326,Z2145,Z2145⟩,⟨(R u121 Z2939 121),Z7095,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u14 (R Z677 u13 13) 14),(R (R Z4460 u32 32) u96 96),(R u14 (R Z677 u13 13) 14),(R u14 (R Z677 u13 13) 14)⟩,⟨(R u14 Z1517 14),(R (R Z5620 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2353,Z6602,Z2353,Z2353⟩,⟨(R u128 Z3197 128),Z7238,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3577,Z7499,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R Z5116 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1837 4),(R Z5759 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2611,Z6830,Z2611,Z2611⟩⟩,⟨⟨Z303,Z3778,Z7692,Z303⟩,⟨Z1130,(R (R Z5351 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1995,Z6054,Z1995,Z1995⟩,⟨(R u53 Z2757 53),(R Z6979 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z532,Z4309,Z532,Z532⟩,⟨Z1326,(R (R Z5528 u93 93) u120 120),Z1326,Z1326⟩,⟨Z2207,Z6402,Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z7124,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z736,Z4602,Z736,Z736⟩,⟨Z1569,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1569,Z1569⟩,⟨Z2382,Z6673,Z2382,Z2382⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),Z7279,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,Z7569,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5793,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2669,Z6865,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z340 4),Z3829,(R Z7730 u111 111),(R u4 Z340 4)⟩,⟨Z1167,Z5411,Z1167,Z1167⟩,⟨(R Z2029 u111 111),Z6126,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2809 53),Z7016,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4422 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1363,(R (R Z5587 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2248,Z6462,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z7148,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4690,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1694 65),Z5654,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2412,Z6734,Z2412,Z2412⟩,⟨Z3373,(R Z7420 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3692,(R Z7620 u111 111),(R u68 Z173 68)⟩,⟨Z1076,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨Z1942,(R Z5838 u112 112),Z1942,Z1942⟩,⟨Z2716,(R Z6898 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z378 68),Z3868,Z7759,(R u68 Z378 68)⟩,⟨Z1205,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1205,Z1205⟩,⟨(R (R Z2081 u112 112) u120 120),Z6202,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z2878,Z7069,Z2878,Z2878⟩⟩,⟨⟨(R (R (R u77 Z648 77) u78 78) u93 93),(R (R (R Z4441 u32 32) u96 96) u112 112),(R (R (R u77 Z648 77) u78 78) u93 93),(R (R (R u77 Z648 77) u78 78) u93 93)⟩,⟨(R Z1444 u91 91),(R (R (R Z5604 u32 32) u96 96) u120 120),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2295,(R Z6522 u111 111),Z2295,Z2295⟩,⟨Z3098,Z7191,Z3098,Z3098⟩⟩,⟨⟨Z885,(R (R (R Z4966 u32 32) u93 93) u96 96),Z885,Z885⟩,⟨Z1761,(R Z5683 u120 120),Z1761,Z1761⟩,⟨Z2463,Z6755,Z2463,Z2463⟩,⟨Z3456,Z7442,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,Z7470,(R u65 Z25 65)⟩,⟨Z935,Z5007,Z935,Z935⟩,⟨Z1815,Z5731,Z1815,Z1815⟩,⟨Z2582,Z6809,Z2582,Z2582⟩⟩,⟨⟨Z264,Z3741,Z7663,Z264⟩,⟨Z1118,(R (R Z5336 u93 93) u120 120),Z1118,Z1118⟩,⟨Z1970,Z5998,Z1970,Z1970⟩,⟨(R u117 Z2743 117),Z6944,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4166,Z7806,(R (R Z488 u78 78) u106 106)⟩,⟨Z1300,(R (R (R (R Z5511 u32 32) u93 93) u96 96) u106 106),Z1300,Z1300⟩,⟨Z2154,(R Z6338 u111 111),Z2154,Z2154⟩,⟨(R u121 Z2943 121),Z7103,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z712,(R (R Z4465 u32 32) u96 96),Z712,Z712⟩,⟨Z1544,(R (R Z5624 u32 32) u96 96),Z1544,Z1544⟩,⟨(R u14 Z2357 14),(R Z6618 u111 111),(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨Z3209,Z7248,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,Z7510,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5770 u106 106) u112 112) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,Z6839,Z2635,Z2635⟩⟩,⟨⟨Z316,Z3786,Z7701,Z316⟩,⟨Z1137,(R Z5379 u106 106),Z1137,Z1137⟩,⟨Z2004,Z6074,Z2004,Z2004⟩,⟨(R u53 Z2761 53),Z6988,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4354 u91 91) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1334,(R (R Z5538 u93 93) u120 120),Z1334,Z1334⟩,⟨Z2219,Z6418,Z2219,Z2219⟩,⟨(R u121 Z2976 121),Z7129,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u77 Z743 77),(R Z4650 u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1573,(R (R Z5640 u32 32) u96 96),Z1573,Z1573⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6690 u111 111),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3327,(R Z7290 u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,Z7582,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R Z5215 u91 91) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z5801 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2673,(R Z6875 u111 111),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z347 4),Z3835,(R Z7738 u111 111),(R u4 Z347 4)⟩,⟨Z1175,(R (R (R Z5427 u91 91) u93 93) u120 120),Z1175,Z1175⟩,⟨Z2038,Z6146,Z2038,Z2038⟩,⟨(R u53 Z2819 53),Z7025,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4426 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1396,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1396,Z1396⟩,⟨Z2264,Z6478,Z2264,Z2264⟩,⟨Z3072,(R Z7155 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),Z4702,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,(R Z5663 u106 106),Z1706,Z1706⟩,⟨Z2417,Z6738,Z2417,Z2417⟩,⟨Z3385,Z7425,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3710,Z7641,(R u65 Z202 65)⟩,⟨Z1090,Z5247,Z1090,Z1090⟩,⟨Z1948,(R Z5853 u120 120),Z1948,Z1948⟩,⟨(R u53 Z2722 53),Z6907,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3876,(R Z7766 u111 111),(R u1 Z389 1)⟩,⟨Z1211,(R (R Z5467 u91 91) u106 106),Z1211,Z1211⟩,⟨(R u57 Z2089 57),Z6214,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2883 u64 64),Z7073,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4446 u32 32) u96 96),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1469,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨(R Z2320 u13 13),Z6542,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7197,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z895,(R (R Z4982 u32 32) u96 96),Z895,Z895⟩,⟨Z1765,(R (R Z5689 u112 112) u120 120),Z1765,Z1765⟩,⟨Z2472,Z6780,Z2472,Z2472⟩,⟨Z3488,Z7448,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37039 ok37039)
