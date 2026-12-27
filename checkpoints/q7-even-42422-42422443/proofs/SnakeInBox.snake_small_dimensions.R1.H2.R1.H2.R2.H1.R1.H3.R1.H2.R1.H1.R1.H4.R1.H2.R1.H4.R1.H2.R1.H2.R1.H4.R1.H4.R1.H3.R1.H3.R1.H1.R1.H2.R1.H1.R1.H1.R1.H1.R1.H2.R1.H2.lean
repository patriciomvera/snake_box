import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34499 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 120956211675156) (lf 90117)) (node (lf 10625756950164884652056) (lf 86864371630108) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15638012103) (lf 1026916379263418414) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 1022407284762116108) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1253521) (lf 3375473) (lf 990888685379911706) (lf 1253521)) (node (lf 12550791339) (lf 113257751363612) (lf 12550791339) (lf 12550791339)) (node (lf 16174915785) (lf 13690830902) (lf 16174915785) (lf 16174915785)) (node (lf 8523751535) (lf 1022435873809694758) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187983) (lf 10604306462) (lf 990895283255083046) (lf 1187983)) (node (lf 16443187365) (lf 963857187447685150) (lf 16443187365) (lf 16443187365)) (node (lf 122609976631495) (lf 123157785346106) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007269) (lf 6124994649384040972300) (lf 2007269) (lf 2007269))) (node (node (lf 14564139161) (lf 102263507845178) (lf 8560262135479863541828) (lf 14564139161)) (node (lf 69823216672799) (lf 1135002771930857516) (lf 69823216672799) (lf 69823216672799)) (node (lf 1144037465621381278) (lf 9372026969911710318676) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227913) (lf 6493947546356924235790) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3457357) (lf 84672461881366) (lf 1204359)) (node (lf 8338730055520019054755) (lf 102258474057756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 9298077843139431333934) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 1022413881966198798) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 3473785) (lf 14899429402) (lf 10403045515)) (node (lf 26941189316623) (lf 15033171996) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 1080981565829988406) (lf 14295916691) (lf 14295916691)) (node (lf 17114718415) (lf 15235252284) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 1105964) (lf 8560136023695180660784) (lf 12013723795)) (node (lf 30239992635415) (lf 9297996769550045495326) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 1135009369001230394) (lf 53332287348809) (lf 53332287348809)) (node (lf 139654554501334) (lf 7969714092754625363980) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 18143888236557) (lf 1026937269984591879) (lf 15571075176) (lf 18143888236557)) (node (lf 13356277955) (lf 12482723884) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1135024762164019286) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 7231916388498450808846) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3178841) (lf 7969786155846221561878) (lf 1351813)) (node (lf 127005338427555) (lf 102258474139676) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306960629901) (lf 125356003328046) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 1022413882503069718) (lf 1941707) (lf 1941707))) (node (node (lf 79174300680324) (lf 3506559) (lf 8560181050895361425440) (lf 79174300680324)) (node (lf 1071953480082866318) (lf 126451891093532) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 121510599237829) (lf 1080989262411497526) (lf 121510599237829) (lf 121510599237829)) (node (lf 958547) (lf 124809469689944) (lf 958547) (lf 958547))) (node (node (lf 47832447049751) (lf 11678048302) (lf 103366441533496) (lf 47832447049751)) (node (lf 34638710399019) (lf 117658348077086) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622509721) (lf 1135019264605880396) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675347516) (lf 990893082486964236) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 18144022421519) (lf 16107233392) (lf 18144022421519) (lf 18144022421519)) (node (lf 125908377215173) (lf 1026938369496236076) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076771388835266596) (lf 139653412798566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 108861181181966) (lf 3195173) (lf 3195173)))) (node (node (node (lf 139269) (lf 3457381) (lf 118757322850326) (lf 139269)) (node (lf 7046897705) (lf 12482723868) (lf 7046897705) (lf 7046897705)) (node (lf 14966972559) (lf 9371981913024715604014) (lf 14966972559) (lf 14966972559)) (node (lf 7584194605) (lf 124805307678752) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198828687) (lf 125353386082332) (lf 11006361636) (lf 113811198828687)) (node (lf 3959873587) (lf 1134993975837818910) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 7822347331036307374138) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 6124958620587021942796) (lf 2056371) (lf 2056371))) (node (node (lf 5972893719) (lf 126452763508790) (lf 8560262131081817030716) (lf 5972893719)) (node (lf 33539064438813) (lf 8855473070163815612446) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553499295948) (lf 117661971955796) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310388959) (lf 1044956069225103372) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122606218076303) (lf 1035953267547095140) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023109831) (lf 1080989262411497516) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288167) (lf 9372026978707803340900) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211569) (lf 7969714097152671875092) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 108861583835156) (lf 155659)) (node (lf 10805829777) (lf 918821190502694940) (lf 10805829777) (lf 10805829777)) (node (lf 1777865) (lf 1135002771930923054) (lf 1777865) (lf 1777865)) (node (lf 66528037642313) (lf 124803965501452) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1646745) (lf 3482023) (lf 990895282449776666) (lf 1646745)) (node (lf 837765199679471754) (lf 1035944469373550620) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079625) (lf 954876376337989686) (lf 16175079625) (lf 16175079625)) (node (lf 7449927759) (lf 1022425978875985968) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879587985) (lf 86870345056286) (lf 11140579366) (lf 11879587985)) (node (lf 846777896962130068) (lf 1035914782559354910) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 122609976533143) (lf 12483231802) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 999881590043754508) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397643) (lf 1144016568994218042) (lf 127556503011396) (lf 32437539397643)) (node (lf 12685090977) (lf 117653515976748) (lf 12685090977) (lf 12685090977)) (node (lf 193520556769312) (lf 126458199326806) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195149) (lf 84671925010446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3440975) (lf 7969714098252183502870) (lf 1335435)) (node (lf 15369281699) (lf 117653515894812) (lf 15369281699) (lf 15369281699)) (node (lf 1495254455082844172) (lf 8486430111093989425198) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 893027) (lf 1044959917650018318) (lf 893027) (lf 893027))) (node (node (lf 13624369291) (lf 3375485) (lf 91270202834976) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 983068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 15033172022) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 811070) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 138547391594540) (lf 11811668016) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 7896134291938117009438) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426865737) (lf 117661435084876) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164280) (lf 87970325725196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 14362386518) (lf 33537051025421) (lf 33537051025421)) (node (lf 8338874188302428700867) (lf 1135009369000722476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 131956428636256) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 96766553096206) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3342681) (lf 990893083158052886) (lf 188423)) (node (lf 1035923583082487942) (lf 442396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1504262753983479878) (lf 138550143057966) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 1958091) (lf 1044959918186889238) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 86870478536732) (lf 14765260832) (lf 1171471)) (node (lf 62125695688749) (lf 1135039055815114780) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 126451891093558) (lf 119311307415701) (lf 119311307415701)) (node (lf 679987) (lf 16846094424) (lf 679987) (lf 679987))) (node (node (lf 84023517546408279848181766) (lf 1080959577006932014) (lf 118759604551736) (lf 84023517546408279848181766)) (node (lf 94905178124558541550600218) (lf 9298122870339612098590) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8265118743802991411352) (lf 954876378753957966) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1711436585663037500) (lf 999902480764993548) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 34636696870935) (lf 16912449543) (lf 34636696870935) (lf 34636696870935)) (node (lf 8412670170696942895236) (lf 1135024762163740716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 16912449656) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309863) (lf 1044957168870948878) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335897) (lf 3424615) (lf 14899396630) (lf 335897)) (node (lf 15637749927) (lf 1135009369000722460) (lf 15637749927) (lf 15637749927)) (node (lf 131406606491791) (lf 1144009971320422446) (lf 131406606491791) (lf 131406606491791)) (node (lf 8389501005) (lf 1044959918857977888) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842271574581174406) (lf 138547525812252) (lf 14899511332) (lf 7600842271574581174406)) (node (lf 1466515) (lf 7600842271570151194654) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 9298086856935755857978) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9224480056518695862450) (lf 990869992742436876) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 138546787041285) (lf 14899707964) (lf 3825475609)) (node (lf 1548475) (lf 9298239963929923944478) (lf 1548475) (lf 1548475)) (node (lf 140202833862871) (lf 131955623329876) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204511707358) (lf 990873291411587086) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 999887088878043286) (lf 1144039658604183652) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8486466157489772093574) (lf 1144040757645852716) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 9298240003512342544486) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522871) (lf 90169885884436) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 14765162516) (lf 548883)) (node (lf 15100813457) (lf 10603446300) (lf 15100813457) (lf 15100813457)) (node (lf 5302231115) (lf 102266258800686) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 1044959917515800588) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1006739467) (lf 3391859) (lf 120956614328346) (lf 1006739467)) (node (lf 33538393350157) (lf 14362001436) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080977173958426768) (lf 1144027563506122806) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 7449731119) (lf 1044959919931719728) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 95666437472300) (lf 14765309990) (lf 1543675923)) (node (lf 1098981675118133396) (lf 7600896314765679738910) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8191327264458147414166) (lf 9371954898024021098554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 6936669403027247153164) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008776331) (lf 1135019265209892940) (lf 14899789894) (lf 102815008776331)) (node (lf 12617973936) (lf 131948911968300) (lf 12617973936) (lf 12617973936)) (node (lf 193520556769312) (lf 139652339056726) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211535) (lf 999887087736193038) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3424597) (lf 87970996813846) (lf 1597603)) (node (lf 56628540203047) (lf 126450682658844) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 8486457132691753697326) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 1022405086275698708) (lf 909387) (lf 909387))) (node (node (lf 42333143932939) (lf 3473789) (lf 999902482107170848) (lf 42333143932939)) (node (lf 97318524477583) (lf 1080987063388209180) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623812) (lf 983094) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1657386792662138928) (lf 15235317828) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182728842672787832836) (lf 95666571755566) (lf 7969885249331675054128) (lf 10182728842672787832836)) (node (lf 1405154423445192728) (lf 927828392710619166) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103971162662587912732344344) (lf 131955086458956) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 747674508118507532) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 1035945571099918422) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926090784102505085681668) (lf 1008918473160097836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 126459138850916) (lf 1876195) (lf 1876195)) (node (lf 3391773) (lf 999902480899211278) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3440993) (lf 103364159832086) (lf 1237127)) (node (lf 3288670247) (lf 131948911968284) (lf 3288670247) (lf 3288670247)) (node (lf 12322920480632667160590) (lf 9298167915131978907694) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056395) (lf 1022413882771505178) (lf 2056395) (lf 2056395))) (node (node (lf 81605370723237347941498886) (lf 9060139036) (lf 91270471270436) (lf 81605370723237347941498886)) (node (lf 11216124826914795094032) (lf 1144052852273938460) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9003002018649834406084) (lf 138546787582006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007267) (lf 127558584352872) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 1144009971924451374) (lf 120958896029756) (lf 7895918115861830975622)) (node (lf 103916399583387) (lf 131951999451166) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627771322520) (lf 126457662455886) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1139548160517701820) (lf 9395748876) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 88521357615255) (lf 17046683655) (lf 88521357615255) (lf 88521357615255)) (node (lf 98530627489893313900199942) (lf 16107044908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 8855464099248444571744) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 6789077440436839301140) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187975) (lf 3178857) (lf 7969714100451206758426) (lf 1187975)) (node (lf 12416589993) (lf 1026932871938015260) (lf 12416589993) (lf 12416589993)) (node (lf 16174932173) (lf 963872580610506806) (lf 16174932173) (lf 16174932173)) (node (lf 16980517101) (lf 1022413883442593828) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214731791) (lf 783713205506916382) (lf 999895885439959078) (lf 2214731791)) (node (lf 12416606357) (lf 8486285987109820284958) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 8486457139288823463994) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 6051198665889813790732) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 139646903238710) (lf 120960775290942) (lf 10805780631)) (node (lf 34638576148527) (lf 9372080983420424912926) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862815) (lf 8486529211176512684116) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260675) (lf 6051207674188580175886) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1135033558861054054) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 1144052852273938476) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 9372081023002843512934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 96766955749396) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 6125012669280108625942) (lf 1204357)) (node (lf 11476967587) (lf 86869471903772) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 837765196256067630) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1022401787338113038) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 3375481) (lf 8560262112390119358490) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 1080981565829988380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728595) (lf 1135023662652096566) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 124809335210040) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 102263507337260) (lf 8560118009296671146032) (lf 10403094675)) (node (lf 31339772796951) (lf 8412553054010376405022) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 9371972912422530613306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 8559982881516640485388) (lf 7986667575) (lf 7986667575))) (node (node (lf 102265185853578) (lf 963886874261880839) (lf 14899937368) (lf 102265185853578)) (node (lf 103366442483872) (lf 918836583665713196) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101321433) (lf 8486529212276024311894) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 6789149494732342476814) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3408215) (lf 990883187553255446) (lf 303109)) (node (lf 88859811120685952419553286) (lf 139646432804892) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906611405) (lf 963865985822670894) (lf 15906611405) (lf 15906611405)) (node (lf 109412288176133264657432618) (lf 16845537300) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 10737926176) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 125352379449372) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237843) (lf 1080987063388209206) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175177905) (lf 15235334214) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295408787) (lf 927837189676056622) (lf 14765391920) (lf 14295408787)) (node (lf 1515689) (lf 8486457123895660675102) (lf 1515689) (lf 1515689)) (node (lf 123709622509781) (lf 9371972922318135263308) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089211) (lf 7969786150348663422988) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 1135020364117164076) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 139653278580836) (lf 1876069) (lf 1876069)) (node (lf 3178785) (lf 122055320649742) (lf 3178785) (lf 3178785)))) (node (node (node (lf 139271) (lf 3539297) (lf 107762206408726) (lf 139271)) (node (lf 3825541157) (lf 918836583665713180) (lf 3825541157) (lf 3825541157)) (node (lf 14966972615) (lf 1026916380605972526) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 16845586458) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 116557158711324) (lf 999900283352317988) (lf 113810124972175)) (node (lf 16174686377) (lf 927828389891768350) (lf 16174686377) (lf 16174686377)) (node (lf 9003002017000365523092) (lf 112162668904506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023635) (lf 16846225512) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 1105974) (lf 107764756545596) (lf 1253401)) (node (lf 1126003273486385306) (lf 9371954882630858309662) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 139103053717709) (lf 139651802185806) (lf 139103053717709) (lf 139103053717709)) (node (lf 14093884496544902529086) (lf 999917873928011788) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122606352326807) (lf 123153356161031) (lf 122606352326807) (lf 122606352326807)) (node (lf 127007083520195) (lf 1035951066443415596) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563297027211302) (lf 1035953266674679908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 990876590349172756) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1187973) (lf 3391851) (lf 90170288537626) (lf 1187973)) (node (lf 3154485291) (lf 1144026463994478620) (lf 3154485291) (lf 3154485291)) (node (lf 16175079631) (lf 1080966172666970166) (lf 16175079631) (lf 16175079631)) (node (lf 16980484301) (lf 1022413883576811558) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288604689) (lf 963857187447488517) (lf 990893084231794726) (lf 3288604689)) (node (lf 12685090981) (lf 9371729702649489375262) (lf 12685090981) (lf 12685090981)) (node (lf 122610110881943) (lf 8855401027962940342330) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549861) (lf 999880490532110348) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393365) (lf 12483354682) (lf 1802302) (lf 12416393365)) (node (lf 69823216705583) (lf 11677319212) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699514015) (lf 8855473099850629562452) (lf 140202699514015) (lf 140202699514015)) (node (lf 3547567) (lf 7305586271203111387150) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 1144046255673950320) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159881) (lf 954858784151748654) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 1022398488668962828) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 990895282047123476) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 9932619796) (lf 90119)) (node (lf 10625756950164884619280) (lf 783713199668314140) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646789) (lf 1035923578652377134) (lf 1646789) (lf 1646789)) (node (lf 66528037642341) (lf 1022408384273760268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1384593) (lf 3408241) (lf 96767358402586) (lf 1384593)) (node (lf 11745452171) (lf 1135020364117164060) (lf 11745452171) (lf 11745452171)) (node (lf 16175079629) (lf 1026932871938015286) (lf 16175079629) (lf 16175079629)) (node (lf 7584211023) (lf 1044959919260631078) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 1008893186875850782) (lf 103365233573926) (lf 10805715085)) (node (lf 16443187349) (lf 10603642910) (lf 16443187349) (lf 16443187349)) (node (lf 122609976631447) (lf 125356808634426) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007253) (lf 6493929530858903093260) (lf 2007253) (lf 2007253))) (node (node (lf 7969822190145161576596) (lf 1135009369605242938) (lf 14765555780) (lf 7969822190145161576596)) (node (lf 69823216607263) (lf 1144009971319816236) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915261587614) (lf 1144030862041350228) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3260681) (lf 693632412101591054) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3490125) (lf 6125039690877872898070) (lf 1335431)) (node (lf 1351717) (lf 112155286667292) (lf 1351717) (lf 1351717)) (node (lf 1495254455082893380) (lf 9371864819434403758126) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1080992019110232232) (lf 1022418280012775438) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 3506553) (lf 127553684439066) (lf 11476787339)) (node (lf 34637904994319) (lf 15301640220) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 117655797940278) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 16845865020) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 123154228576300) (lf 103365904662576) (lf 14161207443)) (node (lf 34638307581975) (lf 9371783745845017919518) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1144016568390189114) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 990879888347234316) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537319477275) (lf 1080980467727859796) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161584323) (lf 1008908577555300396) (lf 14161584323) (lf 14161584323)) (node (lf 15101304993) (lf 9372081014206750490710) (lf 15101304993) (lf 15101304993)) (node (lf 3211543) (lf 7305703364793423233038) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3211609) (lf 96767089967126) (lf 1613957)) (node (lf 783718705347707014) (lf 112155286749212) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854107422429315212) (lf 126455514972206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 1022418280549646358) (lf 1941675) (lf 1941675))) (node (node (lf 918813498284261508) (lf 3539327) (lf 108862389141536) (lf 918813498284261508)) (node (lf 1071953480082833550) (lf 1135033558256893980) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007239381) (lf 125352379449398) (lf 134705007239381) (lf 134705007239381)) (node (lf 958515) (lf 1044959922616074328) (lf 958515) (lf 958515))) (node (node (lf 84022336846697872777953286) (lf 1026916381478387758) (lf 972878680487870520) (lf 84022336846697872777953286)) (node (lf 34638710399003) (lf 8486466131094915432478) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493385) (lf 1144026463994839116) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711436586065756220) (lf 101164465455116) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 34636831121431) (lf 1089656) (lf 34636831121431) (lf 34636831121431)) (node (lf 125908377247941) (lf 1035945568885194796) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 16107110512) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162407) (lf 118756785979406) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3506533) (lf 122060555862038) (lf 204817)) (node (lf 11342766245) (lf 1008908577555300380) (lf 11342766245) (lf 11342766245)) (node (lf 16040714383) (lf 9298239972726016966702) (lf 16040714383) (lf 16040714383)) (node (lf 8389501029) (lf 1022425977802244128) (lf 8389501029) (lf 8389501029))) (node (node (lf 6420178585566483398790) (lf 126452897726492) (lf 990899681167441956) (lf 6420178585566483398790)) (node (lf 3691405347) (lf 1144001175226777630) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 7896134307331279798330) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 6493893502061884063756) (lf 1859795) (lf 1859795))) (node (node (lf 2214797333) (lf 126452897726518) (lf 118759872987196) (lf 2214797333)) (node (lf 68723570860077) (lf 1035914783767707678) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553297895628) (lf 123159530176596) (lf 138553297895628) (lf 138553297895628)) (node (lf 1148555360443678942) (lf 14765096972) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606218043535) (lf 1080989263820882020) (lf 122606218043535) (lf 122606218043535)) (node (lf 7896134315035445444742) (lf 1144039658134208556) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 1135032458745413732) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309873) (lf 990879888884105236) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3260741) (lf 999917874464882708) (lf 286731)) (node (lf 123705863954577) (lf 927828389891653660) (lf 123705863954577) (lf 123705863954577)) (node (lf 1908937) (lf 1144009971319881774) (lf 1908937) (lf 1908937)) (node (lf 108807456308923179341512744) (lf 1022425976460066828) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1646761) (lf 3506545) (lf 999902481704517658) (lf 1646761)) (node (lf 24741897609229) (lf 116556286296092) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079569) (lf 963883575726948406) (lf 16175079569) (lf 16175079569)) (node (lf 7449927727) (lf 1022435874480783408) (lf 7449927727) (lf 7449927727))) (node (node (lf 1319057) (lf 1134993976576671774) (lf 999906880556400678) (lf 1319057)) (node (lf 1098981675520901284) (lf 86869472100382) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 135804653068439) (lf 138550948364346) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 82472767504396) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 954875280114745420) (lf 118760544075846) (lf 85231410240267290920763402)) (node (lf 12685025441) (lf 442412) (lf 12685025441) (lf 12685025441)) (node (lf 193520556769312) (lf 131955757547606) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244301) (lf 6493974567954688507918) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3457359) (lf 990879889018322966) (lf 1597579)) (node (lf 15369314469) (lf 360476) (lf 15369314469) (lf 15369314469)) (node (lf 13758980293) (lf 9371873826633658515502) (lf 13758980293) (lf 13758980293)) (node (lf 893003) (lf 15234875406) (lf 893003) (lf 893003))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 96767761055776) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 16912449564) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 15301640246) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662171752) (lf 1859646) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1220629) (lf 138547525812268) (lf 7969876242132420296752) (lf 1220629)) (node (lf 1515577) (lf 113260301500446) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 8486466156383682871372) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466033208) (lf 7231862344203410636812) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 18143888187405) (lf 1008923970718318599) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1144016568389681196) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 15033368672) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 7969822180245194080270) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3318163) (lf 101165136543766) (lf 319495)) (node (lf 1035923583015338118) (lf 123151745204252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920480632667160590) (lf 139649654702126) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958059) (lf 15234940950) (lf 1958059) (lf 1958059))) (node (node (lf 43433863667727) (lf 8925839388) (lf 14899478560) (lf 43433863667727)) (node (lf 62125695672361) (lf 1144046255204073500) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771093) (lf 1135033558256894006) (lf 134704738771093) (lf 134704738771093)) (node (lf 111830139851395718072385586) (lf 1802339) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171548823) (lf 95666438078510) (lf 14765457464) (lf 118208171548823)) (node (lf 94905178115550791936065562) (lf 123155906297886) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905638552) (lf 9298122896727891165262) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1139548161054703836) (lf 8560136003903971360780) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 34636696870927) (lf 16912539772) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412670172896167501956) (lf 15033172012) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8707908163813707907236) (lf 17046683768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375405) (lf 14899331086) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598057) (lf 3457383) (lf 127553416003606) (lf 598057)) (node (lf 11879653541) (lf 1144016568389681180) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092016033906830) (lf 9372080992216517935150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389500973) (lf 15235022880) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574514024582) (lf 139646903238684) (lf 127554355527716) (lf 7600842271574514024582)) (node (lf 12550824099) (lf 7822203200455068467230) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713690646) (lf 9371873833230728282170) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2007157) (lf 78074720927756) (lf 2007157) (lf 2007157))) (node (node (lf 5972959257) (lf 138547391594550) (lf 127555966140476) (lf 5972959257)) (node (lf 16980091067) (lf 9372026940224896368670) (lf 16980091067) (lf 16980091067)) (node (lf 123710025162911) (lf 14228062292) (lf 123710025162911) (lf 123710025162911)) (node (lf 1148555360443678942) (lf 81373390077966) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 999887088878043278) (lf 1144039658134208519) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8486466157489704943750) (lf 1135039055815114796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 9372026979807314968678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178809) (lf 91269397528596) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 14899380244) (lf 548899)) (node (lf 1008894837821472912) (lf 1008893184392282140) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12175202411205714526218) (lf 8264979110216524578862) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608659657) (lf 15234859020) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812045835) (lf 3424627) (lf 122056125956122) (lf 1812045835)) (node (lf 33538124849165) (lf 1008923970718318620) (lf 33538124849165) (lf 33538124849165)) (node (lf 1080987069697327248) (lf 963886874261880886) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194343) (lf 15235153968) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 95666571690028) (lf 14899527718) (lf 1812111379)) (node (lf 1098981675520786580) (lf 7822257243650597011486) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9076798002144061571222) (lf 8855464078357723643962) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 693631312589963276) (lf 8523800631) (lf 8523800631))) (node (node (lf 837756402512576650) (lf 1144026464464650316) (lf 127556637229126) (lf 837756402512576650)) (node (lf 12617973920) (lf 8053506092) (lf 12617973920) (lf 12617973920)) (node (lf 123710025212121) (lf 8486511197877514797142) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 8560009904213916385294) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 90170020102166) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 131948911886364) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832738501) (lf 9298113871936450363438) (lf 14832738501) (lf 14832738501)) (node (lf 909355) (lf 1022413882368851988) (lf 909355) (lf 909355))) (node (node (lf 24740957921293) (lf 3506557) (lf 103364830920736) (lf 24740957921293)) (node (lf 131403519221927) (lf 1135030259721961500) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308436063486623764) (lf 16912449590) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1657386792527921200) (lf 16845930564) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 83418980732527781374738436) (lf 837765197128482862) (lf 108863462883376) (lf 83418980732527781374738436)) (node (lf 11511308765289750265880) (lf 9371873817837565493278) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048106303450790821912) (lf 13691191372) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1040507) (lf 8560036924712169029644) (lf 1040507) (lf 1040507))) (node (node (lf 10478020867438799962132) (lf 117655797940231) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 97926681079912863791333380) (lf 112158239719468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 131956697071716) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 103363622961166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3473761) (lf 972859988790198294) (lf 1368199)) (node (lf 3825541159) (lf 8053506076) (lf 3825541159) (lf 3825541159)) (node (lf 13893198023) (lf 9371954891426951331886) (lf 13893198023) (lf 13893198023)) (node (lf 2056363) (lf 1022420479841370138) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723245044522893318) (lf 102263507337244) (lf 990888686051000356) (lf 81605370723245044522893318)) (node (lf 11879702697) (lf 783713199668428830) (lf 11879702697) (lf 11879702697)) (node (lf 8117540287063797563540) (lf 139646433427510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007251) (lf 1859806) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 102263507337270) (lf 122058407657532) (lf 963853893275631750)) (node (lf 102816351084699) (lf 10604183582) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890928845) (lf 131955220676686) (lf 123709890928845) (lf 123709890928845)) (node (lf 9335178535360133824700) (lf 8560172032700990390284) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357615247) (lf 17046757502) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 983084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 9298194964217533874272) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359023) (lf 82473304375316) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253511) (lf 3228009) (lf 990879889286758426) (lf 1253511)) (node (lf 15637815465) (lf 1035940071326973980) (lf 15637815465) (lf 15637815465)) (node (lf 13893214353) (lf 12482723894) (lf 13893214353) (lf 13893214353)) (node (lf 16175177933) (lf 1022425978070679588) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473615) (lf 783713205641134110) (lf 8560081975002093977638) (lf 3288473615)) (node (lf 12685041829) (lf 8855220868584682405918) (lf 12685041829) (lf 12685041829)) (node (lf 119311441748119) (lf 9298113878533520130106) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566565) (lf 6936642381429482881036) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 139647037456438) (lf 1044953867785797694) (lf 12416393367)) (node (lf 34638576148511) (lf 95661135872044) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202699579599) (lf 8855464092651374805076) (lf 140202699579599) (lf 140202699579599)) (node (lf 3416479) (lf 6124994650483552600078) (lf 3416479) (lf 3416479))) (node (node (lf 53328528793629) (lf 1135033558995271782) (lf 53328528793629) (lf 53328528793629)) (node (lf 7047028807) (lf 837765192095285294) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 1135039055815180400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 990893083023835156) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 693636810148102166) (lf 1335429)) (node (lf 11476983971) (lf 1134993975837704220) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 9297996778346138517550) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388457) (lf 1022405085873045518) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403029131) (lf 3408249) (lf 118757591285786) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 117655797940252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839167571) (lf 14362001462) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 15235219512) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 102263641554988) (lf 101166881374256) (lf 12013707411)) (node (lf 34638441930791) (lf 8486340030305348829214) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 9298194943326812946490) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 84671790792716) (lf 17114783975) (lf 17114783975))) (node (node (lf 102264984453258) (lf 14228168788) (lf 127557845188696) (lf 102264984453258)) (node (lf 1597507) (lf 927843783054671916) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 1035945570093285462) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 990883187016384526) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3424599) (lf 91269531746326) (lf 565253)) (node (lf 96218610196643) (lf 95661135872028) (lf 96218610196643) (lf 96218610196643)) (node (lf 14832738445) (lf 9298122879135705120814) (lf 14832738445) (lf 14832738445)) (node (lf 1958125) (lf 1022401787874983958) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3408255) (lf 7305793446681575456800) (lf 81000833945388945089052676)) (node (lf 792729753094504590) (lf 1135032458745249820) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311307530437) (lf 1135030259721961526) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175145137) (lf 16845946950) (lf 16175145137) (lf 16175145137))) (node (node (lf 14295441557) (lf 954858787440328750) (lf 14899609648) (lf 14295441557)) (node (lf 1515673) (lf 8855392005370522796062) (lf 1515673) (lf 1515673)) (node (lf 119311441764553) (lf 9298194953222417596492) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056379) (lf 990888684440387596) (lf 2056379) (lf 2056379))) (node (node (lf 18144022454295) (lf 15436144742) (lf 18144022454295) (lf 18144022454295)) (node (lf 125907840311491) (lf 14227767340) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 131956831289446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 9529966606) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204807) (lf 3375461) (lf 8560181045397803286550) (lf 204807)) (node (lf 7046766629) (lf 927843783054671900) (lf 7046766629) (lf 7046766629)) (node (lf 16040714439) (lf 9371972905825460846638) (lf 16040714439) (lf 16040714439)) (node (lf 7584194661) (lf 1022408385615937568) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938911371) (lf 117656804573212) (lf 990895283120865316) (lf 96217938911371)) (node (lf 16174686353) (lf 963857187447603230) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 8412634134196832010298) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023603) (lf 5534662810227242549260) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 123154228576310) (lf 999907981544439868) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 8486529181489698734110) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232471756) (lf 8486529207877977800782) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1720444884832141374) (lf 8560262104693537964044) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 122606352326799) (lf 1135030260326170720) (lf 122606352326799) (lf 122606352326799)) (node (lf 127008023060679) (lf 1080987063388209196) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726957799) (lf 9298194966416557129828) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506479) (lf 84672327663636) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1253509) (lf 3457387) (lf 747682204699901978) (lf 1253509)) (node (lf 3959791659) (lf 13825064988) (lf 3959791659) (lf 3959791659)) (node (lf 15101190289) (lf 102262634922038) (lf 15101190289) (lf 15101190289)) (node (lf 1135039063399366860) (lf 1022418281623388198) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9731956877) (lf 963857187447488519) (lf 8560118003799113007142) (lf 9731956877)) (node (lf 12685090965) (lf 837756396002263070) (lf 12685090965) (lf 12685090965)) (node (lf 135804250415303) (lf 963872582892437562) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549845) (lf 81373255860236) (lf 16980549845) (lf 16980549845))) (node (node (lf 14563877013) (lf 1008908580038639674) (lf 1818686) (lf 14563877013)) (node (lf 69823216705567) (lf 1008901980485435436) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144037465621446862) (lf 1035944470581657684) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3383707) (lf 990874390923231246) (lf 3383707) (lf 3383707))) (node (node (lf 53328528777233) (lf 138547391594616) (lf 53328528777233) (lf 53328528777233)) (node (lf 13490512069) (lf 963865983540707374) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498665) (lf 1022399588180606988) (lf 57731273498665) (lf 57731273498665)) (node (lf 3506491) (lf 999902481301864468) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 8560172037099036901396) (lf 155655)) (node (lf 10625756950164750401552) (lf 86865042718748) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270277) (lf 1080959575597170734) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 1022420478901846028) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646737) (lf 3441009) (lf 990893083426488346) (lf 1646737)) (node (lf 12550758563) (lf 963886874261880860) (lf 12550758563) (lf 12550758563)) (node (lf 15101173905) (lf 1135019264605519926) (lf 15101173905) (lf 15101173905)) (node (lf 7584210991) (lf 15235072038) (lf 7584210991) (lf 7584210991))) (node (node (lf 11879456909) (lf 1080950780913909790) (lf 972868784883220518) (lf 11879456909)) (node (lf 12684927125) (lf 1008893184392478750) (lf 12684927125) (lf 12684927125)) (node (lf 118211661586583) (lf 126456320278586) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 6936651388628737638412) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 1135009369739460666) (lf 1044957172494827588) (lf 1269787)) (node (lf 11732412989545260630046) (lf 102258474139692) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 990876589946519566) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3359055) (lf 6789122477532624715798) (lf 1597575)) (node (lf 10773096719422698307588) (lf 113254932512796) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1495254455082893324) (lf 7822347324439237607470) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1080992018976014504) (lf 1022425976594284558) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13624270987) (lf 3187075) (lf 90170691190816) (lf 13624270987)) (node (lf 34637770711055) (lf 15435874332) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1135024762163740726) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 118753900298302) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 125353251864620) (lf 972874282441359408) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 7600977379558972555294) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348761) (lf 9372080998813587701818) (lf 53332287348761) (lf 53332287348761)) (node (lf 66527500640313) (lf 999887087601975308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 116556286296071) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1080966172666970156) (lf 13624729795) (lf 13624729795)) (node (lf 15101272225) (lf 125359358771296) (lf 15101272225) (lf 15101272225)) (node (lf 3227927) (lf 990888684574605326) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3227993) (lf 6936804516513626652694) (lf 1105927)) (node (lf 8486285992611741450374) (lf 116553870131228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 131953073193006) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 124809334931478) (lf 1958115) (lf 1958115))) (node (node (lf 112159649513604) (lf 8925708295) (lf 118757993938976) (lf 112159649513604)) (node (lf 1071952929991475342) (lf 1144040757645852700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237781) (lf 1135032458745249846) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 14496325720) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 1035923580733145134) (lf 12348538936) (lf 84023517438318590189256710)) (node (lf 94905178124558541550665770) (lf 8855401012569777553438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709622493337) (lf 9372081008709192351820) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711436586065690684) (lf 846753699920838668) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 34636831121423) (lf 16912449541) (lf 34636831121423) (lf 34636831121423)) (node (lf 7822338331541218279556) (lf 1080981565829988396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 138554572243056) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 122060555796494) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335889) (lf 3359079) (lf 14765178902) (lf 335889)) (node (lf 11879653543) (lf 1080966172666970140) (lf 11879653543) (lf 11879653543)) (node (lf 122609439695047) (lf 9372026949020989390894) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693645) (lf 1022435873407041568) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600770206283894702214) (lf 8926461980) (lf 999917875538624548) (lf 7600770206283894702214)) (node (lf 1532083) (lf 783713200205316126) (lf 1532083) (lf 1532083)) (node (lf 12618104419557713788998) (lf 113262180548666) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1859763) (lf 6789041407241773760524) (lf 1859763) (lf 1859763))) (node (node (lf 3825410069) (lf 131950321729590) (lf 122060556173372) (lf 3825410069)) (node (lf 68723570860061) (lf 9298194927933650157598) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471756) (lf 125358553464916) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 140204511772910) (lf 14899314700) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 720663361889681550) (lf 125353252028516) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8486430125394151096454) (lf 126451891093548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 1144039658134372452) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424567) (lf 999887088138846228) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3293509) (lf 118757188632596) (lf 548875)) (node (lf 15100813471) (lf 954849988058529820) (lf 15100813471) (lf 15100813471)) (node (lf 15638143177) (lf 7600896323561772761134) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 1022435872064864268) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7379454317793767374980) (lf 3539313) (lf 8560136011600552755226) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1135023662652096540) (lf 33538393350181) (lf 33538393350181)) (node (lf 1080987069697327304) (lf 13825065014) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 8523735119) (lf 124809335144496) (lf 8523735119) (lf 8523735119))) (node (node (lf 1450129) (lf 1144001175697211422) (lf 8560172046994641551398) (lf 1450129)) (node (lf 1098981675520901268) (lf 1134993975837900830) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 135804116066455) (lf 139650460008506) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 5903651734897633214476) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404098780955983101962) (lf 1080976069681348684) (lf 122060556255302) (lf 10404098780955983101962)) (node (lf 12416589985) (lf 123151745204268) (lf 12416589985) (lf 12416589985)) (node (lf 23623114784) (lf 14362280022) (lf 23623114784) (lf 23623114784)) (node (lf 3260685) (lf 720654009865863182) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3490127) (lf 999887088273063958) (lf 1335443)) (node (lf 1026913085091496068) (lf 123151745122332) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14832738507) (lf 7896161322331974303790) (lf 14832738507) (lf 14832738507)) (node (lf 892971) (lf 16845488142) (lf 892971) (lf 892971))) (node (node (lf 1155085) (lf 3416479) (lf 101165807632416) (lf 1155085)) (node (lf 97318524510375) (lf 17046683676) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734814781461) (lf 15435874358) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510992432) (lf 2056254) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46731190509587) (lf 139647037456428) (lf 8560172052492199690288) (lf 46731190509587)) (node (lf 66524279136297) (lf 8486430102297896402974) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769417) (lf 123158993305676) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643491687329514818043960) (lf 90169349013516) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537319477269) (lf 1026938369496236039) (lf 33537319477269) (lf 33537319477269)) (node (lf 55531042054213) (lf 963882476215304236) (lf 55531042054213) (lf 55531042054213)) (node (lf 811075) (lf 138553498501216) (lf 811075) (lf 811075)) (node (lf 3162395) (lf 101164599672846) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3375457) (lf 846759197478977558) (lf 581639)) (node (lf 1384489) (lf 125351036895260) (lf 1384489) (lf 1384489)) (node (lf 1504262753983479822) (lf 8486511175887282241582) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1859787) (lf 16845553686) (lf 1859787) (lf 1859787))) (node (node (lf 81604190059559036492267526) (lf 95666571690012) (lf 127554087092256) (lf 81604190059559036492267526)) (node (lf 62125695672337) (lf 138546787581980) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 1135039055815114806) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023669) (lf 1859804) (lf 2023669) (lf 2023669))) (node (node (lf 118208171532435) (lf 1135002772669693998) (lf 14899675192) (lf 118208171532435)) (node (lf 94905178124557991190806554) (lf 125354929586206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 977398781112287384) (lf 9371909873022863589454) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1139548161054703804) (lf 103363488743436) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 34636696838159) (lf 17046683653) (lf 34636696838159) (lf 34636696838159)) (node (lf 1630279) (lf 15301640236) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 139654889193596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 127552879132686) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3506535) (lf 6936696432321592819738) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 963882476215304220) (lf 12416524453) (lf 12416524453)) (node (lf 13893214409) (lf 927843783054671926) (lf 13893214409) (lf 13893214409)) (node (lf 7315497005) (lf 16845635616) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 139647037456412) (lf 6789194543922755797030) (lf 1187857)) (node (lf 12550824083) (lf 7895990176750040891422) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419007622332438) (lf 7896161328929044070458) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 5682263784414951669772) (lf 8389599349) (lf 8389599349))) (node (node (lf 5973155865) (lf 138546787041287) (lf 122058944577598) (lf 5973155865)) (node (lf 16980091067) (lf 1134993975838441502) (lf 16980091067) (lf 16980091067)) (node (lf 140202833862863) (lf 138552693194836) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162371) (lf 5682272792713718054926) (lf 3162371) (lf 3162371))) (node (node (lf 999887088878010510) (lf 1144039658738401380) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1646665) (lf 138546787581996) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1135033558257041510) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211577) (lf 990888684977258516) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 127553281785876) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1026907583170199580) (lf 1335331) (lf 1335331)) (node (lf 13893214411) (lf 8412553062806469427246) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404873) (lf 16845471756) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812062219) (lf 3506547) (lf 1044919782925123610) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1026938369496236060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080987069697294480) (lf 14227767350) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 17114734831) (lf 16845766704) (lf 17114734831) (lf 17114734831))) (node (node (lf 1812127763) (lf 8925921324) (lf 7969822198936891752496) (lf 1812127763)) (node (lf 34638441930803) (lf 7896044219945569435678) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076770979996205891734) (lf 1026922977675739194) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7969687071156861091852) (lf 7986798679) (lf 7986798679))) (node (node (lf 86871821664394) (lf 13825515598) (lf 122060556402776) (lf 86871821664394)) (node (lf 12617908384) (lf 138546787041324) (lf 12617908384) (lf 12617908384)) (node (lf 15101321437) (lf 8855446079352376918102) (lf 15101321437) (lf 15101321437)) (node (lf 3260687) (lf 87970459942926) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3490133) (lf 6936723451720333836310) (lf 106501)) (node (lf 88859811084653856798556166) (lf 8053424156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906480325) (lf 117659421818926) (lf 15906480325) (lf 15906480325)) (node (lf 811051) (lf 124809334915092) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 3539325) (lf 122056528609312) (lf 42333143965709)) (node (lf 131403519221903) (lf 1035953265466703900) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308434414017740820) (lf 17046683702) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175194289) (lf 124809469542470) (lf 16175194289) (lf 16175194289))) (node (node (lf 10182981044251920580612) (lf 837765197262700590) (lf 118759067680816) (lf 10182981044251920580612)) (node (lf 11511308765289750265880) (lf 7896161313535881281566) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 138552156323916) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007675) (lf 91268860657676) (lf 1007675) (lf 1007675))) (node (node (lf 10478020867438799962124) (lf 117656804851798) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681115941660810297348) (lf 1135019264605519916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859779) (lf 15301804132) (lf 1859779) (lf 1859779)) (node (lf 3522845) (lf 972855590743687182) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1630343) (lf 3490145) (lf 122055857520662) (lf 1630343)) (node (lf 7046766631) (lf 138546787041308) (lf 7046766631) (lf 7046766631)) (node (lf 14966972619) (lf 8486529190285791756334) (lf 14966972619) (lf 14966972619)) (node (lf 1663147) (lf 124809334964250) (lf 1663147) (lf 1663147))) (node (node (lf 96216999387275) (lf 102263641554972) (lf 96768029491236) (lf 96216999387275)) (node (lf 11879702673) (lf 86865042833438) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834406036) (lf 1144052852273938486) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007219) (lf 2056414) (lf 2007219) (lf 2007219))) (node (node (lf 963857191877664902) (lf 102263641554998) (lf 12616974396) (lf 963857191877664902)) (node (lf 1126003273486450858) (lf 138549069316126) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218709) (lf 13825409102) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 107761535320076) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326811) (lf 1026943869403299936) (lf 122606352326811) (lf 122606352326811)) (node (lf 98531217821732469624815622) (lf 16912449580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 9298240000213807661152) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 5903651739295679725588) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1384583) (lf 3309929) (lf 999887088541499418) (lf 1384583)) (node (lf 15637881001) (lf 112158239719452) (lf 15637881001) (lf 15637881001)) (node (lf 15101190345) (lf 1008908577555300406) (lf 15101190345) (lf 15101190345)) (node (lf 16980484325) (lf 1044959919126413348) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731789) (lf 86870478733342) (lf 96768163708966) (lf 2214731789)) (node (lf 12685041813) (lf 783713204634501150) (lf 12685041813) (lf 12685041813)) (node (lf 122610110881991) (lf 117660227125306) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566549) (lf 7231790286609372577804) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 954865384510095418) (lf 14496235582) (lf 14563877015)) (node (lf 69823216705591) (lf 837765192095219756) (lf 69823216705591) (lf 69823216705591)) (node (lf 122609976598687) (lf 1026937271326900308) (lf 122609976598687) (lf 122609976598687)) (node (lf 3482023) (lf 6493929531958414721038) (lf 3482023) (lf 3482023))) (node (node (lf 53328528793625) (lf 1144040758250029158) (lf 53328528793625) (lf 53328528793625)) (node (lf 5973286981) (lf 918829986595913774) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 9372081028500401651824) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 999900282278576148) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 990876590483390486) (lf 1597573)) (node (lf 12013854883) (lf 1144001175226662940) (lf 12013854883) (lf 12013854883)) (node (lf 13893197963) (lf 9371783754641110941742) (lf 13893197963) (lf 13893197963)) (node (lf 1080992019110461640) (lf 1022407284896333838) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476770955) (lf 3424633) (lf 122060555894810) (lf 11476770955)) (node (lf 1433647) (lf 1135024762163740700) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1008923970718318646) (lf 14430150867) (lf 14430150867)) (node (lf 16040911055) (lf 16845832248) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 112159112134700) (lf 990895283926171696) (lf 14161191059)) (node (lf 34638441930775) (lf 8855274911780210950174) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 9298239979323086733370) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 6493974566855176880140) (lf 17114783959) (lf 17114783959))) (node (node (lf 837756402512576650) (lf 1008922871206674439) (lf 1818844) (lf 837756402512576650)) (node (lf 4765294659) (lf 954865381221548076) (lf 4765294659) (lf 4765294659)) (node (lf 15101321377) (lf 9298194958719975735382) (lf 15101321377) (lf 15101321377)) (node (lf 3277077) (lf 999890386271125518) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3473751) (lf 7231916392896497319958) (lf 1155205)) (node (lf 127004935774371) (lf 11677319196) (lf 127004935774371) (lf 127004935774371)) (node (lf 15906480269) (lf 9371909855430677545006) (lf 15906480269) (lf 15906480269)) (node (lf 1941731) (lf 1022405086409916438) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 8560172043696106668064) (lf 81000834017446539126980612)) (node (lf 1071953480082866342) (lf 1144039658134208540) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311307530389) (lf 1144037459110920246) (lf 119311307530389) (lf 119311307530389)) (node (lf 1085498367919587504) (lf 120960775381080) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954846693886673028) (lf 963865986829303854) (lf 127555160834096) (lf 954846693886673028)) (node (lf 1531963) (lf 9298113863140357341214) (lf 1531963) (lf 1531963)) (node (lf 119311441764505) (lf 9371981929517390020684) (lf 119311441764505) (lf 119311441764505)) (node (lf 2072701) (lf 8560081960708442816524) (lf 2072701) (lf 2072701))) (node (node (lf 18144022454287) (lf 16107217008) (lf 18144022454287) (lf 18144022454287)) (node (lf 117111747322053) (lf 14362001452) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 15436021862) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244321) (lf 8560172033800502018062) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335879) (lf 3391845) (lf 108861718052886) (lf 335879)) (node (lf 3825606697) (lf 954865381221548060) (lf 3825606697) (lf 3825606697)) (node (lf 13893165199) (lf 8855473078959908634670) (lf 13893165199) (lf 13893165199)) (node (lf 8389533805) (lf 1022413883174158368) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124955787) (lf 1089564) (lf 999902482375606308) (lf 113810124955787)) (node (lf 1080961229026295952) (lf 10603560990) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 918836586618650682) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 5682236762817187397644) (lf 2056419) (lf 2056419))) (node (node (lf 2214797335) (lf 123154362794038) (lf 108864268189756) (lf 2214797335)) (node (lf 1126002723126591642) (lf 1026907584512950302) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123160135106764) (lf 9298194954321929224270) (lf 123160135106764) (lf 123160135106764)) (node (lf 1720444884832075838) (lf 118756651761676) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 87421577519247) (lf 1135030260460388448) (lf 87421577519247) (lf 87421577519247)) (node (lf 127007486173379) (lf 1135030259721961516) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 9371981942711529554020) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522863) (lf 6789122476433113088020) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3539307) (lf 990883187821690906) (lf 1384581)) (node (lf 3959808043) (lf 1026933971449659420) (lf 3959808043) (lf 3959808043)) (node (lf 16174932113) (lf 1135009369000722486) (lf 16174932113) (lf 16174932113)) (node (lf 1957999) (lf 1022424878693253158) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 963857190736281630) (lf 101166210285606) (lf 10805715087)) (node (lf 16443220153) (lf 927828389891850270) (lf 16443220153) (lf 16443220153)) (node (lf 119311441649815) (lf 9298122885732774887482) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 5682272791614206427148) (lf 2072821) (lf 2072821))) (node (node (lf 12416458905) (lf 1026922978548154426) (lf 15570108478) (lf 12416458905)) (node (lf 34638307647519) (lf 1080959575597105196) (lf 34638307647519) (lf 34638307647519)) (node (lf 1008928926440472734) (lf 9371981933915436531796) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178761) (lf 999881590177972238) (lf 3178761) (lf 3178761))) (node (node (lf 10625473221738958618640) (lf 139647037456504) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1646791) (lf 11677384750) (lf 1646791) (lf 1646791)) (node (lf 66528037642343) (lf 1022401787203895308) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522875) (lf 8560136008302017871892) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 107762072190996) (lf 548871)) (node (lf 10805829785) (lf 837756396002066460) (lf 10805829785) (lf 10805829785)) (node (lf 15638012101) (lf 95665565122606) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 76972458229772) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1384601) (lf 3457393) (lf 101165404979226) (lf 1384601)) (node (lf 12550758539) (lf 14227767324) (lf 12550758539) (lf 12550758539)) (node (lf 16174915729) (lf 1144026463994478646) (lf 16174915729) (lf 16174915729)) (node (lf 8523735143) (lf 1022424879364341808) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187981) (lf 1080950781048127518) (lf 120957419634726) (lf 1187981)) (node (lf 16443023509) (lf 1026907583170396190) (lf 16443023509) (lf 16443023509)) (node (lf 135804653068487) (lf 131953878499386) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 675616914080448524) (lf 8523817079) (lf 8523817079))) (node (node (lf 32437673631771) (lf 1144016568860000314) (lf 14899773508) (lf 32437673631771)) (node (lf 12685090993) (lf 112155286749228) (lf 12685090993) (lf 12685090993)) (node (lf 23623114840) (lf 125358687682646) (lf 23623114840) (lf 23623114840)) (node (lf 3326217) (lf 999883789201260558) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3408207) (lf 720658407912374294) (lf 1204363)) (node (lf 11342749859) (lf 116553870049308) (lf 11342749859) (lf 11342749859)) (node (lf 12249124496039062568972) (lf 113261375242286) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909421) (lf 124809334865934) (lf 909421) (lf 909421))) (node (node (lf 11476885643) (lf 3219847) (lf 747685503234785312) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 16107044892) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 963886882651390098) (lf 1144031961552699446) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 9372026984762097385646) (lf 15235514430) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161240211) (lf 8926461996) (lf 120958090723376) (lf 14161240211)) (node (lf 93696104703966975552176150) (lf 112160789856286) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526963769429) (lf 116561923440716) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872496543863466164312) (lf 8560009903114404757516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 1144030862511161428) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 102262634922028) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 126458870415456) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3277079) (lf 999895883829346318) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3277145) (lf 828744798969462806) (lf 122887)) (node (lf 1035920284480454790) (lf 117653515976732) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 43435743043599) (lf 11677925422) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056431) (lf 124809469149206) (lf 2056431) (lf 2056431))) (node (node (lf 112159850864772) (lf 8926461959) (lf 122060555943968) (lf 112159850864772)) (node (lf 1450033) (lf 131949449314332) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 1144039658134208566) (lf 134704738771141) (lf 134704738771141)) (node (lf 974899) (lf 15235481688) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 1080959575597105157) (lf 999906881764360248) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665754) (lf 963857189729648670) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905638600) (lf 116562057658446) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 14020088513050675347516) (lf 990895281510252556) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 17044242358287) (lf 16912523388) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412634141899923931268) (lf 117655797940268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 139654083887216) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260711) (lf 14765113358) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598033) (lf 3408231) (lf 1044957169407819798) (lf 598033)) (node (lf 12416524455) (lf 102262634922012) (lf 12416524455) (lf 12416524455)) (node (lf 122609439662223) (lf 1135002771931463726) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693613) (lf 124809335013408) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 9060679708) (lf 14765293604) (lf 7600842263877932630150)) (node (lf 1466531) (lf 6862972508620426952734) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788950) (lf 927843785873408058) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1728691) (lf 639588117061419020) (lf 1728691) (lf 1728691))) (node (node (lf 5972893717) (lf 8926462006) (lf 14765490236) (lf 5972893717)) (node (lf 68723570745373) (lf 9371981904228622581790) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162959) (lf 126458065109076) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204511772894) (lf 127552744914956) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 8191075032088930599054) (lf 125352379449351) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486466154191170060422) (lf 1135033558256893996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 9372081021903331885156) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473719) (lf 87970862596116) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 122060555845652) (lf 286739)) (node (lf 15100813465) (lf 963857187447488540) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 7896044228741662457902) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 124809469067276) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1138699) (lf 3359091) (lf 103364428267546) (lf 1138699)) (node (lf 26941055082509) (lf 1144030862041055260) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008919579920498832) (lf 1135020364117164086) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 8523735087) (lf 124809469362224) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 1144001175831429150) (lf 122060555993126) (lf 1204243)) (node (lf 1098979476094877844) (lf 1144001175226859550) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9076798002144061571270) (lf 9298167921729048674362) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 6493947545257412608012) (lf 8523800679) (lf 8523800679))) (node (node (lf 102815008776339) (lf 112159112495180) (lf 14765572166) (lf 102815008776339)) (node (lf 103366442483872) (lf 125351036895276) (lf 103366442483872) (lf 103366442483872)) (node (lf 193520556769312) (lf 138552827412566) (lf 193520556769312) (lf 193520556769312)) (node (lf 3162383) (lf 990879888481452046) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3375445) (lf 8560009908611962896406) (lf 1597587)) (node (lf 1368103) (lf 125351036813340) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 116559910174766) (lf 13758980237) (lf 13758980237)) (node (lf 909411) (lf 1022401787740766228) (lf 909411) (lf 909411))) (node (node (lf 24740957888523) (lf 3441021) (lf 990895282852429856) (lf 24740957888523)) (node (lf 97318524510351) (lf 1035951066443415580) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 16107044918) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662171696) (lf 1022425980218163268) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 46731190542357) (lf 95666437537838) (lf 107763951239216) (lf 46731190542357)) (node (lf 66524279136281) (lf 8855364983772758523934) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769369) (lf 126457528238156) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496542763149099064) (lf 6936723446222775697420) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 33537319477261) (lf 1026938371845161046) (lf 33537319477261) (lf 33537319477261)) (node (lf 55531042086981) (lf 13690830892) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 139653010145376) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 990895281644470286) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1171591) (lf 3408225) (lf 999902481436082198) (lf 1171591)) (node (lf 2751782949) (lf 126450682740764) (lf 2751782949) (lf 2751782949)) (node (lf 1504262753983447054) (lf 8855446057362144362542) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1859755) (lf 1022405086678351898) (lf 1859755) (lf 1859755))) (node (node (lf 81605370651179753903570950) (lf 8925921308) (lf 8560036937906308562980) (lf 81605370651179753903570950)) (node (lf 11215841098488869093392) (lf 139646433427484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206549) (lf 1144046255204073526) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 2056412) (lf 2056437) (lf 2056437))) (node (node (lf 711652314142883974) (lf 1144009971790233646) (lf 127555697705016) (lf 711652314142883974)) (node (lf 103916399648923) (lf 126454441230366) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008925627905540248) (lf 123159127523406) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1139548161054572732) (lf 120955674804236) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551816850933027094542) (lf 17046741118) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 56630687948871) (lf 15435874348) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 8486529217773582450784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506477) (lf 5903633724897170210836) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1106053) (lf 3539303) (lf 720660606935629850) (lf 1106053)) (node (lf 15637749925) (lf 13690830876) (lf 15637749925) (lf 15637749925)) (node (lf 15101190349) (lf 954865381221548086) (lf 15101190349) (lf 15101190349)) (node (lf 16175177957) (lf 1022408385884373028) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140973581) (lf 86870478651422) (lf 990888686185218086) (lf 1140973581)) (node (lf 12685090995) (lf 95668115193886) (lf 12685090995) (lf 12685090995)) (node (lf 122610110882003) (lf 116560715481146) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 5903624713299868942348) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 138547525812278) (lf 13153894462) (lf 10268893333)) (node (lf 2072765) (lf 1144001175227400222) (lf 2072765) (lf 2072765)) (node (lf 123710025097375) (lf 139652204838996) (lf 123710025097375) (lf 123710025097375)) (node (lf 3195139) (lf 5903633721598635327502) (lf 3195139) (lf 3195139))) (node (node (lf 999886538786652302) (lf 1080990363332509798) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4899528773) (lf 139646433427500) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 1144040757646000230) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277113) (lf 8560081965106489327636) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 5903651740395191353366) (lf 1138821)) (node (lf 11208532131) (lf 1035914782559158300) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 8855274920576303972398) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 1022399588314824718) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033385995) (lf 3252619) (lf 10335272986) (lf 5033385995)) (node (lf 90673421184014633310388236) (lf 1035945568885194780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1080987069563076752) (lf 1035944469373550646) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175194319) (lf 124806918291512) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 9060139052) (lf 990893084902883376) (lf 10134659219)) (node (lf 31339772796967) (lf 102265185058846) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 9298185936127558189114) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 990876589812301836) (lf 7986798647) (lf 7986798647))) (node (node (lf 102265185853586) (lf 1144027564110495822) (lf 14765719640) (lf 102265185853586)) (node (lf 12349472928) (lf 139646432886828) (lf 12349472928) (lf 12349472928)) (node (lf 123710025212065) (lf 9298167937122211463254) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326223) (lf 90169483231246) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3359063) (lf 747680005676646422) (lf 172037)) (node (lf 88859811120682653817520134) (lf 138546786959388) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931085) (lf 8265105211006091182126) (lf 13758931085) (lf 13758931085)) (node (lf 614443) (lf 15234924564) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3359103) (lf 1044923081460006944) (lf 42334217805837)) (node (lf 96218744414351) (lf 1080989262411497500) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308436063486509076) (lf 1035951066443415606) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16175177961) (lf 1044959921408114758) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268876947) (lf 918829990421299246) (lf 122060556075056) (lf 10268876947)) (node (lf 1405189058262794264) (lf 116558836432926) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 103972048137830297449857048) (lf 139651667968076) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2072827) (lf 6789194529629104635916) (lf 2072827) (lf 2072827))) (node (node (lf 10478020867438799912972) (lf 1144031962157006934) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 97926681115943860034904068) (lf 13825065004) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859747) (lf 138553766936676) (lf 1859747) (lf 1859747)) (node (lf 3490079) (lf 120955809021966) (lf 3490079) (lf 3490079)))) (node (node (node (lf 57349) (lf 3514795) (lf 10066837526) (lf 57349)) (node (lf 3288670245) (lf 139646432886812) (lf 3288670245) (lf 3288670245)) (node (lf 13893197967) (lf 8855464071760653877294) (lf 13893197967) (lf 13893197967)) (node (lf 9224444023323630321834) (lf 15234973722) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96217938927759) (lf 112159112134684) (lf 990893084097576996) (lf 96217938927759)) (node (lf 16174686383) (lf 837756396002181150) (lf 16174686383) (lf 16174686383)) (node (lf 9002984002601856041108) (lf 7822338323837052616762) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023651) (lf 15571116136) (lf 2023651) (lf 2023651))) (node (node (lf 963857191810515078) (lf 1089590) (lf 8560172059089269456956) (lf 963857191810515078)) (node (lf 1126003273486450842) (lf 139648580960286) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218701) (lf 138552290541646) (lf 139103322218701) (lf 139103322218701)) (node (lf 1720444884832141422) (lf 108861046964236) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88521357582479) (lf 1035951068658057312) (lf 88521357582479) (lf 88521357582479)) (node (lf 118210990497987) (lf 17046683692) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 9372081019704308629600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 6936669407425293664276) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1646727) (lf 3359083) (lf 87971265249306) (lf 1646727)) (node (lf 1400875) (lf 1135019264605519900) (lf 1400875) (lf 1400875)) (node (lf 16174932169) (lf 1026922976333217846) (lf 16174932169) (lf 16174932169)) (node (lf 15906676941) (lf 15235055652) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 837756401169678366) (lf 6936804525309719674918) (lf 3288473613)) (node (lf 12013838485) (lf 9297942726354516951070) (lf 12013838485) (lf 12013838485)) (node (lf 135804653084887) (lf 8412679170193105797178) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 990873291277369356) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 12483338298) (lf 14899970110) (lf 10805780629)) (node (lf 34638576082975) (lf 963865983540641836) (lf 34638576082975) (lf 34638576082975)) (node (lf 140202699579551) (lf 9371972926716181774420) (lf 140202699579551) (lf 140202699579551)) (node (lf 3514795) (lf 675618013592076302) (lf 3514795) (lf 3514795))) (node (node (lf 53328528793617) (lf 1135039056419192944) (lf 53328528793617) (lf 53328528793617)) (node (lf 7047028805) (lf 927837185984872494) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243941) (lf 1022395190134030348) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 101165002326036) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 999883789738131478) (lf 1138823)) (node (lf 12013887651) (lf 3624239132) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 112161863598126) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080992019110461608) (lf 1022408384407977998) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 3449251) (lf 14765211674) (lf 13624254603)) (node (lf 34637904994343) (lf 1144031961552699420) (lf 34637904994343) (lf 34637904994343)) (node (lf 14295916739) (lf 1035945568885194806) (lf 14295916739) (lf 14295916739)) (node (lf 16040911023) (lf 12617277500) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 1089580) (lf 999902483180912688) (lf 10403111059)) (node (lf 31339772698647) (lf 837756400163045406) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 9372026955618059157562) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 6936696424625011425292) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 1026937272199315540) (lf 15571058792) (lf 18143888236565)) (node (lf 5033746499) (lf 963872580610506796) (lf 5033746499) (lf 5033746499)) (node (lf 15101305049) (lf 9298239994716249522262) (lf 15101305049) (lf 15101305049)) (node (lf 3326229) (lf 91268994875406) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3490135) (lf 7305703369191469744150) (lf 1220741)) (node (lf 127005338443943) (lf 95665565057052) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793800333) (lf 123156980039726) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 1022408384944848918) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136398098436) (lf 3473791) (lf 107762877497376) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 1080990361923141660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510330785941) (lf 1035953265466703926) (lf 121510330785941) (lf 121510330785941)) (node (lf 974965) (lf 124809335472216) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 11678031918) (lf 846777889176649784) (lf 1237015)) (node (lf 34638710399027) (lf 9371900839435329765406) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709622509769) (lf 9372026965513663807564) (lf 123709622509769) (lf 123709622509769)) (node (lf 1711436586065756268) (lf 96766418878476) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 34636831121435) (lf 16107044871) (lf 34636831121435) (lf 34636831121435)) (node (lf 125907840344261) (lf 1008923970718318636) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 138553901154406) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277089) (lf 107761669537806) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598023) (lf 3424613) (lf 990910675344359446) (lf 598023)) (node (lf 7046832169) (lf 963872580610506780) (lf 7046832169) (lf 7046832169)) (node (lf 16040845519) (lf 9298194936729743179822) (lf 16040845519) (lf 16040845519)) (node (lf 7584194637) (lf 1022420480244023328) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198697611) (lf 1105948) (lf 103365099356196) (lf 113811198697611)) (node (lf 1466419) (lf 86869472018462) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 9298077849736501100602) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056403) (lf 5903597691702104670220) (lf 2056403) (lf 2056403))) (node (node (lf 3825410071) (lf 125353251864630) (lf 999917877149237308) (lf 3825410071)) (node (lf 1548349) (lf 9298185920734395400222) (lf 1548349) (lf 1548349)) (node (lf 138553499295956) (lf 9298239990318203011150) (lf 138553499295956) (lf 138553499295956)) (node (lf 14093884496544902529086) (lf 122060555780108) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122606218076311) (lf 1144037459715145824) (lf 122606218076311) (lf 122606218076311)) (node (lf 127008023044291) (lf 1035953265466703916) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288199) (lf 9298240002412830916708) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178801) (lf 6936696429023057936404) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1646725) (lf 3285391) (lf 91269800181786) (lf 1646725)) (node (lf 11745452195) (lf 1080977167783411740) (lf 11745452195) (lf 11745452195)) (node (lf 15101173961) (lf 1144016568389681206) (lf 15101173961) (lf 15101173961)) (node (lf 7584211047) (lf 1022425978204897318) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 10604290078) (lf 846767993571999782) (lf 11879456911)) (node (lf 12416491669) (lf 954849988058726430) (lf 12416491669) (lf 12416491669)) (node (lf 135804250415255) (lf 9371909862027747311674) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547861) (lf 5903633720499123699724) (lf 16443547861) (lf 16443547861))) (node (node (lf 14563942553) (lf 1080966174076698682) (lf 108864805060676) (lf 14563942553)) (node (lf 69823216672815) (lf 95665565057068) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621446814) (lf 1080980466855444564) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211529) (lf 82472901722126) (lf 3211529) (lf 3211529))) (node (node (lf 87046200935750735069642768) (lf 1144052852877934716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564270279) (lf 1008901980485500974) (lf 14564270279) (lf 14564270279)) (node (lf 62129454243913) (lf 1022405085738827788) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162431) (lf 103364025614356) (lf 3162431) (lf 3162431)))))))
set_option maxRecDepth 524288 in
private def p34499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6e39a8d0aa5b31ccc6e652d780aa144296acfbb05424422969d08303423cfa968c55f259f127426b52cd883a037405552cb87fe10141d45073833e06ac78b502ba01e06ac7af4f8fa0e640ac0e38f8ea593007c01081948e8f1cc43a352c7a34e216a962c37906e225c2961c91512220dc448c52bf8b561a2c38b92be8fe70de43f9526f8b2222ae93788aaa58308341cb52bf8462175a3f9c68f0eb31cc43ac477b8ef61fca3ebc7d7054d4af637986630e831cc43a047cd91121f3295dc1a51c9d1d0e3988742a41f3f9c79481a520ed41b634986bc8eb31d049078758905722244154f1fa5723c7c0d2906ca573067c0d58f108e8f1d1c3f944f189e21ba295bc73504fa0dc41a247f98fb21fe2127c24f1d054ad634a8764a5671a4c2f648698d320b5c35e482990d2227c4144861911221823c0c8970f0201b2958c85f113e22ba957c17301194ab642087a1914a1e82949c17d2525224645688910d954a7e94f87a4a557210c3cdc8a70f3521164228897040b1ef410252a982220512953c175029d480e0fe8789a4061e22952c48b01194a3e1bf8c1a99ab31f49478cd48fcb227c3f24893913e224c36552a38f721e3e452878ea543211494fc8970f794a7643587f8a5370dc466a52998e2a139490c85d4a52f229c3c4529582fe4a4e084808ca5230dd4947c37918114a3641784b2a51714dc3c1c06d0f06211a4f6c3870d7927a64f489ed01194a26080808ca50f0604046419985ae0e5a0cbc199004e065a942c2db05b2023226dc6990581134e26986d309b54a0e0f9858ca5030e9c1d084d0a3b71ce48ed527f8e721c6c34d8764a4fb1cd41ba8854a4d31c6493452118e6e484292cd2590ec920ee44f883a904f1a0c31c8827089149ee42b882ca4f318748d05277821a023293ac8030ff921ae444886aa4e715c48d552178e6a0dd490b48b78e6a0b841b983448eb322dc3f987330eb21b1c1a25271a39e22a2937c8ad109d486e2d5921aa4db1c3c3438756a4d703fc072526982820ca2933c3cf0ba949960f080a103291d36338874ca4c70d9c8a85261880e02323d6c8a50f59497e3df925d8f0601b292dc8bb0ead21e61378622904f21e445688268fe3212c3f847698e761da23e5c5e30c411dee3bd87caa4b31b6c1aa52578d021d5a43dc87b0c711d8e34a8762a4ab1c743b147738ee622aa929c73b05020d62928c2810cad493e36a86e709a91d76399875ca49b02140448212904b1a543b444938926209242ac7130eb51dde3bb8854a40f01b49038336a453047c0ab47dd8d0248a22a5c66b0fb9151e2a380890a95492e24f84a10065492639d876a86bb1cec1ae503782820df411890368a2f1cec38e87668a23145c36c8510a48f1a3c399871306fe1d62922c41d083600ca921c7330e7e1dd4920c7330e1e1a1c3ac45d98b56176291fc5b30d3a0f8438f85f28e931bd43a4523d84d2098c2e4523b8b6616dc12248778ef621dc31c52399046215c3e752378832105c0195235805e0652919d221117948c62da85b7006548be388875690432224410522d8aae19e43a8522b8cc2104405b8424a4531c4c3ab52278d5a489645588ad110548768d388808fa7198490e86ad0fa622e444052238d021fd639987588fbb1d14454877b116e1d5a3ead0b9200606ac7a84775a41e22da223c5ab0fea1fe43b987750faa219c43d82ab0bb2111c31c47798ef21f723ebc7d72443227c434521f84fa0a9a90ec27905920a9a8d7d1af0c71486e1e785d8a43321ac444883ca42f0b841a2521584fa0b841a65213893613923abc7330ead48462aa86fb0e95207e45b88b9103d483e45c88a88fb322243ec520d81d603a4013808102a1482e121869f048d482602982430d3e478a903c7ef0f0721fc3c1431387420f92184c3090daa0c4a100c163022604c410092058f36480e45387ba823b03d40fe411b823a046c374520185ca0d528ffc6db0dce143a8fec4ef09ee1ba28fdc03f02f202328fcc5e3080247ba860c217045942f602a83a5082a0f8a85dd0bb21820fbc85e50bb87e60fdc85d446588ca0e941f151f787fa11641f451f58d3a105432b51ef80a647ba8f9c05304ce02328f2c25d0661000612b800b00020a3411291e5059d47c6042808300e247be123803107cd47b628385010dd147ae1fe8459092947a602a84010119479e2d987390e361ba2060c03d018147963f087c1914e1f028f0c05323c1478e1318053042e091a8f0c247003602328efc05304ca0922001c00d0006000403683d10efa20464528810a3bb11fc04647478ef622a43a351db8d461d928ecc7370cea1be43a651d78e661c4c1c0875ea3ab102c04651d3a3a61d1c454877b0fe6223c1a286350d95474e314862d0d960d14449889f0fed4746352846aa39f22e43f951cd8e660b84389834d23721d628e5d1bf0b0d124e45c884c891b12340428492853719b414d51c98e760dac3a6864306a9471e33c855ca38b0b9418851c38a3a161a2e3c5b10b8d47063d288970f2546fe8d3884c8e9f1cdc3a751bd877600ca8ddc5b10786173a8dcc8bb236f22b43fa429b816e0a6a8dac7370e9946ce0f8858ea363101c31151af915a21e28d6c6ed0cd21d028d5c7390ed146a6170834aa34f22e445b51a58df61d4a8d1c7771181187e20883cf0891187630e808b0c3d) (ReplayFast.packedGroup 6 0x4e0e17286e8a70322ec3b9873ea6ff198c379873ea6fb0a149bdc28724954de604e80c0a6ef1ecc0da5375a6d6162a9b9c36924014dc638d936f8d361daa9b6c5230b154dae427884d0ee6469c39f86270ead4da61e684e490671bdc24d84b1106620bc43088370b7a13949b3c5f5079a17aa9aec5eb0be218ec34f923d26ba090a9b2c5f50a361c9a9b1c7750e814d8634f85eaa6bf20d4459535d842e17229adc3a107c54d6698592f1a5e222ca9abc74124e20d1a980c18726014d5641f86caa62f155c98b53538d361c6c1ff840d0bd54d4634d871b0be617ac1348624a69f1274268534d8376415a06ac28301aa0b029a5c26904854d2637a930aa68f0ec4407806ca68b147c27253438cea1be43a55341912a1c9c99fc85711314cf686290c309c240c299dc73f0ee620e21dfc677077e171a98dc67526354ce605080e2a66f1dcc44d5335823e4cce0b9814ea4cf499c01783e4a6631bbc2fc8728a65f09d4311532d85820b0c13f8246a6570a041aa5329814203aa983c677260d1f8e3bf87e305a14c9e2fc92598cca4962992c8b923414c8e3358740a64319d42e3531f828e4c763d08770a6371be42e353198aa60f0c24e85390dfe134298bc6790e954c56050926aa6270284072531185aa0b4c046530f8d4646aa986c55d0e954c2e334873ea61319dc37f93078786171a982c71d23b54c0613e9300a607147c8cc530186ca1d049388348a5ff040407452fd8cf246d297dc6a124a94be62919198a5ef19e42ac874aa5eb042c10952f389ea153a978c7770b0d4bbe350856d0ed54b9685081bb20d14ae67ca81c31efd4aa60f88396a533047c0a752938de2149c39352678a22143c252814ea4b30ebc2de52158a461c9a906c2730c4547de0e090caa3a71a843b551cd81fe03a28d4c27910bd22e68a68725233122b61d083e6914f46bc43348a58a3e1c9a223c691088d209e2088826913f1cc48e9489d809e4b9244bc5ab2531152e398854a8fa70b243e94201833e080244ac71524cd223e39c9258911301548fb488786ea473230fc6890c3d115621684548ebf16ac3af487f835a4ae243ec049255121ee138929290eb0144906487386e2485242ac73310a90d2639a83488b7b16a42de4131806e04c22eac5ab0ba9089601c8224876700ec1d943b180760ec21dac03b076902f601a80bc817300d405c40bb806a02ea05fc035017d051e0248146828b01240a24149809205220a1c049028504d601b8134819b011c06640d1808e0342067c047019d034e02380d2846b012c11a4237809608da119c04b04650ede01d83b68473012c11c4133806e04ca432c73523510f4e02683d287ab01341ea43d1809a0f423adc7330eb5175e2d585d68f6322b43d8485d915a21723c2c8b90f09215e45c8864906f22e441b401590fe0052405c87f10151f1e43f87c68f1b21fc3c6479590fe1e5240bc87f102d205644b88729013225c40447c5912e1f123d2c8970f49200e44b88148fd3200c3f447d190061f423dac8030f6920fe42b883e906b215c41a482390ae208a3dbc8570f6d1ece42b87b290bf222443d484b9112221a424c89f113920c644f88309003227c42f44139002104a407c801101d207640088489037200440d4807909621d23f1c84b0fc51f2642587c88edf229c3b747ff914e201a3b6c8a50ed91f0e45287fe8f0f22943e146cb912a1b2a3c2c88f0d9518e643e863888272074209406d8f0e01b23bfc78500d91df63bf806c8ee31df403640158ee200523b7c76f00291ff63fe880311861fd21a2c73506890d3639a834c868f1cd41a3434b8e6a0d2a39fc7310e7d1d163988744a35b1cc48d645bf8b5216fa2e0c5a90b810e9602a83a4a5bb013c96e52cb8b6a4b2a953c051254d4ad639c92b4a4d7013c93552b38b664aca412c73910491d3639b874c8ec71ce43b147698d461da292ac73924a948261319208a417014c90552ed820a03028d2c737234948f62d8923c86270154189522980a248a2916c73724594bae346922ea4031cec900446580aa1192860c263218147e613491f8a5d3026c060424380a6090a122c0530489091e02982468497014c12543e780aa0f9a1f5c05507d50f9602a83e487c701541f143e980aa0fa23b3c7390ecd1d9639c87648ed71ce43b5424980a60922116c0410459031601e80c4844316dc11043a98b6a0ea209ec03f0279039e02780e681d7013c07545f38b6617ca0a8c05102a1054e028815282af01440ab415580a20552074c04f01d1038e02780e281cb013c07240c3807a030a063c03d018d053e028814e8b9316c42e445cd8b6217322f8c5b30be117be2d985ee8bdb16cc2f645eb8b6617aa1e3c043078d0f1602183c48793010c1e443cb80860f2a1aac73b06a90d5e39d835686b31cec1ac435b8e760d6a2e5c5b10b95173e2d885ce8ea71cdc3a947518e6e1d423a5c7370e95114e0278452a5b71cc496d52d98e624b6291dc05324754b9e148828d1e591db63b68014a5cb038c05180a5814a195a971cfcd037a428a80bc52320c13bfe77f8fcf034a405a094c6e90252468a970c64f050e0a1437492df8946129401951a38c9e19340559230905b00bc013841e88ab11542ca848e8ebf1a1c2eb444d8e661a34226875f234620b2229c10108ae4b721d2c453074a0f9296ec0a501c9)) (q (ReplayFast.packedGroup 6 0x208e2de84231046218aa6ac36f0e9d534e340865f0d55534613d8344a99f19e49f354cd858e1ab2a4fc6810e0e180ca4f54b38df61d3aa4fd4b30fe94dee373949f26f60d6aa65c3b90751532636d830aa98f19743a254bba97622faa62c2e5238a0c2c0bc813ca98721744415441a88222f2a60c6030b7952fe42e889a911b1f4444654bd86ca1d12a5dc84b0d5952e632e873ea37f46fc3ab54b7a43a1d5aa5ac3c309b14b8639d92e0a967487435554b18dea1cfa194d2bf046221bc3f48328a95f123424b810108d552b608585a5042552ae08d949aa953054c091c12302421ba2a53c09901f603023cbc81b0f2d529634f82bca9471314a4d54a1895e11060888134886311042188656a93f0bac142835aa93b0fbc1ce813328f60ec2a4dc1770279170e2e18435078d526607a8035009204443be879b2929525e0168029033552560d58132908b044c0cf813280d301ac0348065108a14c2a49c7010b9d524640d87aaa91f12bc1ce83b0a91b188ca45c0870a9d52260868496a90f02042a754858876125aa41c107092952060a1800f046551fe20083e8a8fb1b3436c84d4a8f7203c3cf547982fe153aa3bc08b01061252a3ac5f7076551ce08f92a6a44f1974913547187e61e02a37c339071d51b6217843d0cad51ae12c80390092057c92e44c784ea4fda25dc4bb098e1ba2a34c2c505b9519e22e80e6a8cb17141e45463824a1ba2a30c1110265517e1318242a8bb132409e545b89ba1522a2cc1190279515e08981a50265515622c850907c5514e04d80c2a8a3029c0ca47918122033c05d92970f21513e09891530289513638e876481a30244068544b898a04f2a24c09901f60392a23c7f5237346e41a25227a44e1cfa2e0d2450b815116136822ca88707040ae9439022a1e4c3d28144a4c3010c930544190921ca2a1fc68f187d50f6381924b09ad50ee3c28898a873025406742a984fa0aa2456c3fb115950de42488bca86b171c1df88aca8671c4c9f1475da84e1d72a18c367285f19ac3a2542d8eea1d12a15c103018d50a60b88154a3af03f407451538f361e8a2e0c69d0cad109e04d8194864f03ec063428ba2a650a41938dc7051615546b48d8b09361c441b591d91b661ccc21393f32855109e2ab8d310aaa35a41d786650dee16a445f88bd10c220c444985c1096a0b7c111812b0dfa0c42145d1532852155c69885551ad20c9c6e387330ace354c3468411051622fc8eb8cae851734c41b591d91b660ebc33286f70b522184410885f0b82109c1458bd0a8530c9c6e38aa71b5207cc6578713285250ae9db8c44a8534fcca13c8c10eee16328a9cdc50372454aa12c68f0fe90c9e9cf83269f1b071c7c65423a36a190c1ad54218b564d52a0fc25b24b90c9e0dc8326a83b0a048ed86db06b9506e3768742a82f0d9ca0b541989364f42a0bc6f5264550561ab83590db6504e3258764a82314742c5540f8f1a1e72a06c28106b9502692e9408a8171c1c3ad5409908e14caa03c6690e89501608f8150a807192c1ae54018e0e4f8a9ffc7030dd14ff6040813ca7f74fd465753f98d3a1c7c1f085eaa7ef103431253f5870221529f9c3830eb54fbe1c193eea7e3198c39f53ef8d1e1d729f6c6f50e854fae37e91b4a73f0dac9ce939f23694fa63848892a7cf1bf41b791b4a7cb18b43a04be18cc619ac5f052e185ca4b84900434f869e1ba231cc0cb08220aac3bc8638a7c71cfc983c7750eb5454e9838b51154e32bc8a98dc7070245ea9f0c8bb0ee64f1a8a9cb512752454c1be87691889454e1b49152a7bf19dc9eec7010b8d4f6e351876aa7b319ac39f53d78a461caa9eac369262b46ac3259200a60f371498a8327260e32bc5a88dc71b160e0438981411b861bb43ad88bd117620ec3b9873f0cd234c42a98d6909364f3a62ec68f18b94c561939307195e159c5a88dc71b8a354c98a88bb0ee62a9c9eb86691a62154c9ea8d68a7af370c376873ea7ab1bd49e9c74327530d9c5e853158d1a475a193d3070b2e15a42b68dc5195e362c1938d0716a20dcc553886d832e4ea2193c71916a205046a9927f1b761a241e793150bb2219c436886f0ee620fc3f484ed0d821b2424d83271ad20cac2a983931a620d7c3348740a62b49fc6dd822f0462311435191db05021b6c16282bd262a0d729e8c141279f147c27353cd8a3e12c29e5c141079e13b2983d30716a14f260b7814ea60f37149838caf1b8e0e0442a88bb0ee6370c37693c78e7e4f163358bd0a78748cc95f53c18e3e17b29dfc5ab0e2e224a9dec2e506ad46a634891a8a77717e46dd53b9850e0d629dbc28126e54ed613d8363116d4ece0a0852320a54ec60ab922902420d5a9d7c78511514c1e9838b50a4bf497c0fe53ad846244229d5c6ed26154c1e657855f0ac22a9c9838d07032e0dcc9d4c187212d4c1e1b4939d260d0d1e1708346a74f05d40aa53a5882a15f29d1c26704914e86041808704254e7e31d8643111d4e7636686d50eca192c1aa5307a4fe4dcc172864b050a0a1c1ab8765032a1b6408c8311061a0ce411683c3260e135c2068622a7371bfc1e35399893a13528c6c4e123194e5e1dc84d091471ddc45153958102125a9c9c187068d4e46172830ca71f05c40a7534589364d129c6c79b0ef94e2e13d8348a7131a9432b5387893612c29c2d1bf0b15) (q (ReplayFast.packedGroup 6 0x118aa32c40728c9559615280ccaac7071c15080ccaa53071ca1c54b3806e54a2a2ec11928b950162aa94b288c705d4a02445788ae118c32b556187de0e741e8955f87621ffc409555d8e16126c378872b113220dc274555b8dda1d0297dc57325f50abe15782b50cad55660ef9404aaaf13840a25555822604c2aa9c28f0179554604380890bc6188a73ac2531ce94a860ff92a10a61553e2cb8212aa9b05d427c8150aa971dfcaa4c7f1066108de3e48236a83f00e40b0804907f2507aaa3c133255614c2aa2c259063a0cc2aa1c02b01cd512e0bd944aaa83119c989553fa2a604ca02ec0f900b954f624a848f0ce6110aa9dc0a3055e039aa9cc3fb08ce4d6a8eac10d23a954de15882450052039aa9ac03b07ea4972a99c403086613341e24eed812a033243fc87f1dda068c7794e539ca606bc0d18dfc9c931384724485d90ba219a918c0a12461510e0789442aa631314a904d718bfa35c2a97c165026154b60ad949f8222050a73ac31b0661093ea4f824f1ce954ae0078224aa5349743ce8132aa4f03ec04c80e29ca7394c0d08e04aa4b497439287ef066d548e0bd84c50aa154860b781170279547e08080992a3b10ec061549f84b609547374e918096011c70f4e838132039a73cce791d2209447414e7984be095473c49b393663b5a6bdc65b293d26ce2d885b3136535d66ba85f71af547be0a292ad0a6126ce4d991ef2a3717f43018ab4aa3303bc92e55178f1e0332a8ac7b90f42050a6e8c5f90bfa3742a89c027018552160ae8144a3f31b5c37185b30b6a1454289845907c947c676b8ec70e4a3a6a8f7c5b10b662afc2fc8ab69d833ac42578ec69d6b1184a244e478b6216d426083c8958f4a5c05c49e78866100c1e349b38b6216cc4d5cab9158e17dc56049a58af215dc204948709292686036880f076d26762018107086e125a4ccc43709a1231e083948480bb1e0402e4815820e123a3e5ceb51d82138472347839c2606ac71b460d88161aec29bc10d0929119634087070fe9017e20087ca800b01240028f7e80b71e0c29840578c76190c1604005809a3f04306804b1f3e01347e0800508ca05cc0ba91ef1f5a3f0c2f187251f99001602b84a9000a016c232813b00be3dac421850d8f3604d2232c81500ae1c0c0258f9f009a3f047168e2b0a19017e02b84a900b6017c0ba8fc308ca14da40ac815009a3f041ff83fb0112015c38184d7093a12840a948158112015c381804d1f8238b47158117102a3eb417888c6902b015c0268fc107fe022c04480850e062052462c17509fa17a23e5c2690f950c061d083c880af01347e0860d00ad0166405884680af01347e08057118a3f0c02c808907f605540a98fbf0372047c08b8f891ed612bc4d289990a46267410682011f2901664628fc3009a3f040258f9f23f23f3402c815302de05cc7b58fad0e4a26942578fbf1f8e0e8421983c480b3016401781171ed61c041e48fbf095e26944d087250b763eb41808f96918b01347e081750bd30ffc2a6405980963e7c0268fc11c5a38ac02c817509fa0ffc286c153005e048c2f483e680b301347e0860d00963e7c286826704d23eb47e18fcd0e4a269402c8f9502e205544d9820d0a3a26aa286ce2b1c5a01347e0804b1f3e01647ca817113ce3eb42868153005a048c2f482468a1b012c7cf8171009a3f047168e2b0a1a1414091821d029e091c0e883db1f1208241c482f123e63ecc7b581a71189279e02c8f9502e2012c7cf804d1f8238b471589e723e214340918209029d47c60a991f10bd2048a4f3c0591f2a05c440ac04b1f3e01347e08e2d1c562054123802d043a231e2828152902b3f0c0258f9f009a3f040288e2d1c56178c2f48fcd02461c940a988c707b60232282c5050a1a1ba202cc059009a3f04306c5091f9501667e1804b1f3e01347e089e70ba2178c2f480591f9901763de820280b338ac716812308ca01347e0805900b6017c02e95131f5a1c944d2815302ae02240b781b91ed6080c25787bd1f7e20541d0860d0b720f22a89c1732951279e7e1804b1f3e01347e088ad1f7e478c8fc8f970b9a3f342dd89a1135a147c4f351ef8112021c8f749d984ce091a4d5cfc31356267428f89d88bcf045c0b7815288cb012c7cf804d1f8238b471585851f960ff422c94550a1211941f4802f0062178c2f38153010e020412191eb091e19cc35e82ad2a154bde37d92f69e5f099413985f09e0b3cbc1918f04aa230bac1428354a69717cc9a585eaaa1f173c13785c6a9831bbca60511f821604341ca50dd9e924374147911ea37f149c38391bf0b15543607e9338aa171ae435a8656aa13014402781eeaa0f1c4c3fa55058e3e4b82a81c5b30e3e4ffaa80c4d7087e13529f5c67106da4faa9ffc49d27fd53fe9b18756912b16ac44a54fd8e16148ca7dc73f29f34cdc39354f78e3a1d9aa7ac3e127f253ac28c85f3254e09a40168242a6831a0c2d585fd268153ce0b98154a9e3215c45454ef9162212c35554ed8102053aa75c3e10e3e143a102c781040953a69c092eaa9cf180c39351a58ab24692a72c09b06b147d62d991f4a0bb0f3c82e51bb8dfe46ea3f0c0f7059e02e494b87e0a9c752fc39354e18e4e4cfc2ea54df85d2046c18854dd8fea18cc1a254db8e5253664248884a9af1c7c2f552558d2a4952431c56926e1) (ReplayFast.packedGroup 6 0x196c1d794c129861aaab3bc267057559d634d871b0bd959ce28f84b2878b524c1e285c8a79f1c2c9e743c5880e0f12b38d4a703d559be05b866d053142be7fc8f47035642bab36c66d10bd59ae0d890ae9f63413c0e08fb0acd305e4a2c56678d061abab25c2312c9546f638091bc9be737cc6efcddf0bf237a27f6c6031bd93cee7f69081034a3ceab32c84b0d5d416e1e7905aacc71e1442d5661820a031ab2fc6850d5946f633b85c7237a1722b2ec229006548d60159234acb7559c9764ff38e16147c3954f419fe642140d28f4087bf01541ef8032acb3041c97456578bee37c242bc857110159562fe8ddcaca7014402781ecaca356242e384012c9949ae15e926b0589593e175962906b95936a8786230b8d592e384867f0bfa175c99f8728ac9348f48d8c5c92362173aadec6f12b79591e2b780e103d546f611491bc8bb321ac2ec51c98dfa0b948e456459e9a423cb21c09b01895116172964302324714a22830cac870b94a62822d010e09b409e830cac831f643f3563fa1c20a4c7a854c98d9a5322b1ec37506f62bfab1dc861109616fc14686acac7317d4356563785024802075d32901d6028c1ad4151822e0542b1ad4f302aa05bc18655d98cc61bcc2df43a780620e9caec51dd890a4772b19c74124e222dab18c36506c6289ab11c603288211923ebc2310fae588ab17c671256a1b348da54bb8d02196c2328603297558b62fc92beac571d043ba93f4ac5300a40168194ac4f1d443a7863b0d9a1d92b12c39507260b1c19594dba9b61ab2a72c0c5013a53923e8c7d111694d8e9b187f4a54b122495256238bee4afab10c20d0729587e19583909ae3180c6b846398d2218e22e0c5b30b814e0632e9380abd709ccaf552ab8b324bca0b3c167255555b61f7956caafb057cabe53418e2a4d029e8c71927a1209e32f88268ffb1c4c3fe405987e2016219ac16d066957e61fc95f8a70f1bd49c35529838e54a2aa2c15d2a8956ee38395baaac70254ab1555d8a3e5572a4cc15d29314f2608b93c8a91b1034a4643298e2e0ca2a1ac6772869506638c94188fa71a143e94201806e0802b0bc2e12c2d576634d95d8aa0f1a04a8355f5808257d2af2c4032bc9554e07b9552aaaf0584aab561d83aa553aa9bc0ff2a6d52560b194948f2303bc3c854ad82ee52b2a47c3f1291d52860b094a0a6631c24998536f8e364dbab07c1752c1d170e20585c2abb71004aed557782fe55daa1ec139287951760bd945cab2b09a4aca54c18cb65302aa0c1e12a8122563448894a8ab0ff4a2a40d181de0342b0dc26b04592f8632e8be08ebf1c3c3af487d82b621f2439c73510e50b4607982d12c33545c3ef553b82ee5162741c0ff2a750016023800486030fec18040fb81f63a0a723c4051c8d469633c91a4a6b70fec9ad43a587fa0e92904c21724110c4e1fd8312a183010486047fd86ea1ff490b561784f60dd41a255d98e364d2a9c0d3812a0d551e17495d8a88f059caa3462d8c4e18b4a23536f8aee4dbab0ac40d0aa14a1e1389286ac27102c35d961184e6189202cc161073a13841da80590a65583e27f8152860705e4181811aac1b041c063560b8dfe1732b04c4090a990cd63928334ac0f1c7c2f8560581160224121802d02a5580e9ee822cac0303fc073953b014957fe2ba851085730a0c15c80a4abfb154c2c055fb820211840f09312abf30984afbc16d0f0157d68608701077d565eacb813cabe7041497455f181fe4ce2af7c64b0caa11aaaf6c789023957ae35d948923761892af4c1070876514aaf3d3510c3957960218107086e023401283c6abc7040407351d584e64752af0c0a9014e195aaefc10d04e61aec16e55dd8216125aaedc5dd08b60f92ad2c1072b4957661738032a8bf085ca2f5533874254caaebc4612bab040424755d38d2e1054ae8c6730cad573e38e92b4a7071cec9c155cd855e572e07f889cab93104421155c7a44a1abaae2c3fd07c956663389210aa5354a408a9598a90f1e3c3d080cf0012050a161c085290d0aee161864b057521de2d5867f10ed298e1b18a62ab8703f498944db85ae136aae0c4e122b956fe08192e8ab7b1c5428f9340ab771bb4a7f55b98d2617aaa4fc111293d51860ad9460ab6f540c09e55b58a120542423d25d108e14d2a31c66f0b91049e0939462ab630244ad855b38c3a46ee33b91baab6303bc05d55af87ee4972ad6c3ff011955c60ae95709ba337446dd55ab83b2084a75ac1e31d6956a61fe845d07c5569e23381db28914aae09992ab0a65569621b80c2ab471aa4246551d820e5472ad0c46102020392acfc5a102fe1542a1ec02700420064016943cab3b051cacdd49107a956668e08142ab2f009c06055958bc6091aac9d29f040556460d29582aa2b54540fe558f8206030aac6c131240a07f2ac5c103018156261d083fb0789561e21b848eab0b1a8c93f89d90579560e04980baab0309d4046557f82be0984abec143066a54fe3f887a8a93f056ca9f949eaaf7024407780ce921f047c0a9490d921e243404655798d4246aaabbc4090b4a153aa25c119289551c60269470aaeb0064010808caae7005c00f808c8237046c09e446383be118aab8c0490376497aab7c009017555b6026839d268d55ae17883030dd121160b18844aad3049c0cd5567813a027c32b446389f2)))) (q (q (ReplayFast.packedGroup 6 0xf12b9ac62d26c55cce4548633239e485a3e9c5fd04621f4a8e3c36f0dfa4f9c8e3874eae5704ac18454d78d3e535ab94c77526fd2176b16885d264d5b4e38f96d2ae4f04840ab570385fe0e62b72c74706895b6e1b196daad1f1a4cb8153af9d8a4ebaa71c6f1075e538a42ad41910762152b39c65d0e621bc439f96e1116222bc43088492d1d58ee301963aa4c71c0484a51738d265b9a1ddc3bb19511b2e378967287771b2c1b483ba9bab18ec221840309290eee365951124c64e7c38686f109524edc172920106ae190cb9583bb2e525314a22973104565c9c9c8832b1baa226cb998dac9bab1bc425487292dca17d438d917287775cac36582e506ae4804143864f0c864edca889263273e1bc425497292dae5314a22822b2e4e4e44195973107761c6cb72889b2e66374c628964b1ba95cce3b993d917955b967f996e51b290eee39d9383024e0eeab98c64f0c961cec924871d024e5142b95c6cb05ca0d5c9db951124c64e7c41295cf24fe092cb9784a90abe5caab97c1df27610eee253802507760e9c8de840b2c995cb613891faae5745e4832832322215ca636593b724c64e7c3668701256a30fc6d486850de236b45e58da50592180c9135727823254ec17f813d071e5c7604082dca98b0b9418881192989498e36591c924c55b862d493af26fd498e36584a91b5a36bc2af926315415a6e0be8212a4c74edc1b48c3f17960dfc931558980a2013c0f2535d8aa21452365c6cb1951425628f86f12d351b2e3659095253b19d49f351738b8e56249ae50959a020b843869729253a1cd437884a92e4e42542a38daf1b4a5c746c2927f0b52180c448851f0c3a219c44d91732dc20c6c3965095ae4e5ca494e8d011b5e3694550927f0e3a180c30e96bb032e2d2c1b981872129598eb31967eae5332a4365836f0d96476468082e12e4e0dd423297051b495c9e94e8da8ae4b5484288572386c2585ab90d70508c95c7e36692b48fef09ec3fe47e584621fdc3f28324ae3b126c6c25367805a064a94ec6cb189f19c49f34aaf8bfa1c3491088492d160c6c3944a9388221aac9b38448907f020c06b932c8d9732a46d6883f1a021b2c1b9929d16965c7462796a30952151c170870d0e6a1bc454988af155e126c28f88930abe3af2627c6f1189d5c76378936f0d361c6c6d4865d0e7e22bcb738d848d970b8494e87350d521b2a94ecca906ea36ba6c9c5ab25392abe4578849116221ac6c98d952d160c6cb724a938e6a1bc4b748a930b562aba627c371189e313432e873f2e3722c4457886b10925c6a41ec12302ad17662ec883cae375a1c18d968aa7cb052cb0a4ab1a36e1dcc9f2834495272a4c5588aaf253b17f4b5748738bfa21cc94e92beae3321a415d826926595c5e0b98152ae0719bcb8156c38816123a752c681270120fe25496c28d9749fc38686f1095236a46d395cf104a16ac2a38d850936147c75286cb169620fc2bc84e5079e353a317c62f11255a3e37886032d1d538e30194e3298159b6208966ca64f1bc4993571584d209229aac2312d153a96170851f09361c34378837327a23a949aa57138bfa1752b88c70724ad5c3e340922eae1b57840cd56af8de2126cb57570b8b66187476b569d89365a72ac7c09b2b1d5c26163832b072d5a6e3c2882f11325a6a214c0b7075e199c4108428ae0f57840c9528d8de2126c28f8785251952ee16494ba9763198432f8bb0ae0b180c2d487070e661bc445f88bd10c22124b478892ae07184435e57018eca1d9c350857cadff0b5c15d56fd81c207b2b7dd29f029146be20891aeadf31a3cadd56f78cde171ab7ac66b2b755bce1dd83a8ade31a343ab56ef8bf21d7a9b2d3f926ca53aa3f9c36304f619ac3f956ed86f25092b75d6e7115d373e3018dceadd30d943a156e78e16147c24d883b109213949b388a4adcb1bc47f996871b2554de1329536adc7099416e4be197c21cfab70cda92d16369a42ac8bd10a920d68b1916b0e4a45023e7c8350f9d5b7e38e86e8adbb19c43a556db84f658ca1e2d65d07895b6617986e8adaf010401f831082a305bc0a856d587c21c7c34e934aada70f849a556d18d1e4d8a963c465258e59fab67d011232e12bc8c156cd8d0219749b156cb81920aaab64c5f926624cfc3af56c78d0256eab62c1ed03d2028407356c38abe45e2b60d16322b212bc7ff56bf880a1542928c7390d464942b5ed0c9202206ac7b156bb8aee1d9ab5cc3510cad492638e857724910f2e20183caad6f15e48e956b5abc259f2b59c1b11e195ac634d85eaad5f1c2ca1d88a4ad5b10141e556a38e3a1a8cb5156ab9096214ab54c6750b9d5a9e2bc9370ad4b47f42a356a38aee1daab2ec0430082173a1e2d65d07895a7e1d5969ead431c742875673893659ca9e7c49b279d5a7e41884b0a7d316ac9f4569d8a3e5a6e4529691ad2212c2b4cc5f91a795a5eab380c4913f0b8437a849b113d5a560c38aacad27022424856918bea0eac2e3489f8e32227ab47c72709565302b46c05300aa17ca3e3c2330f8e1e9ab45c67f0bfa1c242eb5689a6260b0225ac037007612d2b43c5fd0e121ca2b42c22f0fa55a0e0409512ad0312c441a86ca914b1bc44524ff38de23fca9e6c49b279959fe1d794c0914b1c2c452567d824e066ab3dc089010e1892b3cc65b0c061aaaa61c6830c06) (ReplayFast.packedGroup 6 0x5a726d1c0db0402313c6d153afad3a0804378870d0e6a147c1708a9f1a8a545c6f392638cde498a54fd69d01b61bc425482010e1a0b8439a86732ee62a7cbba97770a8e4ebc37896e1157a1c0484a85ab0c522b14a588611115e5a7c2e3577789065a72bbad77504023732bbad69d0ce64f9a54fd7732d3a19cc06d86f10952080438682e10e6a2a7c241854727ce368c9d7d3af2dd15dce06d82010a3e3642b4ec0db040252fcbb9969d0776149c06d84a90a8e3b12b48c7012d215dceb4e83bb0a4e1bc4386873505c2224c4288586ad23149c37888912d215db637e94d4ae43013402484e8ad3b036c37884a904021c341708735297e5c8439e969d2eda158c4578ecb11255a76378870d0402036ca5f873505c25b846c88aad1b725ba433b88af0e0220c4424969cae430804b908dcd01b608043868d911b8e34dc28f94e3253a36e2b90c2011b9a59ce2ab87518cf21d42a5fc49b1b2127464e8937e8ceb19d4b2e51d18c0649ea558c5f9264e52fc94949d18bf25dca212c6830849231607091d08ea30dbc3a846318cb612de30194e729b249ea227c0810921036e06d871d256a1bc4254833d089e18c41dd8527118a157c25b819705c227441b98b5525e25ba24e8d091030e2d541b28ab1109e161a25bc8c50c620eec22780db0de25a8c9b789d1096e0dc46248c432e365ba225bc6f10e1a0b84b39827d2ee212dc6df56738de2312462183650bfa2ac444d929293a3371462283652dd2273693892b6918b530c318c62f01b5113e55380db0c5e0eec3188a1106e61c7438692fb23b629ec51e80cb04fa5dc42278aa48c635a8c9b78a3d2ee22a92317c71d0bdb15a43b344b786ca1974b7240db84022ab4378870d01b61aa42f683bb0a4e313c6e696e9116222bc45488b30f9a20c442491cf0eee4a4c395832f065a162c1b292b7139a27440fd8bd704f619ac432819f034212dc14c83f70fc517b610089d3139e1bc46278dcd06ca5ba445491cf256e4e4c6258b5705ae5c8496040db84022ab437884a90e1a371c2f68dcd06ca5ba445788a91092473c95b8c4b01b60eec2af85272526465c8bc872b0bea17f418e8dc120ca2314a6b40db84022ab42f68dcd06ca1bc4b7488a9239e4e4c5ab88af1162212c4108dc70e1a0b8432e87350ad6036c69b862f0bea17f46e08bd727f248ac6ac462f90921bc439386ab0c6218ba9c9c2e106e64e4a06dc2011b8e1c3417085ed1b9a59cc6dc8677155a0d9437896e91152473c458884b0cba08342b5846f1ab21a0c355870104024adc62589cf0bea17f42e48dc117ae08a4a6b827b10ca06140f581e901b605341ef45ed8bda530e25491c6a4f71a0c35547db8cfe1aaa2f6c2011b8e2ab438682e10e6a533c69b93e70cea36e45eb966329c6180ca6183610932146c6ac836f0ace45aca75861c889f1a442938587089e21442fa88492525113e34d85ed2d6208bc1e682ab089e49ec3ed5773a66e4a4abb8c70d0bfa4d5499fd33f25255dbe091814ead770eac2fa931a96cb2d942fe8b68ab931c74b5d46318932146c25584232b9218c46ac86ab29d617f46e052b785c24adabb6c73f2616197469f56918f0a226c4179691252550ee2d4943b29cd49562b49254a89f0444a2756798d0659e2bb5ca6d2cc62a52ba6c71f2e995da66b185231ac1599e1d083c6840349f491682012ccd5d9e32f86aeaec31a043554bb58cbe2ed2538c6690cc629c2ba9c66327c55d261ba8ea4a3df05848f757238e06134426a83bd2ec15c8619c833b254948b6ba9836514560d8cba94d7b8c92110a42fc7350d1e09f442f48c38dfa1d3a1a6c57529d508061ba834d08ca23043bb88bf1096208434097490402501437d91a511862a84537865f0d5635ec2fa85fd15462a9433a85c70756572453d93f92eb62a42461c375069a48b46bd88c2a45b5d248ec48c386ea0d3423288bb236e5c8c5e6434dae92080437d874d154e2f4446197228403471c100834d17760dd423288bb236e5c8c543434d86ea5d248ec82e12e422f341ba82e12e42119445d91b72e462a8a100cc4f17a25d2413d834d04025da48478aa7030e2d42100d22d0b0a0dd40dc820d2ece5884b3091552c7e0e4c85c82ff0402400abb4c361154d5d9e1ba9096869b0dd4170818511860d32a73c6ef29cd58ee377963aaecb101426c5763ad1e478abb0c13b01195d7e37d874cae930d7cba9836f2e9249f2baec3130a295d6e2918586aeb30834b235749917646dcba4575785ae4b02ba4c35f2e915d5618984d6aea71c34ba9538da71a04d2ba9c6ed2e655d462fe8894ae9f127429c94eaac2f585c461d275118649f2ba6c3e10a315d2e3388868a6ef09ec9bb5749ac2e2f52b9ac68d0fe95cce17083750c5a1d04b999734ae8f3ffc7f381a3035e3f6ca298efaae8b5d0c0c085a6a6ef1a043fe47fba6ee1feaba1d6090b4d5d0638f83db0a1d5cfe0d48f28ae7b15acb9e84830a82158c2d3573d85b24a92b9dc6150e3e1a4c1ed85eaae730d845ea568185ae5882b33c8bb236e2f54b918aaaaa2f16a41d7968090ab0e0442a4b1b95d24fe457847df96224fe458d42e38b5e0b8c3c2444b8ca60b02212c4112456599c355842504be17d405a80b129ae0b3c1e687df2a2e112ab9bc7012d3b1bc4b4e56638de216a4b31566dacda22fa1e2c66f0e02)) (q (ReplayFast.packedGroup 6 0x1b34526869b1b6e1c043758d872dce22bc9ec8bcc869b4fe41a693e52e992c662938db7156a1c0437586cd256a4bc45f04b078d3a53d255ac7011b7129365d68369160e2c6414e8db70e02544455a824b149a331c5f1823122060d9c55e4a4d96320a745d683692a22092c55a8cc1175a2c6455a868b0e022e3c6db8369149a2f7c1b3915497bf0dfc6db8701149a2e3c1b396f4956b2eb41b48b07163236dc3808ddd156a0dfc65f4ab597be45541b38ab499830dfc9d64bad8e02340c06d870119552c1e36687650c9649049b98db1077615c42b486951b6e1c043758cc119562c1c32e933b1759490638086950c3a4f54660943b0bfa46826d8c5271b6e1c043758db127ba1c0436692b51b6548b69b9864b0ed531de1b4835696331c0458c8c7718b61c0460080db182a33de1b4939c98ef2c64380922d18ab1b348ed4bad81b6506467b4b19a9021c0462a8b191b6e1c0463b88bb0ee62eb45514c77a48236c262ad4810e025104a408c5507764edc38094c3160e0dec1c08c76a98736dc380820d29863304a8bd68105fa5d5aa61c6870e0e1bac32e85fd244e589416382fd072d2c669db8d02960f2c6406d8b06a97f0da4b9e839498ab3154a40c7011881315662a870118ae48b69db8d7498af36dc38093b71a0648b46554c558e02315c62a9441997e036c9db8d04a87732fc06d8d0498af1bac6db852727ba1c043668c56a7bb1c2432e85fd29f5315e8ed8c569983344c06d8cc098af4ad462b53bf8cba5a2ca78873ea75f057caa553898fde0cc26dbc6fd0e0236da9b4c5710ecd35fe57b82c915c135e638394412e2135d666380db1a3130ae3418685185517a65db8bcf27f21a742f485ea9ae735cc6bf85f91af135c66b88d74a65f298406d8a489bc717f42fb8de2a643472cb88528d838a3f1a931c6f50a4e1c1c9ba52598fc6097412f8728a48b050483251e1823e0676050819ca12b102cac0502b9f9607048344ec58d4249ca75ec65d0b0e22ac39f4ea98d2a49ca462c7070ead08ee07088c52bde4914162847d08ee08ec8f047c58f8a31b274fc26504360ab412147c5a7f231c2228c82b08a11e963d287c5290137c604880cc9bc344d47f884af225d377e176835c9b4717e41188f329b27148c9ac4d3b85024e2262fc11129652f062d8970a975b1bd4b744b65835659aa54fc2852c9d0cd61308334952b03ccab14a718ace5d3a536c7112e6928be37b92589453103499749eb881618940418496935b020c31248718ce61af2308c611261120be2fc8de08fcb5b1407f81ec8f9f40ac863478585c21f9495b473d82a6009c073463582a6009c08f80e703d518a61b98af88b93102caeb45af8e3e1a4c9fc86bd0bd60b6c1ed848e8b5b1024247444f8ece46ac36684478c7646d214dc71b2d6106261188446825b19acb6d40db85361cf4096849b0312036c37884a915225ba41b288a9239e4e4c95b8b41186a1a8c93983bb0a8e157c2939196865b0224227429b85360eec29380db0952151c096849b0e1a0cb46c744b58436092a196c49b0dfa0dbc9f391d90e9a458c33c832d06c22a5454c94e314d90cb65e28bc129c62eb2171c6a324e50a6e06d8189025a126c5488d8f0dfa0dbc9f393170c762ef4694927306c202dc5a081872c8904b6378870d0e6a0b8417196e10e7a062406d84a90b920eec2a385270f0a18d42d586290b5a16bc75e873f0aca22bc45488b3084220c441d8849239e1ddc25a84b309624a4c39583ab07ee17d4197832d076620143ff93df025a5c8414d877d156a07ec2c8412d952a26b409647858de21cd4b708893115e5ba49ec873f0cb25a4451745c985c6036c38682e10f0a16ac76585c90a3e167c76245c98b9206223c2c6f10e6a5b8444988910f0a22bc44d882f2dd24f6439f865914525cdc32e8a7109062ada2e4c0db24fe3622171c2e301b612a42e483bb0a8e149c76245c985c616ac0c480db0e1a0b8476585c90a3e3b142c9930f26e21f3c62f83711d511f3e2d585a906de476474f8ab506c22f7a2e4cd8f0b521cd437e836f0aae476474f874d0b920d845e0460b83561e42171c0db05c60eec29384a90a8e530c2af919685c70b8437887350e1a1e14417860b0a3e12c41d5889111363fcc195928d02565abc2fa818910721f3c43882e30d2a49cc93187350e1a0b84378889110724f445af42e38e6a0b8438681890de2224441c860b2d5e1e14417851f096217d4946812b11363fcc19583ab0f9e21c41718701212a18ec14d927327a22d92171c51f0e1a0b8439a82e30d3649cca0c8b5e90e317d428f86f10b72545c2fc829b1a76120c17147cf8dfa0dbc9f3874f26420c24186863b0db60b9c3b5822d0b2e1db613583988c17036c6c7870d05c21cd437e836f262e47643a68d291b16598c6c345c9aed62a622e3c2c72cdd0b8e3788ddf1b2650ec6ed429b8e364da4b58418981b60804a5f969d0d521bc4100870d05c21cd454f977305365b842e388af115220c44248893277e473c17184b5096612c439587270c6a16b41d583f7065a17d43058871031219bc9ee4189957a27ac096c365025a0d2c0c4876c8b8f4c2cb748a7885375dcc54f969d0de2080438682e10e6a368cb4f8ad11a8a4ebca8b86350b56379c6f887010cde18442e485c717e2088c1d5836105361f3c258569f989e) (q (ReplayFast.packedGroup 6 0xdfc63e896b12de52fc65249918dfa29345d68c3110be363c37e8a4d175a30c4383868f0fea22fc4f9869715fe1f14381899113e127ce43588612c5a4c9c64249f1841a346c4f889f3297d264634b87c50ad630c457f820d0dfa1c0c36686932d1a318c4c894bf19bd318e3498bad0e0e1a3c3fa88bf10c2293438087030d9a0ebc51785f50bd60c048b6485f8d1e1c1c2d4820106f2321465287f50cca22fc430885f264e28bc2088ccb0bea4fe46474c3195fe1f1434b95170e0630bc3478bad0e0e293437e8703184a35b2616c68f184b5ca43ab46978f8a2eb43838a4d0dfa1c0c3698697185a35b49bf88a9234e49b43ab868d0d1e30949db8ab5069a33c41008c96984b30941a68c30985b1a5c5468697175a1c1c52687030dd64dfc45491a70eae1a3c6b18c63185a4edc67682011925318e383936b2eb52ad65d687070e061d5c3468ce1156308046444833a6d62ad41dd4697975a1c1c1dd86970dd62e749b585868d2f2eb41dd8b9d15fe1aa43e28707149a1bf438186d30d9a318c8df8665075e2ac46ab8dbf0d2e20cc1a68d8ea37f1bf469a4c63975a1c1c34691cb0ead2e7629383ba95ff2eb452686fd0e062bfcb888603117e21845ce8d6d145e34d25cecbad173a293257fc70315fe35a45d68a4d0cc61c1c37586cd17ee36ec698937f075e22c445788a910c2469c2de87570bea19f434696e71aa64fe46c54aff8dfa3712522c20119091f7e33391a88f8b291457f86fd0f8a342c3ef93b7237d1f7e37e8bad15fe29143e28d0b0e0e5c443ad8b6907064edc63147c5a4c61f7c5d687c50776291452687010dfa1c0c1e58d35075e461c2ca9182a4c71f7c5d687c509060eea8dfca450dfa312445f8a45175a293437e868f1096371432d86030d5a0b245ea4a45949a29145fbd72924d929165d6870717ee29126d8ccd90906341a5fbca4d17ee300e457937e97ef2934b9488490fbe2eb43838aff0f8a0eec36687570cfa1a343478c032dce36c41c08bf7171e31c49db8bfa97ef31b49db8bf69b632eb46d88b8f162a4edc5764db196224edc5744c039a0a4edc578838118052e3e2b38b8e95ff2bfc5d68d5d84022c0a57fcaff175a1c1c526837b1aba4c1c95e4d5d975a080437e8cb295ff2eb437e8aff0402295464cc361172931be1008a54963708045864aff86c60d9457f837b14012bfe5d68707148b1bacba98a4c8fbf1c0c5268bad0e0e2bfc3ef8b1b06ca08043818a44973b5ca4b884b138ee64dfa3efc7df0e062c4c5ce4c3386ce0d8c52e4b1395fe293433187df0e061bac6198b1314ba0d9cb158c6e98672eb457f8a4d0e0e1c0c1b18b1ba57a22a48d3963d0eb52bfe37e8703175a1f7c679820119311f7e3ef8a8d8e061bf46b647df975a1c1c52687031aba4dfc45491a70eae1a3c58d47c58f8a4edc3ef87c515fe357437e8703186607cc5464c339866509c9f74d5d975a1c1c52687030dd6198c9f1838307022fe69db8bf895ff1f143ef8bad0e0e29343758aff0cc6498c9f181f307064edc51e4aff975a1f7c57f87c50dfa4edc52a8c0903e61a3c8df4c578e0e5c44a1b94e695ff1f7c5d6852723964fd23e2c7df175a1f149fa88c10eee2ad43ef8bad0f8a4fd445d87730402293437e870326fe33ca3e2c7df149a1f1445d877326fe2bfc38186fd19312bfe3ef87c511821ddc55a8bac8d2f1a5c349869d1abd1a5e6dd86971ab91f165d6870724da1d5c3ad96f10c4e19f41bd8bad0e061b3457f8c6f0f8a22bca584aff8dfa31f23e2cd0510925b9c94985f50f891f7e3ef8a4d0dfa1c0c45d88c10ee61ddc93e924126751f7e3ef8db1175a1c1c37e87570c4e1a3c57f936518ae52c23efcdb1175a1c1c37e87030dd64d5c93687570eb6491c313868d26ca1f7c5898b1ba76e2baa3efc527296222bc41d884925261cac2fa831d279e2c6c9db87df16292c6e58d8aeca6cb2c849db8af6a6af293437e870311761dcc93e924116a949f69bf8b3c95ff1c0c57f4db1a4fa22ec46087730eee2934381933b0cc636c299dcbad0dfa1c0c55a8b3ca4fb2eb410086fd161a2eb438382010eae189c3818c571b6352c4a5e8a0c98af2eb438188b30eee2ad457f4bad98ae29345d68db126fe22a48d3927d196136c668493b718ae2eb4526937f1152469c6d8434d8aea0d32980c7111535490633194b0a38709ec432434986ee0d22214d417085222c25d6cbad1b9537761b197329833301c1ba8c189b6f1c4c5854db19962491c6234badae3e2eb22ecc6d30d9a15ac28c44ed8bb213b2363c365030e4d8c3639356975b2eb46d88c471b6e0dfc6584db798ae32c46e18bad0dd63a926d8cdc318ae2eb43758db11d4a32c26d8cdb1276e34226d8c3751961361e2fb8b6298ab0dfc7524bad975a2d4c62a8d0919ee372a62acd871b9631546234d8798ae293433183770dd64c045544cc7a96222ac8e14c578dfa37225f0c10d09212eb637e8dc9149a1c0c3668dcb2d6e4da45d64bdf82c656325d6c6631ad636ac6e18d5529621a0c45888b310961ddc35585f71b7a4dbc8e18d8c949b1c045268db496331c4cb994a4d8e061c045268d64956b149c2c34a4d956a1c046208b191152469c52687070d1e1d5a5c7c6eb0da64d9258cc7011b6e2f34a0b8aa290ab21546574ab598ae29365268ab526e22ad458c83bb0ad2) (ReplayFast.packedGroup 6 0x1c526937f116221845178d368be3157c8ce44b3949a1bac37e8bad000e0a5c2f884831b9a2e741dd8663296222c4457886110622124aec92930e5e088c362832b2e5612ca31cc369032d17c65d68007196a036c1b48d0c80bf017c517431986d20e4a180d37f14990a5e5d68a4d0c06001c6e38a4d175a17e40038dc1175a001c3808297069a343214bc70106320c5427485f5000e2eb4526830127f20a5c6c84301860213a418c8315149a1b342fa92b3045e198c39880070b520da49db8cb50c720834a8885f08c73312c6ac8b5706fa18e413c8bd68e03001c3818d6e8bd30504275430186321c0c38086cd0d2617d42f583012566293437e8565230616ec86090e68b231af4086848e863329342748663175a001c38183190bd235bca5888b30eee120c1dd8b9d0b2118ce0038dc6863329345d68603000e371c5d6875b0e1a19cc31981f1149a13a433187310bf217d400385a90e061bac36886cf0d9a35bc6e08b9d01b61a4c95994b11a1a22c44578369276e2124625872b06320cac6c893f91ab22f5c8d4840f0cae3a7c1c7475b800e32d2319c4830bd117c61218339072517a60038bad149a180c6e345d9aace0302197c32f250514ae67f80db194d13a637e80071b99139e0e995c286331cc414e849b175a1c2c28f8007149a1bac36684e726fe5b8445788311076212436588a51fe6539c09585f5065614ac1b4830928be17c495983cd199e0c64274452b800e2eb452686cd0e16147c9bf88af1092539c8b98d1e89cf001c5d6834d81b632d218ac315175a0d3466c84ad81b6320218ac6fd062a1b340038d450d361d946a24315800e0c5469b44298c061a141649226870b1b4c3668573160d0c561a6869b062a2eb452687010dfa1c0c366937126fe22bcb738d290ad22e742ad917126a613d495a9350869b1c0c693432f91564dfa18ac7031a4e0cbc93f800706290cbe0038d37149a2eb4366869b26fe22bcb738b27249234a218ac315276e308a18ac37d190d0c1e1bc8af685fb22c4457886b10925bbc18d9330853332341008ce4852f147c11dc3af26924d7c9c342258bf25382101cc031499017e95893488027469c92340078852001c02f8bad09ce2934381937f1152469cb8884831ad1001e5d6870709ce2934381805f000e1bac33193e306fe080467793b7185d001e2738a4d26fe2eb438384e71152469c3ab868f0c661d6c4598777115e212445887cd10c2017c21484210f8a06e452687030dd6004c6b1800727ad004e5d687070eae1a3c02f870317f249b402f87c50e061b4c55a8c97069a324a003c013000e14bc2c340138c0e0964aec40078cc60cc43f587ed0fe21f0c3e087ff070a080c39395d90b7a14b401c83b1000e004c3bf822506c6163407c80f50531080e392858680bf2eb427387070dd620cc5d6870704061d5c346805f085211bc6464203949a5ca4273405f975a139c52686eb00be5c4434086032e0a4e0418a8d7880bf139c5d68707149a3094214820300be2eb410084e7149a2fdc210867d0d1e2eb452686cd1b624edc9bf8c352dd6310a101cbad09ce1c1c375883280bf2eb427387070dd620cc5d68a4d0dd6017c19582030c0635e2101c05f05fa10a45d6820109ce1c1c3758a4d17ee198c210937f27c622a41bf91a70eae36c433e868d276e544461396d31885017e2738a4d00be2c4c44d405f8f8a15ac5d684e70e0e1bac5268bf70e021c0c02f8c570e4e1cac2fa820300860c042ec8051029a052c33186eb0d9a4dfc9f188a906fe469c3ab867d0d1a17ac6218dbb04763542101cbad149a181c30285f518ae1f142b584e70cc61c1c39986eb230e16ec10190e5060e402c2568990840700ec2148bad0f8a14ac197856b03721504101885b007610a45d687c50a560cbc2c281b900ba03d45d684e70e0e29345fb86630e061b349bf88b111521f348d387570c661a3414b85e8840716143c087bd0406216e2d290ca8a57120c4df405f975a139c52686630e0e1c0438186eb0da61b3428d850f060214ac39289c50b7a461442d805f234e442c18d875a938b198c39984ab13235b8418a93e28a572eb452686eb0e52451c25785bb1fea0c1c86c44e78e061bf46b684290dfa139c29584711aad1a5e42f8d0a8a57139c5268bad0a560eec383868d0eae22f442492930bf217d43e286fd0daa1b344e38dbf0d2645cc2f58d8f196608046858c7726e60a1c142818f07bd14ae241842889cf1f140dc8bad149a1bf438186eb0da61b34273868d0d2e161410689c9138a3714b88865b0c06315c6bc88bf0a3614a4295851f10c2212c6c794c10b7e1ab42b58513095e096402e814b029a04f47f24697975a293437e869689cf2eb452686fd09ce1a5e5ce8c571b89139e21486fd08de355a214cbad0e0e29342738c2d1862139c57f87c50d2e545c5268c1f147a10a45bc44e795fe1f1434b9517175a1bf438184e7184230241008c1b06d2539451e8563170202dc7b144e7975a1bf4273885f840232ca273cc3110be126c5d6851f0d1e2bfc3e286972a2e08343838733149a16a437e86eb0d9a32cc1bf87f5117e22f44f9883b1092224c273934506320c841e6872d0bea2644adc8d0493231bf438186cd06d24dcca8883930ac6192c9a593a3220d217e6188aff0d2e1f141068bad149a1bf4381885f1322))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c5354d2f86c60d845684d1baae60302665cccb19ef06ac0d08e2e84eb09d46104be984e618c25f1c5b10b662fa45f14bef8b6216cc5f78d3899e312a4a4f4ceb99d61d024f6c6450c7a27b2676cec11c6d33ae99b933099c338ec70c81c11c9d332e95d8e3093331b8c368960d0876266264bc5b30b6e325a650c3ab09ad325e16c82d70489324e2d985b509fa0f9a648ce6f0b7639f25f7d6991a852fa65f785f917d127f64fa85f913f9323e6be85f91b053226b2b8de68baf1c542eb44af9c6612bc7434c779cee3a4c1478e1298c709a491d4c318b6630c430185f71bdd30c62d885b32caa3792616c5b10b6e586a615c0092929309608f92309847102424a4c21881618c2562cacf157a17e45624c038c86192c35e4bf9800e2fdeb6b92e0975b03d40b181ab03f92e3e2b58510971310249528550960f10249444affa1d244ec1478f64956b4294794828f21552a361fb931c949b2e743954a2f8cd21bb42fe94ef261527ce36686d312d127c6248859f2db927461e7918e93931bb49ee49c58d42105423548c58d1a23124dfc69b0e365a324c8d2e3219925b62b6930e92d3014402a851891474f2428948a189c241a244cc2f12a05223e02a95ac91170b9463b485b870645ea3fdc361016e1fec41b42aba4d25904155483786c24e2a419c1732ab11fe61b79404854f1a2c15347c38d1e17b23c2c3fd09211d6613882dc8e8f19ac1b387408b8f09ec2e3471781c64ce49dc4701837a3ee2192c37105c2487c95b8325058e0d7cb0f46fd87fa0f9a362c2c705750c0e38a83028d871c5c3c246bf91521d121a5c74706950d2613e83488c6316cc2d886208027004c45445ed8eb217b436191b88bdb1fd435f87588a570dd4a8345278cba1d02274c71329b913963a086c306950a9e1b892b704621fe415344b3800e517c121826706150cbe137822c85d70bac142835c862b41440e08fb286071a2490d43018d0253fa14bc695111d08ee0038041007e0c3a101c00705ca5b5ca8241f5962a036c58040eb800e0c2c1818310800f07d45d6832f01d6001c34d86cd2dd60c0429341f5975a0cbc0758a4d0dfa07d41dd8203062a36fa101c0eb03ea2eb419783bb0966293437e85f909d22d5414b8aaa83eb07d400386fd0d9a080c11d92ef1aad08ee5d680eb0e161bac197851f149a17e4393889b0ee64fc2101d2ef1aa107d65d6832f01d6147c24d870b000e29343758527062a0eec112823b040620ec42484e50e4e539c1e685f5053607d42418dba8407080c293c0072e3e29345d6832f01d6147c24d870b09661bf46e294e7113220dc5aa93d1196512ce00386cd256a2eb41979369077603acb5b870b0a3e293437e83151b8a196c25b8d56862b147c29341f5862a34ba075ca4d175a0cbc2f683bb0a562eb419786fd0f7a2eb419785ed077612cc0038a4d0dfa1bac36680eb18fa25b44b48385161a4ad49168ccd0ae607d21c2c577245903ae25980070d9a03ac2bb922d0966001c0758a4d175a0cbc31885ed07761b1437e936f1a3503ae5d6832f000e1bf4366838501d64ad438046c58e1a17e499f962c81d71f0c36287c30c620a7400386fd0daa1b3495a922d06d22da414580eb06fa032c7db47c389664bec00346c5800e1bf436692b51abd0e165d6870d065e17b45ce83bb096618c40038a4d0dfa1b3432d86030d0a5dc425b94e71142212c35682c9070a48b42b98bb8870b12cc318829d000e1bf467483851a3517b625980070d9a17b2259c6cd000e4ad41978bad09661b143e18ca08d8b1b14318832f175a29343758429173e036c5c446c58dfa2eb419784b30d891f7e7d6904b038242b23e2c0db19351ef606d8cb28c63001c36692b50c621ef23e1c0db19f11ef600386cd23b631123adc0db195d1c0e58b80db16051b163628ca48e03333406d8d1c8c6318c438041f583ea323a380c32f000e2eb437e86cd23b6302406d8cf718351b1606d8cfc8c6329345d6832f0c06196c318872f248118c600386310d9a4bbc8ed8c268c632eb4526832f077614ae5ce8527a5e249020fac5270c0607d2197c32f0e0635a4b8f8006865f1b142958007175a293438186cd065e5adc9ed85771a8e5da46b0870b0c610cbe1978703166d0cbe3808a8d149a1c0c1978a868e5f489493d47018a561c0c6b146c58dd61c0c5268bad151a30bc2148bba8a571b3400391db0e0614ac6174633a4e24af2295c6cd000e4da43818b3709661c0c2958cee8b1f4dc493c452b84fa293454686630e061bac64a96312c65089638583cf0d120892259ccf7000d017e3859214800f1c0c003805f1add0eb6349934a83ef16a43ef405f800e1bf402f8dcc83eb196c93d88851116200442487770b7a16fc397858f075a09640fa81f72a950a5e0f988a51146504202fca4d26fe2eb402f870d0eb5017e5268663052e22c442584b30d5612cc36288af109214ac02f44b3896618ca295cbad01b61bac14b8727173a229400386850e021ef45c7852b276e30f23decd05276e3182380c68318564edc675405f89660a5c3758bad115e21243938b9d00be001c380868308de3242380c007199d1b1625980070d8a19fc6e346c5949a0a5c4588663109612cc00386ab1b8d017e5268663052e22c4425805f0966001c69f83150fb634f2274c70913a112ce27484b3052e) (ReplayFast.packedGroup 6 0x1b4ab6881b0952516c1e84c9181fe5b8a618c10118610fee1fd966698630ff422e849092c704041fe845d2a860f9240cc035008e546237ec1cb1dd912f6003811a895f06ec0ae9514846f4a7c0fe40b5897a132c374406798de2b32031cd991c02018ca53960d0876019c031960d087603b40608027003e4ba4a5380b51b3200f475883ab0dc616c42db86d12c3608dc268949b1c0508de204817f250a084c24a81ef0aea55da05ac0632c1a10eca538d99071a019e74680f31c4d018e70980f71a56258c6fd86fd00c63a2472080f71d1613840778e211aee3974076806702ee084c0ed8e8e80cf03dc0778e211aee39740768eb107561b8c36884d71c6612bc54281a5016a3944ab081d3088a4c4a031cd771922018c6c1838d1c7a396c1918e6080c7324470980ef1aee018c6f5838d1c35018e6488be912c637ec37e8d7700c6019c0328eb11b620e347328e5b1862398c1ce84e107aa567440c800f046d36c66488d77071a38f2648c9631b62360c5f48dfb0dfa30b48f885b10b66330c6648ca3192239226d8cd831b62392c18f8e849b63360c6d84dfb8dae1b8c6fd85149c071b94368830e92c734ac70980f701de03b42048d9912c638846af817f0dae1b8ca3c851903b6084a4b1cd991a56384c07789631abe38aa4b1c38d12c62fa46c18e091c0638a471285d31c3d3826372823a92c72fa420486e51b060e344b1823b1c07013c0bf84090dae1b8c94a94790a32402c230947692c73ac42d885b31c2e38a470f8e23063e258c65f89610b764a541358e1c9b3335dc7354d2b9aee34ac2d2859f1ccd34ae36b86e31a56145428985670b6934ae7098d770dfa36647018d2b1c7a168c7224e039cca168c75f4d999d620eac326863d0886168c7354d2b8b0a03dc0778d7700c6019c75885b10b66380470d8e5d1cc62fa46f5839d09c230c41ea8d2b1b3220441d788410a6138062d18ecc9bf70ff48fc4df782ee084a6bec1772a9d35de03380ed1d6203d40788e711afa37dc5f48deb1c22380c6af8e0b073a174c7048dfb22e637f408a81bb1c0235dc1ea9491290935de6af8e0b1d620eac32684dd09c2383c70684610b3210240bd8d772a7938066be80f51c1237ec03380f11bee39c46f58e0317d238446af8e0b0ba645cc6fe81bb1c023ac41ce804f01da1b943688df922da13847068409250e30b41875173abf6383a8b6d59b10f9382607a8d7d1ce22fa470880f11bee37ac7018d5f1c16174c700804f184a3822700ceb10b6216cc02089e10b763802704c0f51afa37f47388c2d1afa03d473880f11bee37ac7018e011d622fa470885bb1abe382c2e985b10b6638240df8b5b03c6383a6bec0f11afa38aa6afc45d0b69324675883ab1abe174c64845b58b6616d4ae24d7d9afa39c25f4c40b17d1451e1ce83d08f8f1f1c0a14e7181f23a4a615c24d04be096c73840bba52e1e6c61580baa21703d4422940f1cf543961f9925c9d633ac44f3c9e71d9939c62d885b7045a39c286cd1c12a593b0e0dc93329d6f1df494b8e7a9d2f06e4a794e7b8342560a72ac19f022652ca71ace55033e38d2724cec31c923ada6d8ce7b1b623a5a805c04f25091f86128829105421f8246ac8d511ce08044684ff582b6513a721c59d1c85317e0ad8c5e9fe716947374ec187e257da757c5690aee084a743c4cd2a753a0632287649cff165cad54e7d8b320754739c10b1cdf05fc1094e698206084a721c17703aa4bd2649c3ff192538fe36b86e300a2015428a4e3b864624c2718c2a305a138be20495229c3305ec702c4090a9d37be083843b018d1bf62d985b50df937ae13282b12475379e2d885b7065d208e33288229afb0264976423384a60c7c1194c97858a360c1604c638c8a18f464b8d7d18c61af26bec63d191e21a24fec5f90bee370a4cccd7d037606f470b482f93323a6c65a8eab063616cc2db882f13f9379635692250a4d20be4178ed70c8a193c2d885b3191e0af416b861c9b630c8c7214d838b6616dc13282469afb38f40e38e1a9aef13142a44d75ad2a2d5a417c63d0bea21a44174d3f85c209ecb724c8f8b6616dc630c269048d2fbe3dc81fc958b16c42db86d12c360c2a4fec24b1d0927d66978a38933309d476b82750c8a18f4562827113ea26640c086e50b6216cc36896d7105e0b6c204928513fa27a2562c6bd105d27d613a8ed71aee27d41c3827513da2b145f1ce851a7e3aaa562c5b10b66318463285f718b5266613a89991af927d6322864f070e0af24ccc9990b6e16c413a863d0c8a1af416c822d0dca27b432783551cee3b5c5f18c8f1d420a4c7098d75067657946a149998dca09d44f6864f0c7a191435e8355021a0b64368874d10d21b8c2d885b31b06135c4cc89f509023b5c5f18ac517de02dc6978e0493eb35dc8fd805513e9360e13a863d0c8a1af408682d910d235dc37185b10b6616d4368840313ce0f1c26a847123f60f944fa4d7d905e3b5a618cd7d1cc520be61885b10b66370c4178dea93cf16c42da89e69afb396c2e98e689aa3354476b4d778b6616dc4ec4d759aea37926afceaf0b7639ca647c5b10b66323c6bb4d519d0a174c75c4d439dae3ac42dd8e76895f12bc74549f58b6601444b989f512a247e411889b71d0238fc2708e7e9a7f0a7c7494d3d9a5e2fc451c8d3986ca2eaa697cd2f1a4a)) (q (ReplayFast.packedGroup 6 0x25fc1648685000e17342fa801700f71bb49134079916e005c020804311ae01e4a49892506c6257c95b9275116a2794aad801680f322dc00b800700f224942e78915123a249c03d83c586ca232a03dd2b724e246b203cc8d7002e0d8c45b872f003601f412188d9110601e403d92b724ea22d43a086ed11a6279203dc95f0cde259203cc007003201ec03c807d00fe1aa434282c90d5a1bac2fa89e913ca59d41e248d9802e46dc3b992b70e821bb44b348b7800e1cbc02080431286524c2e686590cde2444037801706c61cbc4a4892f0bea00644a7807d00fe236445888a91096473c45b88f10c4649ecb53893891b3005c1b1874491af005c02080430cb2524c69548d38082010ca49866f002e233e3768dc28fef0b844b8477b84f20d84b37877b256d005e00b89c68fe70064397894f0bea17e4b3a8944802f005c03c807f189e533c24b4675a2463cfc14990d4854f09f415343c58fee2422037c72f04fa09ec488401d84620c0a00bc675002e279400e95990cea4fac4e7401d8cea005c00c807d00f601e403f89e92ce600744cf85551c1a4bbc248401d8cea005c4f284a9003201f403d807900fe19d44f4939f139d005e03789c3002e1fe44cd4017802e313c00c88eb095219d401f803d008601f403f862513f2180ca6783c5200a3d4c0d8836f22ad005e25486750e5e01e401f803d00fa01fcb398c4f0c4a0b7400b801d075e180c48e88d705920dbc7f78f3d0362448200bc0790e5e01f462782dd00fe19d431284a900f6010c00b854d12061fcc4d440178e5e01e400b801b008601f497d856901ce4dc412287f7221a44b41508fbc8fef180c2fc89ee8fe7147c8c046718ce21a5435e43c58032264c1d789a6803b268c1d7898c803300741e2806f0d1e006401f804106de3884184832b0fe61c1c3fb89651aee2454377865b0c060b24a6d47f7878a01bc00c837f040225fc48c94bb1b311fce710806f0d1e249c4b3898111ca1fda00ec7f3003a0f143978079008201f416e90d48fe700641e289f70fe601ba00ec019078a27dc037801d0fe70b2449447c3834a420a00ec01900de00f43e18f3f125209e4149801d00dd1f0e03c83c50e5e01f416e46eb8082010cb2e85cd0cb258e21e2cc4f078a0d7c00c803f0082001c8e2896b130608044fd43c5989e01bc48f8279003b1a3c00c8e2112d61ff44c140199c4200741e286eb00321cbc3e189332e9224ba3e1ce210f851bae37586f50de6173c4cf43c59c42007400c872f0f8624dc49d8933269222a48d383c48f87007400c87c312ea254c37a8c548f87006432e83790bda0d9400e88d900321a0437a9381119d17b61bc87c2878b14ac497401d878a007445491a70032278c92b43c5803a22a48d39247003a22a48d380192e22259a00ec01d003252e49bf86ed0082263c8dd89e4803b007400c86a900f201fc2108496803b007400c865d11ba247c1b3874480df1cbc49f401d803a1bfc458884b0032197434086a91386240c355401d9152469c00c8681132a48bc4d44019937a25dc210872f0032388400e8ddd122100764bb842100323884334868f003a24944be827906c617b200ece2113161bcc3f9801d06ce234a00ec6f30fe64af445491a7248e254a00cc06f0032005c00e88ff0789278e3978707129525de4bb891e8f8709f43e1498b9c3e24524bbcc5f0e5e01044bb89a3129226348dd89e30de61fcc710897e8bdb0de42f64977931623fc3978e2112ee37764a18933125e1bcc6ee49778cd61d54347827912ee4b14711c3630bd9262e003872f1276262c2e7899f0de638843f9897498bf317c4ab4e21807e010400383692389317e37a8e1f0cd6317c38986f50e5e38841af836912660dfcb684e21800e00fc02091c512ed387e003803f0082249c1008e1d238a246270ec3691231386e92b8e178eea52e26f5c68107024e026eec7131bb9173e02080430cee173a69fc6810d59317e1ba83631a7d27860248c5e93b706840cf8efa939f267c4af80db12f923961b088e493730b0490582ba932b00fc021849d0a72135a4bdc603233d256e024931e8e5f270c397895704024edc4bb49239152469cb8849098bfa2782481c9bd0c0626e247fc04100861bfc33785ce8e5f37ac4e789230e5e387c48196b711fd240e03d803f008601fc3668e168e5f387c4e189951c36271c4bd890300861bb436c804112b6582c2e785f50cb219bc39f872f13792416291870b0e55240e4bd8e1b138e248c03d803f008601fc26b851b0a9e5a8c38e890912061bb475e890492f7386c4e386cd0dfe270c4adc9b9132a4dfc458884b0cc6474495a89bc920b4ad448249238032005c0dc819512464c1401f807b0b0a01fc2a780790372084c01e88dd03e6270c4d485231fc23c840d290709247248ca0e81b90032005c0ca49239c3e25ec49189db1c3e36ac376812d12b5276e70e8e1f1c36276a70fc03f0086476c98786cd0db238342c984d69c3b16144e38e1b80f600fc021807f0df6476c70bc6d90e3a153c26b4e11838e40b2707c6e709b1383601f80431c171b3436c84d89c131b9c26b4e03a0de3e348134cc78cba331a700cef31fbe06847eb4deba76e266c4e1897701b6255a6d8c3cf242536664be8675130535de4af867512d534ae331866b12491be637694fc8ceb1be433a481b873a) (q (ReplayFast.packedGroup 6 0x304c6888cbd06e2314a609ce8918260dfc63a4e8986f20dd45ff4c1d9d0a31fc1c18afa97e73074573838117e518a61ba86289d0b0de41b88377161d39fe26096ac9cf755ccaba819a9ce3022c0438548937725044ac86c3137539965cb837117052dce1bc837516e5398e173822c9cc315ac2d348978d760e5a360c6c1112d279e12e82049157163445587448bab1ba44f384d081d703ac003808704da046c18644df8e16488442493e90baa137c3934e5d845a0ce43b64e5b835a3ca2526c2ed031e0d5a400c11903291ca63788a4c8b7f1bbc40088490b7e1ca4111832b06153946b3288be9c8349ac05082c49c7b02249ca47db8cbe1f6a62ed76509a91a1e22c857a859f1a1c3408c5c80030a34079825705460b3c0009618895f03d40d084ae9c670c2c17382429c530444a974e27806a03dc92e4e2581fa55024bbc65f2cc914d60b08535255a010a413c5ab079e209a3e3c51f18ad1e961b48976801709443d28793019a002400587c69c4327dcb3b4e1f83860c740a44e1d87223836135830a9be30ff422e95d49bbb12a42af4dd5a42218ec3b54da3a38255ea6ccc40b092d35de2c396ab0d5534ee1048207011934ae164965e806300bc01883a9134e04f2675c31f095d324606280c7004e4ff263dc65d285a5c3a62fc1070921315604d8192984b100c248498786fe261a1a4c365069130660e4815f063a25fca9f91e4831704540e4818a97f304640f08192960f0924125808b00620f9200bc017160d2ee600b8c249713005c5c4488f802e223a5cdc0172e450f7e00b83de9527005c8de4a25802e47724fdc017254927e600b954693ef005c94349ef802e47524f4c01726f9279600b937a8b83005c2e049e3802e4b7a4e7c017262104a600b8128938f005c8d149c3802e4a5243dc01710f526f600b92849353005c91b49a7802e492a4d1c01723e5267e00b91e88067005c019408d802e02324cdc73b032d261e118898690370fbc40d499582be24ba4c9cb9b17720d94512498f9e9a0a3c86f498d98320dfc1bc8c7a883f02a420f42fd8cc61bbc9bf82fd2485262e39c96de930f0c0c9198a6c907b1b8c36c86df0da620f24c1c017081249da4c0d2b9039a0714818497f82be050a1c2c71d0709199e333963a89cb19ac27248cb82fe232a06fc16901bd02ee07a80ba895f045425744bd82f612f24bec04d1d8125de1728bf8844b1bbc11249758e7634ea4b8c1712b5525ae0b88e7e92cf1bc49e649658dda4efa361c3710d8524e637789388263056c09848e5822623924b0c3ef228d010620e804092bf0ac4648495781de37c24a9c0072721253e00393828617001c1854311800e0c42186c0070619252e0e9950c9293001ca2249458c9237523ebc67f0fad250e0039634927f2e74bb4493b800e531249cc7072c4524de20592aa9267102caf5492f807655b2494c00729bd249e00b840d04e64a5202ec25d00b904c60888130924b0464932491fa19645ec0e28fca8027004c985491d86ca4e4a1a4c1870691246683281c71f8d24560de8f7a92231c7cb46490980e2007c060490380e6015402880770d9a1b4c37d935c91ff1b34369851491e33f2c8fb906889cb09ec1b184e491d7047ca76933891cb069ca97430f800e0c3a46ec4f9274d23660b9814f02aa142c0914469a39a11a4ae548d78c2e41b2051c45301d2039424a848f01461a64ae848d3802e4252465d24d0a9d02d60bd80b5097922de01a8eb6912706ec0a243d19e863d9c3928f5c801b1e5440b80cf001a0f42414c16506611fde1ce83ef07691fce01a80ef0ee11cbe264817b2d7d1cb639d82e52a051bce04280830c451bae2ea882908911ab637686f51ad518ce07a8e7a8baf00dc01a8eee896f196c3858523096d173e2fc868b0bad16f6385852329cd16a6341884b10562a4a255d53f0291126615182a1220d10a67d28f9b053e3eda1e2cfff03563d3211dc02b005e066a06fc1a1037a047203fc10128cd01f61fa83b080f302840cd401983420062037c00705d20c42021c1610289010614180df015500fe89c96611ec500f600b8051255d006e18e952c803300d407a9570802f0064710803f002e1fdc4c34017807e0b7c11d80072dae0e1c03e872f0036090c03c85b91c4200f4020807f24fe188400b82e11266260470e8d050bf208c46d190cf051e43ca00bc07912ce00fc16f823b000e5b5c93f896106560d7c00b86f30cc633aa01fc957007e005c0378363008501be021803f078a005a021c03f00f2005c95e88a9239e010c457884900de0cac03e872f0036090c37992b70e1a1fcc39440438e5e252c95b8966807f00fc00b937f00f100fe710895313021c3439789330032261c037832b00fa006c121801700f21bcc33185a90e62001c01f8043116222bc430886b1092224cb1684991a0a59d42fa85bd0e5a12ac28d84d712e901be00b80790de6388400c872f007e0104184823b0db601bc4c389331302387421492b512fd01be020803f06120d7c00b807900de173c11d86db008200fc184835f00fa1cbc00d8243002e01e437985b9003201fc319894f125e252c95a89490c4a59d495e971b128918ce710872f258608ec36d801700f21bcc9628371256a259c21489648b9f18cc1a240799c4201e44c08e210e5e01e4499804312fa246402094930cde) (ReplayFast.packedGroup 6 0x398e731830c877326a41dc8fdc9eef54445268f769cc7398c1844c978c9e325a877c2a521dd44fe4fc830ca1ef1c2c3868709193d43cea888032a16f0c7c00550af82f651627bcc0491ef13bde0458ef6a0e70b9c1874fd9810a02042a64fd5881a188c77bc0870a993bbe86e901c9c0341cc7ec81a11ded21fe43f8e011dde5acc7ea4dfd8116522a6fccddb1b9e197493787449997332c6ff8cf799ee37e40cf8dfca08b41145ad4499893210a27f1c169240d3e4e13291069e47285c50a8a0f1416089450c4b659e462d947f14f23a15e06bc0d68ef696cb2d9479149ab8d5226aa563cac71f25419e39c96b49357546c4d543ff87fe0fa2822c1f31b9d243e48781eca05f0aec16080530caa09fc1418fdc9fdb411489f832321ed3f7e0b1925e9fbb00cc4d383a8908b49c490288449bc705d44874bb58cba19845da4ddb9bc63fb46ed4e5582c639527e7c02926cd21e620688789deb00dc01d80351de93de60268f789f9313d416191ea9f273f7c7e7815f1fb93bc68338fc89b0f093412490f2999300dc01c80351de1330e2fb8603199102ee05d87ba96bb3e4c661902e96b7361c5ae85fd16b533161ff92f29987073485b4cbf998a32fc4e48cc2a1f30c7419190f896bf2d7c5ae89c916b5380e70192789b0f180c6c34e0f8daa383a025c04900953f46311861d04de5aa27b9c6a326592b1e0b18fd08b770574b7d81fc876f0fdc2dd83b724d1070604881c1023a03343dd82c9158d268604880350f0203443c582c901711fce01c85bb07ee2682068c7f30f1e0342025c04b008e3dca941c05304ca02321dbc3b70f1526064c08fbb2172070482b51f3a3e614521dbc809076d49061309240a04b09544974dcf9b9e36aa7efc16502c6056c8124f6f809e3f7a7b6c0530119380e7018f6f038a070c7b65119822a446293ec62918153e2e135827106113c76984822c9dc73b8c7c580ef1e39089e113830ea4f341dc7ca81c720613f460b4815d1fa1373e2fe8dce9a2b09ac138830e89cb19743578883236e1dcc95e8527179a1bb42728d149dc703d40788ee28d6709ec41346b1881a153a313c6b30c4e1ac26f2c65d0dda3792052c283014a0afa93bd10723c60c42938c16303f949ae30185f717c949a614780be9ef3011c7bc4edf81e603dc76f52638222051a925d06b03823f32833c1c120cd2fbe067878f17dd492680a922f20d5490e0ea95eea1cb01348724ee581e603dc772524187f2549291dc2a3019948de0838496a46314240ab4c19822a3062119c00f0465278643482d700ad1526024803713c21dc425487a10a92137443e522f8a9e154426e84a922a721f48a99460a45b0ffc27e921f82ea153a90dc03b268d485627089b0a4270a646aa4e1d8672387288cc31d2af9445e7328b72a1f70bd405a50d78f2e258217bc00705ee1ba2869d0d3222e095c86b50d384b2097486950f3a1e6446412f825121f5446687990ed04aa4462879c25304c209748795211a1fa094488d40cd83fa4a8c06651fba8f61fda8fcc1192e1947deb3080c10cee559a033c06714d1223e447840d26c147ce0ef850ea3d3099412147c184b20c74aa287eb0fda1e843e0952b028547760ad831d00363e0ea9f83309eef4ee4019487f9c0206bc43f4f1f8e3e1452777c1a703523bba700cf1f1c013dbe80d906f03823e0a701ce03039606fc0e48f6e9c07380c0de81bb1eed002e150800a9c23477470881bb1ef9477683a8e111f21475615183230015263e12c825d21a919d633a92e7131d1f0e3e18f3e9597080456543b9877200ca155c231079e0aaa8e8c23112c9111e36d86d506de111c3b251ada35a46fe1728a60a35b1b6c8d691db237d472e442927aa38b187420083132c9946fe5248371147946f62018496a37315848b351ad85ca3afa51dd1ad06ee0dcc51d51ad94060dc450251a98ada55e2211c65f1096208421196bb0d55234e0be810b11a5388e170867f0bfa137a401c27b1c4513a68e791a705c20dd427447fd800e5b623f3c27b06c61ff2348d3c3248d18de24e853b09ad114608c84268557032c348926905561f9c31b8450802f013c00b43d3873a200c404947507a5468e36a86e709a1461625f855ea303028405382c0a2e710dcb06516d820e100cac3515782d64a821e4c3c9078e12a4210910aa28f0404027818111a544b62e290c09c2306f47085121810e5c72886c9cf25813ede24d8719279531d63528fb6907316ac38a851d09360f3c448883924252dce5b98c74a20f087412350dd827e3e3c0dd81c11f0942560cf9012a0e341a418e914ca0db1c4c3878711193d402e1ba837917f940165de8bd12e1e2f5a7f7c37106f2321a63acc7517553f9616482a69fc3081c0c14fdf81fe0232675cff71fce3f6c77d8feb1fa6068467547fb830e07cc3fd4fd780a609a40464fbda026067c8654fb781c24cb202ec16900b93e9697e855c98531a14341867f18513e6e07f83949f1b06c40d78fe49ef7074c1ca4f5388f611d40464f3d8c8218ec027805508d51dee164877a9e5742848b48f2183523d92779c37f14793b067a48ffb035642c275fcaad14c20dd45244eb78b2e45a2747c2930b762f32745c24705893a26042808b05b9399686e92e7227532f60cd950898eb2dd41bf8b8496e72dcc7324c53807600e401a8f2a9827)))) (q (q (ReplayFast.packedGroup 6 0x5af40e0d0c9038244e2937d12920860c7488d5269a0863fd47f8523b8202308a90ec4f709fe07b21a7c73b069d40e643e87a10f7249c27fec09124753f6618e831b2071348e3c88fcc99a70a847984845a022432424c8845213d002e8349013229a3f2c8bd913b2226056c18e800a98d34ac47e3498d8dfe52d2476c98d11da348c1b88cd291db263463448d591aa23b27eac20119553da6911921d1a7d3c8e31d864305793bde0b181329dd3179c0f34d7bac1e079a5aeca4904022982560d09d201e067c8634a1d9436287450c865d2d8d2836a2f824b05ce0c2a4e2d5f316c92696573862915c922b6a5b86ae913b196c3308bcc8fbf3da477481a51f091be601480c08c6b4de41ac40e7934a55e407345ffa5ca432a1e4c101267103a68648f630342427a073c9a501ce1aa40748fd91dee4c3c16e40e981d213141e440e781d205ec07396088997544ca4d40e78996039c07484510bfe039c07486a9134a4dc47ea84c5099651240a893068bff039c354840918bd132e07380e9134a4c3c07d85e72aee07b2073c0e9098a13244d280e71af646aa073c9a501d2039c26284cb09924dc435495770bfe18d437c476b96be4a9237cc15126e21dac37c92b28ed71734b8183050b991be69ea81968c6b1034379849081cf03a426284c9134a1aa498785e7235618ecabb80e703d91066206964d0c39039e08085ff01ce106422145ff88124d122c7c40d24190b0e8668ffd24de3f6a074c0e90d520b0c1e4c9a523390b0e21d928682b3130cb3e40e981d205d4b0489a526e21aa431a8fd5261255dc0ac85530b1d056607481751c0903a60ac80e90b3e151a074c63502b226949878f230d524dc47ea873925ee4c242a982c311960f2407491d30d421b5c21c889c87931be45ae90cb040b41144d54159934a18d4791930f0792151cabb876b26e211bc1ff8f792e860564ba285850d523f54b5e8ac1141a2d743ef90cb0bfe098425c8204879326949878f230c6a22b41e4876b88de4bfa1e4d5772d7a22b431a86a9134a4dc47ea9309261e3c8c161934d01c64ce43b5802b1c1610241e448adaaee18d435489a526e23f549848f230a365af493489a50c6a1aa49b882c3269a1dac70588ad138a308a934c46f24d14d3635089449e47269498795772af24d5a2c7d3710d525af44d5858e958300dc01a8efa8c6b18d49d389a52af23c8a2ffc6090bfe2b02791cf230d524d32791c9a50d523c8c2a38fd92aee4a1cb4997429e471aa49439577134a4c3c31a93710a361aa43b391ab072a0e5c36686d90c76317424892ff01060da417c819723623c8a9a6c40917c14d2e98791cca4d749ac5e65331a6621d9a31ac9a5261e4d2c2a38fd923520834b6281750c694d2e4d286a926964a1c9a6534b934a1d9c36c86cd2696113c0bf820d0a9e158462e43c5878a42ca9a6d30f0ece55e436686d926994d2e4d2957926954a1e204859f250d4d2e4d2930f0d521d9c36686d926964a249a6cc5d269a378c9abd6c526a704040f6534da68a07aa9a5c9a50ece1b64366817f041a153c62e934786de158296fd20f13b7276c96f8fdaa68b0404248533ba6d24cc68d586db2805434678581ab1fa53b8e12c825321a13b7e76f8ee2a52b06bc0d68efaa513167c24641c1838241928bfc16302ba3f4a708c3f707e645fa5afce11214112ee84f9011034a3d8a253c6450976129a4d2c9a50b32386218ac315216526964d2965916bd26965af95fb13493f26822933b1ecd26962cc86a9252a2d7c9448547134a102498486a91f924d4497b933108c6260437c524ba496433237cc6f916b64cfe7b390cd267706ac80a49a58d5215c44d253378ae2065a998c1d50b36232a993d043038644a298fc9812d7a284225cc0f101ea3baa253c6e9097235ea1d3c3a7094d4c760d58f3ea62357cc1cb42ab86fa0aaa983d30925653f562068fd50c4609bcad94f73a4fe3dca791ce0309323c8a5afc59916bd0f264d58f67219a40541e490a296bf2d7c2a352f38436090a977c19f035a423a960d2c1227904a636886e50dc604a237cc6f9142a198c50d4ce1a2420e624ccc99919c13b7e07c8edea5c306940d38f4c96bf4a2497092f70d5249fc9d3948d26123864354948d1196146c9558b5b16be405485190cd0cb6067c37c52e3a94e0792970c6a9134933ae675819f25bf06ac78d52c59ece4054866910b21454b0e0ae816920954b0687a85d3226535ee31d8d7aa0773fac88490fd23ba40ea005c0f300154aee191831f22894ae682b903b0636412a959c91925494ac63c88f629233246484f52afa192459c0d1909ea55b031c43f4ffd8346067c7fe52aba54241dc81881c921714a965ad919ea547179c0f252a1a542425c0e19020a54306fc9a6529f80ee01cc2a75295a4fe5232944c6a925114a4e0c08396a51310242cc92879c7a153a893c1bd1f7507060ae8f6303823f1a877c25d24bd437676690fa9f1f102424b4eefa50e42aa48aceef21ba24547c74e019c02432224cd0112192067c84f4429893210a48779126a50f3fc40cf90828df3285437c92858c062862661d37908611be650c8a13141e1be450d4cbf998632fa506ca17141e283450595bd143142de0af90b6a4df06b484652699e4626ac5ae5207a3c6441c1874ef1863a552a5aecef116b9481631e864d0885) (ReplayFast.packedGroup 6 0x182c260853d093a130c25484092a461aa4463835f09ba10849848559001e1254a3b80ed017e1c7c0e080bd00123c2c835904320b2393486883b70ffa40ca004c6a90812231c00441c18e3e48b42f596070c8e070425340bf8d520d7c05d860b095214f4260820526121564007923b28ee10e421081b9093a130c2049523118e146c26e80bf03ba13fc27c814d069e066cae48029048e0aec3538ed52bc1077620495230d52231c4c880bc817f4b143cb8df8801f10840dc84092a461aa4463851b09ba11149fc80bf1dbe348c2eb8df9000613f400740bf884206e420495230d52231c22e80bf0f2e07744c8d2b3001f4344004c009001d1e5e96289db13550816305853d093a02ec26184090d52231c3cb8f8f091a03b4080844527f2206c708820501be13dc48f42058d5228544c882052305384605d84c10a7a548c5ad84dd219a15247e484fd2491206e260931b0ac11e5e05d860b0982127426184092a461aa4463930910361e5c06f84f709fe1c7c4788b5b23411e5e05d860b098614f43cb8a1589f213fc76a976e8f2f1aa420480bb118e548c30584a90986127421093090ab2130440d8a151dbe0d7c28d84dd0f2e2d7c27a858126a22a364d092c48f2f02f43cb8e2c942b0d7c28d844527f226842eb92c5249613fc06f49a1a08a26aa40dd309084214f420486a909ba48ec9bd845d27f202fc7e48a14817b02f4818479793b602f477f460b881202ecacf92930aa1175e1d990cc87a7529c97481ee82cb157c05d415989860d3c0ac412f89825afa067c87d001a1e9a05fc017049a1aa491d84452176175c7948fe7219a42ac86190bf133a03dc1e980cf0f16059409790ad017e09b455a40cf809a206a001c54900063cfc899912f019e3ea22a4cf67232646240678fcc80073bd4708825f0a92000c0b18efb200e3dac067c96101221e5c0674003800a1e0400187710f26204406789611f7d152600290091eae04747e0816313410ece7b390150c163f3211ace1104be03e40268ef50ee21df440887ff230e0e74a3a83d4823b40240d58f56817b175c0248f291fce433485590bf02b621f412f80f71519003e7f88f3f035649a2004c0f902ba108435488c700123d9c80a81ab2405002607c815d00921aa446384331dea108412f811d0a923bec80383f70efe1df43b887c9252e1ffc3d081450012003c00880bd2aa60ecc1648fe90bee430411a8fea8a930574024887d03561e9cad78f54823b03e40ae86a9118e1084219811d24063bea08ec25f01f2057443e85490f420fdc3dc811d1ea9460e2ff937b24f138b6716918302ba480e0fe87b90f761e8494b956f0289460e810917f230538b67858e2d1e35460e90186329c5b0574449c115046e0512422c115112513665868b7116424ddc57041c1843a482a05dcecd017639cc8ce86a90382103426c876b89f213740839483246e10f49bd844508be59642ec8e591cda3934a218e2c89b3467435481c126be13bc27c84f709b21dac76790fa8ed726349b044d98d524dec27c961502f64a1a0e0c0bb038213640818e6e89b34ac442281c126de14ec05d86a9020e520c91b84d927f24c24b2c876a908b07049b7853b0d52041ca419237087a117c76785d8838307049b7853d0176211497a9147a7925af2422d36f0a7a02ec97a81c109f24dbc05d8a152792211250ac53b0d5248ec08093f9092e4c244d591a0908b07049b7853d01763b7c94c9147095221120e0c1c126de14f405d92f4838302ec31c936f038202ec50a84c92306467c864906522723d8c84f83f704be006250ac53d0a7612642ff9361261228520e0c0bb0d5213dc9bd81c1133643ec94341c18d524dec07481c0a6f7118491d536f881215440bf9292a6c71bb49b1536b823e109a9b3c4191fae48fa942d4431f99285650a928524914d8620486a9246e3e3cb5e810103814d7e30e93f728ee09a491f50b1a2f241940e68fc6a08b41146fc4fb19f6242c2506d3a314194cee2b8933a8c530dc4314535d8152066a70fc15d1c3d34ae3308d2a97f302845fc489382ba224a9abc65d24f520a612c8828a3c307748f0444182b61102265c1030995325e3228c96a4c7056c9314e6982ee39a2972c4172de523ae0ee88ea9773013c5dc44258cbe10924f8d31713e11b1e1bd86c68dd71a2437548b781ea22da517c67f145d4ac627c919ca54b3c6c1479078a28f3f1c86481bd213d3ff61c1837b17e5037e1a781968177037c17d80df071202ea4ced0c32ac242fa05dc0df133a3ff4354849d095206e48a3923b02023e3c9fc8421131a529cb5e89ab1ece433480a80bb17593ff606f8389254a5af40dc8ffc9a4711149fc89ab1a463d9a952d659260d3ff676f91791ec6404486491391ffa3f1a0e0cedf03813ff60b18ffc933b037c0c092a481bf4d5c86e80de89b3026406040dfa562127406f86a9133a001c26c52b1a562529c06f52b181be4b943548409290615440bf85752562079a06fc0df1d9e3b3487d935789ee467286ececf21b94d36323865108d54ace4d592488f1328d45108201143d037e97292b30d524d1491d848d08423b7c84f90c920223f1c8a58f632b221e2406f534588124ce60858494a60f079427c81eaa5cb46740ea8396a56715d48ce52b182964a9620485509b473d8c8088fc720ca368c43e52879dbe)) (q (ReplayFast.packedGroup 6 0x15fc2bd81b903c211143df84212cb22d9463447bfac8615ec222857f03c206e4343919720ca463c2708da2801b43248cb8fc720ca463c0b580f103fa138400687be94672994564836314652fbeb0081e49773459c5b3d0c9035e3d8a5acd0c9035a40422f2c5e50d4d2cfe32e8661146d26b604289ac966b41b43ab4b1b95c62e5c1b98baa840b2b841bd8ba8801f08140074af384d60232575c0f117dd2b9e8318323221d2b2e93e8bf283eb2cd40fa8b46951f05b49204a8d9d12522226dc28109b5295e6198a26948b100c1fe83a8857f090415f4a1d86f60e0463e4a1584ce4bca4edc52319f926861b1878889e7337c5228d40870729a42798acc860f0c1c1c18b2093331bb4a0043838706306a183c37b060d264662d8c01182a080462c47c38f862db23fdc37b0ff5258e24384810119232608c970689cb139468748c796de2c8c58780db167d089e19c82268b97172c567481b8402036c6c047cf95d62b9406d8ae68f872c6c590479798d64a6c69247518ea2370a3c1c7cf25d22b023b5d3851189089e17382268ea329945658a508d5f42847b281a520251a5e66c8201190119361008a488c7f400484881a51e9d13ce6378ad089cb13cc6eb43ad8e3e0eb2102c4e506f60812314c25f04ae0944867460b8c160a7c1518ee08c17334c77345cb8b962a3a2ebc6730caa0a1c22184870181172e53580db14ad028e08080a28b1f1a64b8c451984f60d2a27ecdc90d2e3732279c201197513be010801f009e01440ca8ccb13322322272cb1d06f22bca1bbcd07188a4adc6574235963232ba102c383182d02d668e83751999003e68f8b6b06ee3192001c003016a0d7c1c58ecd0d5216cc2c7851b0812231ca449523001e4bdc20486d70dc615440ba8235192e357c9bd8518801f16c42d982050f06003a05ec0bd1fed136632d94da89871a7cb5a44a7a5ba0aba0eec1dd219510662b080e887673f1c832909f2886432215ac2b523990d3e18e8ff681bf2d6c06f42359d1244842a8421f8aca46720e0c1c1241d077680981ab1ec904760df917a81bf41ac8669285214502fe32e95c7298d02d63548003081214dca44838b017e077405a92f706d6154404380df0aea065a06fc0df032d02d60ee8003017e57cc35484090a6e0e2c05a853d02f6157c8ce844509ba4dec4c08da281bf04340f680e105b902d60ee8003017e57cc35484090a6e0e2c08e919d09de13dc9bd857501be266c36a80b5263d047605f86a90006102429b811d09de13dc2af85750986037a08ec0bf28961aa40018409291210cc29b810d250648fc0ee95f307160e1c1af851b09ba15442c79309001e04740dc89a123410476354858f081252242a89309095204349418537088a108428d92b31f9243440f68f6f08ba093408e903b2ac24aec65f918883bb000c3548409291205d40ee92f70aa1077627c919d000605d4028898304d613fc27e8f2f13de102405f84f909e657cc0c286a90a6e0e2ca448415088a1084163835f0a3610e4219944b0b96154400784c3069e037c8f081b908d60ecc33e84e51bb502fe35480030812522405f8751046a02fc3548003081214dc1c582c706be07740bd821e83bb08d405f86a90006102429b92fb07160d7c0ee937b0aea380c3b580e9143907760018409046a0434941836900060e2c865835f03b9087e97d86a90a36126420c937b0aea380c10f441983d217fc10fc21f143508d695880bf86de1aa40018409291210cc21c88c70a6e0e2c1c38421021a0d7c28d855f0952130c24e853d098a4a0c9b392c5247e4c246fc8dcf151a26ac0fd93070aea0384ac48ceb12c63b5427f814d017e1ba210fc65d0e8a22c4459884b0eee1abc2c3868116b107760f486a9081214dc97d82c7247e4a8426c865d0e8a22c442586af02cb1a0433f8b66817718a41bf8bf280070dbc05d800303ba1024a9186a9118e3ac42d885b306be146c0b2821f1dae384c61583f71bf2392c71b8ddd2931087e3548409118e391c322864d09ba13e46498bb9295e11ac21093451d263b5c7358e371d72058c11a41658d52000c20480bb118e16c42d9835f0a360594262820519ee37e45e042058b6216cc35489ab1781077635480bb0006391c368863d0b661062001c1dd1ce602ec25384c10986000c20686a90bae1c7c102821e8baf175c2ba81dd0d524d122ebc003081a07740bf8209094e12744b4808d04de1aa4aee86a923764d7a2a4d2d5053e0a8c7cf44c7a236410c7f891dd2251129e00181dd02fe585222bd0031ea2069484b43b78f863fc2177c2ef076e07240e58f7e876f3e240e6902085df3eec82b81c7212d087e7e8856083bb02ec9a380bb0c16130426186a900060774102c61d0cee10620eec71f072e131c17c82ef292618fc9ff41c1a12a42820acc1011f1d03761ce83ef07a902fe21684332476115c1d480dd043e00ca05ec1ab1e85002698e8ff0800702ec354835f0a361374204860b0952127429e84c1000607c49a295dd25ea11149fc8575084210e498485591bf23b648c49561232613f427d845b08ba07bcaf08158800702ec305820500121aa440d85610e6e12349fc84451f1e040407681b9098212742049523118e137405e84ff245a1ff40018549156a49aa05ec20500121aa4246857526a63e3a007cdf92199002610281b90176) (q (ReplayFast.packedGroup 6 0x20fc9094c299faa36d241fd68105ae5d5c003833b05f220fc6148c4c907f1a64337968f28c620fc2c7804f1af130a6346836518520dd46588cab1873198cadd4c2994da22ec3b98775257a36d2606cc0d1a1630346e68d8f18925ce438896ed117646dc13e9217196530366068d0d19ca34243ba8c0f86ce2e82606cc0d1b960d94a0d8bcb196930369098c4d06ca30343ba8c46981b1c441b296ed117646dc95b877519613026604820118cd2ac65588d488eeb23143ba941a8e331c1ca1246c3811a26f446b418990d21c640c48d0b1b8a0b8c2b893711b1e30a46248d571b9236fc385975110ce21bc8db87790fd232cc1188324831321a438c81890d8633e467d86ed297222c44358c0d05c6303a606ccfb19f215c49b88c0c8d87362c2b882e326e230a42b8937105c619741b2820d0d86506c458884b0d5617f46c446c39872366c3618ca2981b34149aa8c70831321a438c81891a0e0b8c2b893711a0a303468486ed2ea253c4a5c4c0d99ce30348e88c6c831321a438c8365041a49cc9b4867d0d361a8c3828189195e36ec62286c3854e5c24361418986ca19740c486ed0e8222c4454884b239e1aac2fe8cad256e310a0c4c65d06ca1cc46588d551b7a311c13e837103124ada612c65d0dda17f4a7785268417082c6124c0586ea301238cc7191b22363c6258cf4989b36341008c9a9897326c35fc7130d7d30fe770922297970d9445491cf17634adc625471997621c646e68bcb1a151c6638c8d0d0e32372c6e380db1ade1bb41b285271162212c410865d1ab21a0c5df8d370d5617d430193091b711c6638c86bf1a12341c37682991c2e4baa35fc2e106ca0dd4316c4e90c5a1afa5e5c2011b912efe9158bd6976332cc65a8c73195e0d9432e86812b7632c2434caa107772efc434939f10d2313c5df83bb174715e4abc43bb974621a46808da91b4e353c2d5867f1b560eec8048d6310ce1cd497b8bcb176234b413d91ae974749fc5df48699b5a316c5df8ba318ca36ac3768c4d17461d0c458886b1b0a369c6548d4f060621a41188c3e98cb15e44124c4d977e2e8c38d92b4974736a46d583bb1ac62e8c6d64857a6aa215c6954ba398ca36ac6268ba29b2b5a1c18b84de989b4edc6268da7179630fc2fe836705923792632cbbf174630de2d9871b137e2f769b989e9129d2e8e6cb8dad177e2e8c3518bdd1b5230dc680865d1b561bb43a088af18ca5a9c6c28da71c4632a2632c65d1b561bb43a088b11b2a1c6c4258d4f0d0616a46968c650d55365632e86ed0e8222c4435900897472e8c6808da91b561bb432e8d950e81365e6d583bb1ac536564548d0fa39e399c61f4c658bea180c9848da4989b1a1433f8c4c986f1cc439a8d0e977f2a846d78bbf189e31649db8c65186e2f2a64ec49f272d30de6c2943f0e221d5c45d8dad0ee650ba5dfcc59239231647738d951b2e2efc1b394c71152469c64e93b7186d32769238c9c9dcf36a46328ee6a02b0dfc8aa45a98cbe16a2375c3cf0dd540266c28da72ea2353a434c2d70606225411785f51e4621a22eac6d70ba9401e27488a89fd317f46f243018cba1bb41804fd18dda385cb884fcd86ca531a7e4c1e508c207a262ccdab18b236ba7dec17b0a9d396e0d88e5a9ccf4adc6544e359c6a399a0cfcfff2166067c8474fb9a4160b027c7d2d321553e3636d94a8847f08fca52474986ca19743a44ee78e223b9a7c0d275116a531a77ccfbd21413b0677c8ec09e4b00248554b5996b2459a77ccf8d1e4a06b477c4f4f898a459a487c90f03d5034602380d09deb3d4489480f71de93cbe07990b69e1f0a8c15290f081ab482c06a4eff9c3a0b7277ad12920ae3eec8a290b7221137468f1830e9b9f36ac6e78dd09dcf36b492b8ee18cba50b276ec4c50a8d391e8bc9065229644e460c909e9c5b1024a3c4e1184ce49da3c8c1bd0f211f8604887e0895f4184862909b22ea452418e84ae9bf3094c12e90f49bbb12e40778f9499431b443718ca11d61100620095511fad175636886e50dc617526ebcba70a462e7a6d1c089010212526ccc7cf15e935066a08d1f03923df26c0c26f1cc535e630d86190119086610c961a823b04748654d5f81260254775445388a61ae435a95cc9a83072c68f4d25812a072c7184d239a4603cc0778f0e9a473e0407b8edc9a3f3ee484981c720a933de84e9063039245da203c4071fad33ae07b80f31dcd30761be8c1c8e0333ac0df870099d7424c0e28f8699a70b5caf84ccd821a1aec6cc4ccba0ee3e540e590b88d0f1ad434344afa0c212bc7ae4cbfaa16123264bc31d12fd324e8bd81c320d131be4d39397006531a637786030d025c446bc88bf0656212ca66838e98cb36b462dc3671795298e5318bdd97ba2e8e1b3836517452f765ee83611a1d31666808c33840232a2559c16b20c1298e5598a631459221e34088869857147454d4c0198022a2a006c8c30019305e01a8a8e9803148c5424bf3820e2fca006d19d072a30042bf800d021a0e4c0b982710bce00f4957840302a62934269838322ce5b3c52b4c15a35a0c32600d19d001a15fc0f284610af52fceb06937928d929968cb906509c2463a3dfc15f0fe51a1e35c9696801b00348ce81df0afd00368ce87bf2cb215ec2bf81b90232499434384450726447c1ca972d07da2ee400647bfa33a) (ReplayFast.packedGroup 6 0x92cb9d96d5091d18fe31f8f409a9f353c1214c718d2631c49e049959e7241048989115225602cc4ca40af9b2602bc1478e311ee1364e76d8d251df9319e7ba8f0301de319a6c4cc1b1de9361660d91289a1f304c6874d4f91ae092a6a4d0652222452c89c8f2f1f8d344681081a11e15343e6d584e51152469c687940b1a2134b672c81a11c2933ee84d81a11eb933e6879819a99cf3fb418e831b2069337601d803921c5336e12d87f299af43e47ec9048999f403c0d88f5e99870e741f7955f07a932a629e8fe08fbf3e844978fa28adf15bc63546f38de6421231fc63f1e761f7c12e8d251c62024478b4ca39af24c22641c31d0e4a55fa305c60b1e6d31e645a88590b1a13966d5941b09c9306e6098c1b0b1931c638f973b2d1a185c69d4c6da34e5bc262dc29f1f31306e4268c5b11da469c3768c1a8a2705b40b0851298cf40f4497903e8a2714bc476904687cb1444289871f07c9319639d96b898b7213c4268773234e1d0c60dccd510be1e5c9238c1a98af0a8c3f14bcb9e8e2f2c84446f3a03a3e148408f2f20f913ee33c964289e313ec278445d82021172200c4010bc61bca293cc790a4e333a22ec45d181d130e2d984c2989b276415d4c419ca6397a61ac267241530a624e97552d41309e8809151054a3eba60fd511292d303e1fe8494981b457c270904e9813422c7fd81a51e9130160828cc2979706947fc4bb79fee421c0d28f429767311c6138c45186a12dc6204bb187fa57725c3c57b22d12ac638a8db08c57488431591ca8d6734cc3598bd294db359c06d8cac92df17f4a5c922526ad253614d8d0490c31bb46c9481b87fe206a42bcd2117da370c6338cd11fca37b228cc5191c3520fe6148d028be73034683456f9812306a1d4c68f0a950e8e889914d1f963cbc834438f907e2f5a13bcd0d176232d2075c5fd10ad0366434820b04ee15bc106965306d229349b98287050a00cc32a864f0c96190c172888b276e1cec25980d90e42253c5ee80eb074624ecb01847908ea188a06cd65307ba17cc2f7846b0db20364aef83a928de0e3c19d9260907f02dc69b45198e22146240dd28107d509de434820b04ee1fd62b893d48d9725341bf896e895b1bb4a5c4277841621a425693b71b9a363c6ab92d918920b944e5820d26e60da418c8277050e38741ca8bd519660cec976837f0d96289469a46cb816e1a345368e072cd912b61058869095a274c172820d26e60da49db8319050e3874526839517ae32d419d8a1525da0d9c0a986cb016e289469b46cb9e0a3d12256c86904160b941068369276e38741ca84ad0fea22ec3b986cb021a120c16e47f5a5d623146c646cb8d961fd2256cc27191a12b480a47f5a85e506c5e947c7a85e531c5e847c5a85e506ca038bb28d970d9c5e993ab175d12b66ab8367176d0d3634f82c08417082c5d18189869a34341a68cf510d20624105834d189e11bc3fc847b1a0e031c1068ba106de4a7425680b71e522f2c7a6882303463c6a256ccd719ba1f1c66d434d84162e8c1a643af9936358406d8d8c869b082c0c48869075e0d3462784a91b86206c657434d869a0ebc3e28d8c869b11bc1d7836f253a0d34254847b018e08342b78bcb0256208cbac8ee901921a04388900b095a1fd445f88bd0fb220c415486cb05922f4a411d669072512b66238c1f181e31021d7c7f9189635ba105c18910d212b41d7820b0ae22094683420b8d52039c105857126e234146728cf51a1256f467744b18fca0e5a105c5710df615546ea92f70db2082a1d7c4ad1a1a208c60284ad031221a467a8ce5107e33bc68384830936342466c86f10a3e4bac45e8831109212c439383ab075e17d498d8d02904712b468684ad10d20624602882319ea155c6778d090a3e315c9a18d02904706242568c0519ca33d434092eb117e218466c841119de3424b3f84231a0512b60c48869095a49cc31d93e6903f355437bc0db1919082e268820b0b4d12b60c48869180a30fc2568c4f181a370a256c20d27ce5db41b794cf253a1964b1082c7103e484c37b836104f612b4699820118d2320a37bcbcd0dee2e1c20883af1046180c5e9481f903e2ac25c3cbb304022e1a256c4ad2cdd312e6b58201192930fe6b7834d869a372a40fc5571ad62eec6939711103e48aa607c51f29c530361008cae980b21a43fc81888a331c1c3898ca2895b48e49154235895a34ca0c4c2351a1606244348ec50a310afe8598f4d0342423a13fc27f057d2f2eba38e5b07892e567b191670362404228cc2350a312c665f382311729233e6ed8df290bf4a443cb47cd8bce52a42e3c6d909ad14666e4885f1b9908d643481891d8a08d2180c6ed0e4d08d60c4823508f221a211ac2351b8e08d443481891a1a0c04bac8185196a0b841b2865d1b962f5c3768518860332d4180846f1a6d0c061b28bcb280d08d618082351a0d149e1bc8c04846b233c1b28234860321a40c4830119ea303c63d430186ca171c29386a50601171e1b28fcd115213a464d452786ca1c4429386ed19620dd461f45278e2208341b2856f0a4e5b3458c88b120161f34b7e964708de047c0cd8c811716171c8c0483f8e0e1c4467d43018cba17b43888301188d062643481891d5206244348c0d09fa20fc6868ce52d020d7c3ba8d08907f20fc4e9975718870cec19c89fa907f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x596424c42d59622080459940bd86d20dbc7da96bd017a0b5417c838706720cec29392de89871ce434a84c28a4f49fc2b0855f237615dc1dd857903c2525c5ff8f73048e3c942a48bb285ab0dbcb5e8fb5017a02d41b4839725be49fc2bc81e1292e0b5435182d31d150b5616a8e890a6d0ef618e92b885ab1ce47f640bdad7a3ed405a836906de2c1496f85610abe07840ef9497017a0be41c3833923760b541608c3505750b5676f8f2525be525c00287d511da2dcc1218ab50a9245fc4c882d5267e18a43018605128d0b562058624817b3ed41b792df03be5af42af856106d2001c1cb8dd11952127405e82d305aa275c73d83bd09ad02f67da836f160a4b7c0ef96bd0abe37446548561072e2b1c05e8369292e078400287d50372304c47691e903f635e41798cc923763b8c81d8e1706364cfc29386092a95374658296bd06de15842af83971c7202d42bd84151ba21a94733c4390cad374600391211d12153c6bc86e70866135a6bccd15189b043416e4b05ad7a0da41b78b0506720cec96f8bff9e821582582d2df2d7a0da41b780070ac2157c1cb82d905b63cc2313cf010ac1130e339842d0cad02d658280b48327001c7c640b58326194c1b4836f000e2ffc2618387016a4b7c17a91850dd2189c428c50b0bcd189e0f28fc91d0507ee0fd8ee0824b0b6c4de8d7908065bda05ac2c70c96194c32180070ac2157caf096b5024a525c0cd8c4d0e0a0c3c144802104320b5c73393090a3647f4a4685f507761c6c3ea858710a6214442588490c4e370c18080b51be9130e80784c2989b192c329864323f1130e0c9836f06d22ffc96f864b0ca6190c00385612bc20784b5a8125292e313414482bb209e15ec38f84c31ba1413e1cb833b08da11cc4d14cfb99f64312626c64b0ca6190c00395e103c2419ca4b871b051231341cb504d8a164ffa5ffcbff01d141268fe8e1897ff5af432586530c860da48fc419383262c16325865317e5232646c83968327195432586530c860da400381931f6a0bec17a93c911924124ae68e9f0eca380c38e80e920522c146038f16960b2c145ff84aea0933ed4807c2fb072d232632586530c8623227d5c643201d064e32a864b0ca6190c7da82fb032657341cb4193800e194c0c98fb505ea0dbc8c286e905f60da41af93c9032e380c38283971e2e3eac74f8c070a962daa814c4c52d49409e26684330ac935160b48d44a047009c0ab501b88c2028a7dac3691f69064e0c980e8895712ac8f2419386d2192c32186532bc2064c79cc1192d791fce7a8917521724514870917d22de03d40b58f390fe54066086845f128a32fa3e0c7c122953fb6a85842d0ac13eae7978fec9c7338e470a81ab1cd9049637081252e193cc62388481086615ec73d853d259d1f068739065219245e40ae87c09bf337e49084ccb999607140df8f889e0f1a545f94f01aba6160272bc45116b1316e988933513012b567098e6b0342395a0d2cf0b204206947e9454b961e2b5458686810a95301e603831d06363c0480c81a12045301e62d831f1e62429c0d0907a97ff2c2c2918b0097f7301c5fd852317fd35160af816d2051316e8138f070342406a62bcc5718b61f8a5b7cd450e1a1c4c5b74d4596161c1c5874af59a8a3eaa1d4cae5161e2c341d48ad495bf2bd45b78adf07522db2823cf2f0b01411623092fea08302a40ca503fae3e5b7281ec6310d7940d608482dc9fcf11c47f64ee9821647aa762d14b232e1c948cf4db7887210b463248c7a2124aec82b419f833e3ba47628fe68f873f5446387c30cd6152cadd8db695f32bdc5698af92dea2bd280ec403091d405621d848c902b10ec40a501182e25dba807c21b1a9d3c564d283b69a8b38c469280911e2913ce2798d449a9342c46a4500d8a165dba4d2c2ef0a92269477a5009823231521d9d527032e0eca7fdc00301cd3fe67b390cd0342428a797c4710ac10afe79782be9fdb15f4ae785809fcb24646a44fd98afa1c7424e975d259d3f5656b8ae315aa080456f4fcda89a15f22e3c6cd0b8d3ed60cb92de9ccf269c7334fa3923218fa7d0c1032d353a0638e8e811315037e30e80de8767137422283b31f3310ec2b04a299452399c30e4b5b96b61c946e14e359942157c71a4f85832e157c48c84291b31251e4a387e29eef117c5f94f759b32231c1bf837915f52dae6e18caf16d6080458e4f719eee06440194f4984aa4392261d4970576130c4ec4f41890e120473d4f3b81e64752261c71f09851e1608087849e73096413090ea9e6f0c8c87e4f2f9e5e5cfc83b4f2f834606bc78d4f17a15a421c0d08f42817b02f48564f05992e470437e4f03abd23b9a673cce71fda413418f90fe9dd34bbc0d390769dcf0f1494a8f2903623f9a770cddd1e513b6e24e83fd0806143c36686369c2f09cc4d68625133e385a762c1a31fb5399e1e186ff09ad397e84d8f5d034a403272dd42b097531e6808909f034e459a0dbc20d2b9207c41c8835f036e1ed463c4e2397a60b246234e1b9bde1262696cd2d1cd9385e24e853b23e61b34a3e8637077a15825f2cb93174e2dfc1538be49c0f414c7da9143220a3cbc8924df380aa0ff469d4deda2fa43843f9916e9bb7152489490f5054a3ea24ebcca90a7639ea17ec2fd13ad37568bc90651c3e452a6d8d4a70d5d36962a483b69b37) (ReplayFast.packedGroup 6 0x1c7c28e731fb102f611380a9071202bc1c5836906de07c41af8007044206e40ea81d90aea0824723855f184608f409582f5060a133409c81b723da540c9ff80ad017a0aec6c440bd8e0a391c2b091bb045e0a3c817867d017a1634429884f109a212c3b991a70eae0b9c44e94c719121aaa173cdc3283637d205ecdcf01790a3e2b084b50bc908f62b0800708664b42110c0a9015e001c19b80a9274202bc1c5823d04420a3c99686a50b010a3e15d8053000e1c7c1a682410506278c78f86e905d20f7a11ec0a92742089c1b78389015e0e2c1b4835f044208f473482f502ee0a3c0cb82ef134a2dbc93783a8851f0924121802d2b6d08f69d08007047a37e46a4819705de3c545b78fd516d6131ca15843f15be0b2496787ce847b517c8398242844302a41c480af07160da40038e6f23fa000c27b90fb02060bcc0cb8220844f02bcae7835f01520dbc1b4838b071202bc147857505ce08f411383bd03b207540dc81f10a49089e1de820903b207540f8824923c65c541258b0701160934014802d044e3de4247958b2936108425483b31c8e343c6c28c1b0a2613346758dec847b08241038c712e761c7c349968d0d86023402b8673047a366a173c36f015e0da414780a903b207540dc8389071607c41af800723fa13d427b840905ce10c41de824b0a4b391c272cdef1b1110c6104820718e21a4c7eb85ea866f05c4806428f81520dbc1b4838b071216043548471032e411c085942b12e237dc7d140af815202bc0b2c1db249a406a057c0a902ca0e241c5836906de07c41af8431037207540ec83bb0af238b41478305015e49fca3b8f7307661634427877309ca370ca638856815f49fc1de86950d5204ac4448bf31c8e157c2b084cd095246ec21084c310e212046298fab0c420934057858d1dea213c3b984e5066e2f1ca178da089cb1dcc291941b1b1d0cde7bc85210a4a0cdc623860b0a963b94272454b98ae1f7c15290ec866f3de419b87ef24ba348c88c8c6701ee364a272c0b317c902be2c48853109e21ac3b987b10366381c0578bcd257a2e045f68bc91632173c5f343bd80ae163a147c007051e49fca3b8f73240e391c6f783b3176e115c6d283bd17f50a3e3548695256a06e45f9828f0abe18fa147c6d9051e51f2218c0a902ca0e241c5836906de10c4257c17725e910c69d08f73119649fc00397012852481c36c8f8509aa0a3e26b84330ac10596054816503b615fa0b2c57b01520dbc1c5857f08620c141c4816509ca12bc2af8139099a37bc054838b06de0da41af8609051e07c4774845f0a95182630488bb200918261af87730f8e2f52147cf5121c20a3c89440af932a02bc57a44e583b2391a218c0a90afe05941c5836906de0d7c21884e52aee37bc2b0855f0af6115c0f88ee90866117ca1e854ba05e306a272c1650afe10c41b784af9e5e15ea218c0a903b20e241dbc38b1c8d0ece84d906122ea452460c913484430bbc5db8457076e3f544c792a5015f3064057416581520da40ea819682935284a3d948e81bf425c85c81a11ea102d62858503129d02a605480b51d9e37bc69640bd89ca22c44358daf0ebe369a05ac609015202f418282f505f602d41b78007072e18a48c286e901be56240a495c90af21d842af87f310a204e40f2895f044226a47334149800e46143749029072e3fb40a494a7087e0794a90816f0a161f320a4d58903720e5c78b885103ca35144af8221180e3b8c19887eb0f4205942bd84dd029234448184165a59a119c2af81390771037e00380bd05ea0dbc31491850dd240a430480a905f602d49e480df24fe262c3b093a50862195c33986770c3a3fe49558f1716b612ba06fc0bd2792001c17a862920520dbc8c282fb072e18240548305016a0da41af86272556037c218867d0f8657f42bf86a50765037e95580070dd21c1478b857f09ba47b478f8b6b02ca152c3e18c072bfa46ec4af844501bd18a605e80a90c721f04ae4862901d11fce33982d70d2a179c5f747c18c7202a405e82f501d2529c0f29521209a3ddc2bd4639817a0bec054836f279218e493f87c101d2529c70191792192427c8a590651f8e4b0c18e80f1161a2c246578b0b2a521f56376896e8f8302a431c8f0701d118e631c80e88bcb10b421c865708be179231ccf770b0118a6a5392a28c1302a41b786092cc21062304d00f017912e6230848c815302f417a82fb016a0da41b78bf90c7212e43148119033602a4a4b96590af21ce400383970c124614374876108725c32304d27f0e720464304810d203251dc12394688c5302f408c83690c7212e40cd80a9016a15e417d8739197e0e5a302ccd722f112e631c80bd06d22fe418282f505f602d41b7835f0c0a4c441cb84b91d9e157ca2584cd1266314c0028e151d3a3b2476c8ddd151d149e16c896289730e5c98881df0232001c25c855f20524d7426694971fda00142548397058e108421c89330cae1fcc33e845f28ee482c2938625a5720c7479b4527995e02fc65944b9872e4c4408c8609033602a4003904920325c3433b9613000a432425c85268c1319cc35a970c8c0b18e40ef81b9017a0da45fc830505f60dbcb21856122f23d8c8a5906521923f1c87387c10166057418e95450fd61e84a438dd5088a13742bd45279ec6452c8cb8c17233d02f605e8def017a)) (q (ReplayFast.packedGroup 6 0x1684a51947912d258741168eaf06ba23540318310847b02f40398071003e01dc2da82e7057a08f4a91854f0aa2156406084ef0aea16b211ec0bd0b6a0b9c038801f01820a3c11e42bd817a16d415e82e6844f02f471f822700aa014c02885b31d8e392c6a892151d710b9e113805500a21b5c37185b10b6625a494f87cb136a26bc4d885f91da10af615e80bd003e547414742bd817a16c42d988e911ce2384471823d0dda4dfc38485f90a3653e2147c5b5017a01cc038807500ee193c3728063051e0d5473d423d9c7e089c02a80510b6216cc46d88e711c2238c2fc8e4882531d3430e40bd9da602f411e86e5158a0af417f823d025237bc27a424f821a093a15ec0bd047a1b942d885b70a2508f605e85b500c604a411e83871c5e30b475883ab0b6247c46a18ab8849f10244fb423d8a4a02f2094cbe9017b04a42da863d0da202f42c491b482cb05dc081942b234a565a05ec1290b6a16c42d986d10c3a1d342db85b1065e16cc30e86d70c9e1b940318def017a093c95a835d02ca20ba094c23d057a04a41738390847b0af42d885b30c3a08f41c842bd8b6a018c2638129086216d41af817703e21b5c322864f0dca16c42d9861d049e0d7411e8765191e042c97a82bd12d606e40ed84e48b9f34145188363158510c62e7812908620e64173c2ff1bde0b9a218c5b10b66187411e839882cb31dc3c44129886217540bf85b50dae1b8c204947902ca4bd473e8815025117561ca85cf817a16d42c4c063098f191431e86bd136510c621885b50c7a1b448da84c688633284322863d08621af42c444318b6a018c6f78c2104de328421845b58b2a3b4a2c4ceb1075633b45e085b10b6635c42c4458f83ae4f222c4c5b10b6635ca2a5c0892531149661686e5070e0c3a094c6d70dba076c0ec81288a27586c18844f59d6216c47508ed71c263a3c73b42e79d620eac2d882e6898f32842af44319d620eac6768c77144d106666a885f251d0a3e7298c411bfe06a472741f98b0a15ac10541b780ee01c424b4105836e011408281df00c64abc21d8063008a04140ef8419255d06de022810503be018c15f4105808a018c00381050e764f2446c8952820b018c02293c9020a067c08f8c54820b065c9e4887e808b01140db86950e720a3c08280c70ce6596a0dbc1f9036e4b8c0224419800e1d342b043df804201cc09e43a986ce2b4a0fdc105180a031a0fcc063000e1d340fd855f03f10b5659882d515f90cde03192ae83f701140fc81fb0e6e3e620fdc28f03f20114082966126f2574cafe41f980c64abc0dbc0452be60a3a0a6c5470019012e0cb94512401011603182bf029a018c022839305fe05e414782d724fe2834ae780070e9a09d4b34804b095206dc2b0944b099a10847f383bb2bbe222429381fb066e0ea40fc933d218642a42e989b083f307e40d78f551e6a40947ab43a9a19a06bc7b3404580c6011415f427583c2334a022c28f05ae053403180070e9a1ad4aef95fb07260bfc0bc966928c612a40db8561204e108423885270af60114488827503f60cdc490963f06ce1b2c4ff4337a166437c8b5915903f2336a17ec36106ce2c82179c1a3035e3c62147c063072909d66d589dd13be275417e895c836f018c5dc414d9dce018e0a681b700c502a60b892f480c705340548eb10c8a193c2d885b30b6e018c13a861d051e0bec182817705e6040c73481db07160b04a1595971b0e092c21084a91d22392c5e08e9b0f7e39da179c0a9029a0a3c18282750b6216cc30e8eb107560e2c173cd4318ee2f32147c0a90b6216cc13a861d029a1b942db8389061e30b4860822d1cf24e840dc8e4b1d3638dc8ee8eaa84eb0534054824f051e0e2413a8e690372076c1c58c631bde3a643798e451d4e3064746428f86de02a4327814d049e09d40bb838b0dae0bec372835d03e219141af92b518c60af497a81b903b6362213ac38b0c8a1b9431e8389061e379c35e424f8c8a18f40ea838b249a4e8481e423d8c8a18f413a86bc844f01dc03a8630829b05341b480a91d9a37bc56a822183be065a0a6c0a90b6216cc0a6861d1d6200ec0318221070e30b46c1824f1c9639ac5e08e9b1d5601240ae83f71de1088605485b10b6605341b785b706be0884a3b85b5045a091c36b86450eca16c42d9861d1d620eac4178bc11a8635444678d5b0eea3762110c14d0152088422c8461088a018c758803b0372392c7358bc11d263ae47158ecd02ba097ca388def0f2655ec709422188c205341b780a90dae191432785b30b6e0d7c160824b0eca191432782c10b6620bc167898117c62be20a6c36f01521b7411e828f044201440ef81e3029a13e44e38e352a4237bc2ea4221847a0a3c2ba80a9044e1b941108c2d05b60b641878eb1075637ec2d6840902f6548c68d9204851f02a436b92b50b020da40cb836f08e2583420c423d81521b5c95a857b0152089c36b92b506d20dbc3728221185a0b5c1878be908e238648f8856111da3a9a113c27513d9088605486450c7a1af405ec275072d02a605480af07160e2405e8e591d5a3a5474e8c191c9a06de085897082cb042c4b8857508b239bc28a40bd83aa266a057c0a902ca02a4057838b06d20dbc00380bd0aee1c7493f9305274209248088f85036e0bd49ff41b7a4fe4c142bb93a104920da42b9838b06de) (q (ReplayFast.packedGroup 6 0x284206acc43112e120c2ca80d5032e4c946c68b531962050428940d58b2a11e4241838f01aa0e641af83970fe60b5c5a985f30cd90e6606a873b07321a1c15f427786d2279424540d5a46a0e5c20f86b50d7227141c940cd819a154c23780d5154e2ab453d8aa90b661c1c63688a881ab165406a80cd0aa610cc23f848508de1ab423d863d1162212c2d885190d9609dc32e97610bea180c9ef883e8b631ab423d863d1152469c35685d50b62223a2eac8e3276e217c97f88f088f7371c6ac8dcb0cba1a0ca5c88b110961aac2fa860310ad03362b180cd01aa29bc5538aad155228bc5528a4904021cb453040cd819a158a1d5c5110f0a07b2066c3ab019a34c46e1827711c2193a066c47b0756165406a849d0baa06e447086cb0fbe08040668c808bab11ec1d5859501aa14ac5a98b03164e182410086d68a570cb42ea85ff2792139462f92de88f7035453884450b2a12741d5847b10aa127426e86cb0a56080431c8c8087570eac2b145d58baa4a64478452588ea236cb7e814b22190eae06a8d371b8e372c3768a2f261637044588a7110422efc6ac40d58b2a161406a855308de0eac5538a91150e2ab453d865d0dea53a21d5c0d9075635bc6c893031b9503564ea852501a9275655685258b0a0364292862716a114962c280d90b2a1494af4922911e202840ca811903b9149629285fe8bab0404989438f9b222d5c65a81410a2657a4914838f1e11144e28985d502a216d24e3c369072902f605e8db6816b02f405a41fb817a07ea261c0bd098502be05e80ae808b02f40224193817a064a082c0bd0209271605e8c6489e302f427847cd817a1f324dac0bd17b926ce05e8cbe88a702f422942f7817a0bda343c0bd0d0d26c605e8bf2935f02f4b8345d9817a17624d2c0bd2d691ff605e87fc933302f48fb40a5817a02924cac0bd2e19236605e88d888d302f42344975817a25d2051c0bd014512f605e84bc931702f4af0496f817a494215cc0bd057125a605e960092cf02f4ab342af817a0aba093c0bd024d046e05e811a92cb02f4ab5495d817a542a282c0bd0a09253e05e93fe824702f40914929817a24a24a3c0bd2955250e05e946c922302f48f648e9817a47f232bc0bd0cad1ba605e86e891cf428486581dd26264f2481548e18b0a036424e88e091c754843458339007923861728369276e122c1ca911f1dfd23560a5813b06763f82304c5630b2a1cb41b486092bd248d477393c92b8a1442245c0bd0912122c4a78c4311a911ee05e847b08ea253c46a88db86720cec7a948d586d21a2c1cc94c902762bca467ca491193036c55447bd9a161ef46e448a5875e33d244ed3f524da3344b888de88f7f1efc3ba488f96a61c0c59b485f8a322d4c5a88465276e17ca42ac2771b8520c630983be8a33222c0038369040648040c78c1f0322146231ed4b927a516c62d882770d9516c632e863c87ab0e741ea45198f8e278c4a4864325ca471454943ab8d5a14645a88b53166e2d042d894b90a3e22bc418884912ce2294a7383ab0bea4f7c5a645198a32370c6b488551b151466356851890af4f7c6dc48538c9a2aa2417ca43040229d206ac0d5154e200c45d9256902b1c1c3898a5290071dcc55493ab14dd1fce2d685ff02ae0554013808101c91fbe5a08b03169e2d4431f8b528d97370c3658cb08fbf14ac66c94eb0dad1b262c2856b01b11a2e1b489528c7332c464d8a2f0c710b9e55486ed14c228ac0968a4885571a2c1e782ab028208c436482e68f9f0d9c1b28b988f630d9c3d847cb955a2aa43768a7b118a22ec3b9930b14dd1f1ea888f708f8719a43e0c38113311efe1b38adc8f630d9456b466d8eea266456c866d16491e4605e83272cc2232470147619a420d845f646318c622d4a3afc3670e030d945d046f386ce34e2372d22913011b8e1b38ae28dbb26f41cb45f396060dfc57742778be6371a066c2990dda52e445491cf234e22c4425882b10421b5c1b2922b145e2f3c06682772016119214cc2991ab11b5e37694b91162212c415882118e634342958ce500260334608452b8dda52e445491a7115e31cc686852b1d491b2e68486cb06ca401a368c88b06d2064467c46cba98e1b1e1b38365174d193e6e186ed261622a48d393fb16a119166f58a488c7f1bb4a5c88af10921cc433f85fd1b2a25922f5c7090bd518f634086c71bd631ca31ccc8d29d632b2318cd5d162d18a648e8cb48a4b0544292462796a63f445ab4621935a031a305c0bd129d1826a7282be894f02f407f84a68bd719fcb89452b8a562abc68245e58eaa3ff2062c0c72cc2020c06245d58a2607022dbc0bd0c3a59ec38d811a8b6b407c78481a1205916cea5c86f50dda2a2a06ac7072601031619380c5018e0aec01480d48b631c1c3888b468b5b16b4380907503963e422d6c7012169149696f83270a4916261bd8a688a270c9c2898b5e8a4b380c289c1552d06055a27ad1e91a9d13be0c28d40804b00ac012432f81160cba276d727128513962048eda898f06843c84431815a3772212c1b9183908f6044823c86bb167c717427f8d3e09fa066c29d084900c607880cc804b0094018432f80ea3882173c71509d90af620489f0851f2714957423d8116223a113c66b100502f676686d70dc6193c37285b10b6e02f403b8075004201c4039823d044e) (ReplayFast.packedGroup 6 0x1d8e5b180db16711d860738b2e8e2b3e7c18f8f7e8e230d941b18a008de73a245f046eb8a8a150c4de46dd82464a9a36bc01d0b4d16d613285b48d9f050480b42778b2e164c13b42958cd64c8c3e882948d97014496b46c78246055a336c49d0df63a02327c57710d118f6ae488688c7347645e646098cfe3fa22f9c68b0b93046402545b780c60002153d27f154a292451585b7189e172451e8371054e1f4c55342a786e209ec6e182c9054e1f5c1af91d9157117262db88c90b922a1c97b8a6e8b934c142db827b1522313c2db8aa7189e1cd498285c915421084073848d17462aa4508852306e645d22e4d305189e25b45488aa7104e29ea0c3c597030d16de9cf8a608b63476c98786cd0b2a5b7212bc2d72e964c3c2e483bc84670c740af8e75054a1fac3d08787046625fa009c6e7097e0c32000c001189e004c2db8608802716c40008c4f03aa4ef44c2891b06ce1822000c5b12856076c0ea85ab0d52004c1c68001189e15848a8911d21123ebc5e58d2505fe095c86d40018b62004c1c6942b03b607540dc85f3035206c484190971f123f6c00082ff20f117ce0ea8f1b071a076c0dc81a71dd63d4479f8efb00020bfc79640138be616c4a1581d5277a0764627860907220b5c0098f430352421a009c6290026426c0d48f5c802716ac53185230e4618e43e7836506ce2dd45c28b9f002615dc37946398c723c6c7a88f0b06860c7463e46398352158484f46298d8e1d82304cc4f0b5646e22f9c5b1041216ac2f9808b1bfa15d424745f38b6217562048d3a8b6f0d941b0892a8b6b517c71945b1820a16ae2b881f927d61b22295c38d1301149637d94d4886b1b3c36f84d4885710d421586568a3314fc2a089bc8a271bb4a7d44fd9aea343227dc5930039047608e90a08917167c00e4485a4322ac2212c5ff16a10eae5658e85084a2c8a196c36315c50b0e2f28f74846b35a4683875b1b85033640f8ce4803b007406681890ae220942aa8557046a2924543832d1552036c53042358ae2161416195c90415062600e8189046a2ab452493eb0755062600e8189155a29248e483ab94c20e661008aa886db312c677432d85c615c4ae4933b2af2063c1e3832d02a607b2179c82f14b10b0e1b69314846b00746278189819a121400e85570aaa07e42c281892c1a0dbc11a887f2a42079c6188510846b4a741b7858503124f9c0fc94971cba08d4b10852507562f84a9083fd23fe0c4211ac3992cd23384a2c40cd803a03342458c4f030f061c5308555119e2a1a0c3c5570aaa061c66c82351a4d061e0c38555111d061e2aa85570586065c1798197030e1cdc003836f253a13f427d80db195e2e2c2898caa89f7061c6e18bd3196202dc3bd84fb188d0bce0c38d6b1ad21cdc003836f253a2eec6b284fd0a250b0e0cb8d091a0e1cdc003836f253a2e8468184fd016e180c1618c911e960bcc793451386c2180c84644fd8b6e26b495644fb800e1cdc987836f07261e4446c8f0d1e26070c77e448b803a4e7c066c01d189e0332242d1c900390e660cf84fb1dcd033600e85570aaa47240668197073111ee1b08bd287330dbcb0682be85133c0c0cf40cd955a29bc5548a11154e2984543837b258e4a74551401d8b2a033441280cd003a0e64171859526e21614ae491a9041611ec08095e32d8a009c144815288f716141058595121e07b4144c089010e0cb40b986230aa60e4c242835f264a294c5338a3f06e20a221e3c0a12bc50076066827708f613f400e848a85132b345298a67113e2a2a00ec5950ec61b64366848308f21a5492a848926e21ce498792ff003a2d7c9e48157004e00b4017882d0ac6135c1e3866f0512195a00eca1b142e281c5078a0b1412281450187310b561a2413e86690822229c00e448b84ee03342ca930f26e22aa42458a3c89fb11ec2ca93310199122e5528aa714924744555447b88f6065a242ca9b148e2a1406d8a5e88f7033413b85950ed20f243179229089b23c4508441f981a456a1c7cb2116da2cf406d8b0c85ab2bec682863f163d09de16a82770b2a03344128595261e4bfc9b88399032e2d545af93c9071e10ec96f438f8ac60cb45af93c9071e05543668c28873316549ea438fa79205540a784e524cd0b5613b8595019a20942ca930f25fe4dc431782d5032e16b43f742d5a6e24cc491488f10fdd09de2ca9579019b03345558277019a161406c82d50aa611bc241851909f90b562b18277019a238427e4277819a2aac06682770b2a11bc242843b16aa432c7b281a111cd09de2b1838f05aa09dc066859516aa34d46ab84110732372438384fd19660e0422680c90196136c62443998a562d521c7c2d504ee033423c856314e22d546e48d351b8a36fc32f85fd2ec222048d3889c85ab033413b8d8f16aa1654659814107020b54289855308760704a9085b485ab0504914905484ef03346e640d58e2a1baa066c0cd091209dc06a84831886158c46a86dc84ef033424184790f96035406684830ac611e42ca838f0732107c13b8ef9219642849e481a30bfe1dd416a4277871e09da20fcb5304ee34241bd818721250e662418dcb1a6e2d5c376866904ee34341b287411152473c314438f893a122c0cb40d5819a120c23c858501aa03645488aad14f61c44346880324b5035624180d514de2ab45548a490f86)))) (q (q (ReplayFast.packedGroup 6 0x6ea5382be8013006c85588032086021c0049083039244a2004c01b215600240cb8131276e252a098c01b2156200c82180871f5207348944087803642ac0048595010e12bc7f84087803642ac2ca8009010e44d440190430262448c0c68f3f0362284c7fa8523143106360988009003642ac2ca8fa1072104c600d90ab1006410c088812b010e44d41c4911b225249bc6418c97227a1ea43d187f10f3620a486a81310102063422080c1095237840159464831b002400d90ab0b2a0e24401926f2086044488d9129192e1ea43f8882921aa493474a8f3f031a3ea430d80a2831b006c85588032086044488d9129192e1e9c3ca809101de1e144ab90f5053a517a098c009003608cc8554087803642ac00485951ce501960989270808f13742a3401b803606fc0048a10803744ec2ca80471e7e06bc00d4047a276165402390830346006a023c0090b2a11447f881ad0037018c891400980123ea441680091f52005485580651e7e03d40439297003644d4023904302ba06e42ca8115034218cc2108df12266026611b9556810f00247d480870132547489c40878f76005485580091f523cfc07a808703c23e3a043c0152156011c821815d037207f2032c0090f9d006e00a90ab008e410c0048fa9010e06e400b817b03023fc488d912900361e843dc8bad0fad011e004882f1f5100260329083008e0054855913928963fc400480f10372063426e913b08c640e4821418d808e0194841818d1bc6410a0c6c0470b2a151c0329083008e0054855913928963fc4088800901e206e425481431ded011e00a8395008e137403290832276077c8218015215644d40b5800901e206e40fe85bb0f7249bc3d082fb10fa3fc2023c0652106005485591392bd23cfc048913502d600240dc8aeb227644a400480c9010e1654222857b1ee628f493f82a5049243d2004c0652106002482181df227500260329083002a44e4004911b2bd2215a004c0152156057489c8065210603c4023818d0012512c89a95e91e7e06bc891830521aa263c9c4946b2a6a0fc48979533226500260329083002a42ac89c95e900110636195813f24dd04be26e889280cb04bc0c280c9002a3a540f581e500ca063211cc2f50dd10196428811700c9063600a839682871e6c3dd9270825f00548558ff1030a3bbc07881b924e23fc400a81851dde044c04a81b90f721eb40c6406585e25c5c28180070dd100560dc8803208644ec0ed81d5210644a400a812f21ea019489a817f09ba1654702406586463ea415284dd02c213843c391330f521e9c3e487951dda019411c85d1111104be097913500a6021c2ea412f802a200c82184e12266021c1fe80531a7500560dc8803208644ec0ea9083022a04bc89a80430f4e205c0ed8fa9012a0124043814307da102c20183fd225e44cc01d839d07aa00542e892c1042a091a0a1d13b021644a40ed8fa9010e081c69d8f6d21ea0aec1528940825f200c821913b2252076c7d4808702fe10240858f6d011a43d415d82a51c75021e42f832b072e021c44f9082810f021c24b843b2271021e24b8421030a217c0dc8f3f010e42ac7c781692bda18ca043c8971e7e125c42f824d03723ea404390ab1006410c0af8115025e20643d388a6825f04bc8978433227104be0a187de810f3ea40028f3f092e1084097885f049a021c041859502d2131c45b8445181e19cc46b8313225e0fdc1fa913d226a24dc89d4497825e020c0458595091e116489d412f903e44e44649083006a217c899812f2156200c82181150f021e9c0af889d0106022c2ca849701de123c7d4861b88c244ea24bc04d049a020c045859521ca497489e83f107de44d48978e7f0c36125a3c0c803208606e4453412f8372022c0418087049a217c899889d1192420c4678f3f227204bc7d485952bae44ea097c0f5006a05a40268595091e1114a1c87930f0225f41f79135025e44ba467c89d0106031a464d13911922274899808328a6233c44f90aa919f410c42f832b0372165493788cf09ba138489a944b1ce23fc40048cf0919f217c821815f06560934894926f1f06387a464c80310be0cac95490aa913b227489c48a7992e44a244ec85f113a42ac401904302be10ec79f8035084244cc0dc8433225e227c8418115114e03bc44b8fa8914f0fbc026824d0b2a24bc92e84a90f4e555c0a2913509ba39c244fc1d52275227621d8f3f006a1084899804d10be093404381b902d203d4219912f07de24bc45b84a9210651647f880091fbd225e0ed913a90bf0ce488d48579e7e42ac00481af05f6448a417c1e3227520b684181e183c244ea40fc81f1e7d209e23080a28467165497a4143810e165497a80870116042c7eb90f51006410c0dc8143022a420c0e98fa9046644a20a1c1b91006410c043808b02163f5c87a831f02be09347c18142900716540858802903f37bc89c480392e244ea3f9c40b1fad1fbe08f81d1271d165689c8595227507fe09881fe8237001c08d47eb8f1228e23efc3f7227906fe0df93268faf529c79f41bfa55206fc76147d188c2165420180a2837f047c84181bf22511f3ea538fa884ab094c12a914e8f971a7491f8657247a4bca3e1c211041e02323c8c0511c0504c63dd879b0261062e1a1818a8f0f04541918142838b071415180308f0b073419190d92ac9) (ReplayFast.packedGroup 6 0x4982046c0110b8101de0088bf680eb00444f140738022273a038c01113850156008887a80a300444de404f802226a2022c011134d00ce008803280470044046402180c6209200fc053239207e2008c01100e601c403a8077017e008c24a801f04261504a84841b1cf5007e0278011004606dc33c80bf00e201dc24a873711be008400f804508be15d40ca81ad07be032c2ec8e00808b013c0088023036e19e405f8903008a008400f96530d96241c00182dd0ea5008e05f804f0046014415e859f0d95014605f804f002201c402a805100ee16642b388ff262e1242011c0bf0b3a008a16ec195019502fe0228901009e004446f80bf299e06da05fc5852392082a027c0451202013c46f8053041a594a029c5710d91013e00889c11396237c16e8053009e0d9c48d405391be0d94027c2dd009e1974010801f033601c403b8011092a011446f95092b1215d40f888ab0f09013e008807100ee125416e841d008a237c0398053009e01d4485890d11ee197434083650bda02fc36288f2883b01145d1890085bb0da4008807100ee125420d88df05ba0a2220dc07300e20154027821326e6490c44542dd802201c402a804f00ea4dcc9db888b05ba57bc721839485130a245ac43ad8d063092065c8df003e54742ac8780808b11f43184015839a407a008c011008a00541d680cb0b36165c20d865b11f9106e00880450196165c02780512161032e06583ad008a179420e885b083624f220ec015075a011447e841baaee1ada065c3ad00e201cc00a85e50022106c027805100ea01dc4a889b7121a107423c899701963df40a08972883b106c02288df0bca2544008874b00a6013c2cb84290716309c1b3892c875b0114008859d00220114011c05500a21694288401580220834022401180e601c402282130042007c011801106d232f2008c07300e201141098053009e00441c682bb002a15244a040118e96237c2f2801106ce2482008c05100a6013c67389310022455415291028047237c0398071008a084c20d81d5083a0004238857b0bca008c02a83ad1116106c3a584db0b76256226dc05313121b4c30d9108883b018c46f4045883a237c00f8021008a06540829652883b011400f8021032a237c2d59652808b106c4e98045083a23d43a588df009e23bc1b394311152469c274924711ee136c479404591be014402781e70b56011220dc787104a26fc3a588df00e601c4028804500c6084c20d874512b225e42ddc8df00a20d942dd832b13751e1e41285711202209400f80210ae20654318478587762d2a3c0c3df25bd1d7634a86568e97313c4e54745904a237c028888b0ae2075402247158d0222b236ec15d15651b4e49a837f12a91ade02a80510a9b4664450919088cb394423242bd8b4e01c43fc854d0e963cf415e466d888a12522a6c07300ee16642a6465b80aa0144532408782be021a318c04f00a20bba2a6c9f30a99186e6828955046224d22f2c053009e5bfa161c2c30755175632d8c688a8301cc03885670aea084a23ec1b925911076027879088371a544df804f00ea0b5c99643fba5e21d1215bd47d2732134c28786ff07f509a66bf8b68843f150410f974d02ea4fe438f869d2d1a103491f8269011a11f42398017295e4d3420d841d0ae5087e9fc849d2c2a127436993f9056e11c435b930d043d0ade36f86d327f248fc34e967b1c7a105433b846b0cae0adc3e54541a7f248fc134871f0d3a5a342a08f528b7728346734595acde2234bb34573800e27e437445258ac21342265c365139a52f2263c27b06c63e041a24497a37e253a194c6772c9909f6170837104fa1a1443985fd26aa08c40c2832910de04fc3bc96cb03dd0f565158a4901d62a92189cb9d18550bd63ca8eec8527133421f84ca83c305a407c89e6835b14942ac8c4f035a0a9c2c08aa9154e2ab4b8888bf109629bca6985f50bfa4fe455241ad835a0bd40f08c58835b0bd439b80af0526313c292855903c20c4c1ea80c5035a125c27e8b1b1a1a0d841b98f11016e321a24bc38106f631ca0d6c1f303590f560f9836b035b06b4340875c835b07cc27e81ad20dd0dae2f283aa86270bd462781e110a90bd6223866c8527313c292855903c20a4c2b9848c852718c45ab4237a172449c84b404192ce0102119c6fb2db9079607e8df683c30b9437d836b284506fe4e289ae835706ac6278d9725ee06b692695dc83574e7c0cb836f057e365c97b960c82474e3ca14871d0245068e36e84ff274d06364348a128263073479d40c385d20c32059d1fb026500464848eeb016610c47ca80111f5a01447bf80c305f63dac4c0811103562f7a061c0511efe02cc7ca8eeb00a63e7c7d981af11a20c8c7dd40b39dd600447d6805301663dac17f82fb1f2e3ecc149838d00120aec2a48912816700447d6805307120e347d98009057606c42a488cc802300447b580511efe04c4029871524c6057c7cf82531f050046059813100a6014438a8f7f02be01547e08071003e0f7c06184a9031a10840d187a9101a051c00883b12b4a3efa0d1c05300a21c547cf82531efe057caa440b380a6014438a8f9f04a63dfc02a8fc1000a3bac01a83df031a4ebc46880b3122d06361f783f11f7e13247e1413180a23dfc02a8fc11f9613847e184dd00e601dc2a785931f8d021e129831f12b5)) (q (ReplayFast.packedGroup 6 0xfbc1d847458302153a38cc71901124c2433b86ff0786543c23886228e87376c51e4719878619dc98486ff2a1e11ce205847300451ba627f894e8d8f1aa4a3b41e1809a0fc40f045c384d601c22d1c43728550e962d1801c8743555ca4884e101b9086e1d095db0b8656542f1821b074a195a360c2710806043401e40bf84e602fa355c5a11cdd12e613284e8894f114c25c904508c210e425346898bea5a122f4c5f5135629cc9848a888aaf57240738556889317a455584490cb72aa4524820114c21bb475293b71de518868d68227237d11262248aac8c3f15842694449955229ec30f84110d06197c9d588b11056212c22486ab079a17d42fe829b1549187e55585e9854e1084354976d0b631234944818888cb0de4164846488bf07ec22f901487f719a43318a7926122af20c6ca9115521bb43a188a9239e0fec0c68a4b276a28b21fdc8b30eee22a48e788af10921bb438585230e560cac2d88a3d256e287c33583fa8b6346cc0cc45578ae208342ab85a68b53293433c41898b4606222c3c6031bc915e636393a7279251f2176c4a105da1ba220ac41512e915de6679164892745a480981b11ec90d262918bbc856f297c24b8a5c84af165c27d418782822902057c4210692342405782e3261e476c2bb927f0d9a0adc682864f0a4612343a6806314b6187c2498586815f0adc21080af24fe095a057c579015e061c98740af8af234241a484210b521ce498782a7015e49fc0cb91d90c3a17a22d4c2a7261e342439c80af23b216c42d445e989ba1a8c39c91ab018a061c0d580af0a4617a48b08f5b035242622f4cedd119621fa2bccd0908424d0c153927f018a40fc682861d0af216c62fc85fd1a2515e67b080b7174115de2bc930e856f0d246848d0b0aee33944308d0105c62c5c63981410b62147c0938a61261e49fc13b82b68b631bb4334870b2616144c45785f5107613ac1e683cf129916a693f8d048aef34242bb896d1a0115de1a485231a161bb49ac4349a60a33d215bcd0508420adc171857723b625b4366881b18e62c5c1a48ce485ab0b5458e457782a24e9c0ab8155107a1354269802f01124e6a15bd6a3093a14e438e856911460ada0d6c577032e06b226fc8bf2e2112de2b586c88627365c1898c0089471a146bb42578b62095a1a4c14120b90c9630584a3094a196a093c3250692049c6778c4b1ade2a1c25b80211ad112de64a836d1ada2eec3358325150e049c6778c4b1ade132c2d48c2e864b32545dd83251ade0db46b686ad096d0c961928d690d020db46b6812719de2eec3f38c94864b0c945dd836d1ada0d241af812719de3aa459b8c95276a49d445a86ad26450db61b78349824e0db46b68cef2c620d248b344b78cd6049c677827b06c64c8cb1988a9166e473c17192b7185d0db61b68325864a35ba1b6d6270693049c1b683492c5e2eec64a83491ad647646b286ef1ad2180c93f8d67096e533c69344b7824e33bc170873501d619fc3ed8c2f110a4c1426f8d608693157c09384b706920db61b68d6e869335b46b5812719de1bb41a48d691d52325459b812d17750d26376812719de52e445491cf0aae2cdc2f4801d0b2e2a1c9878349185d17a628d80e71392218c6b34557841a5724073801c896f155c6278d6b23b235946938a87024e33bc6b4860317760e9e1b080b722d618847a6432586da049e0938a8684fb18c46014127a392049c6b793b7185e32541bf8d6b1ada1ab438c88bb17761dcc3a341279ad6001c1b493b7185e222c9b991c9024e32545dd864b096a5cc46b68d6706ce08c487f837d166e49cc93f8547127e358c6b08d6704fa35b425b86ed0af20e9c6a38225079e4d646b28d27256a462c366947f286909f62f48d69064a09f225bc93f104a0e9e6b686ed1ac235a45d193411a8d0c96b518d61261e49fc2bc8d671a8e17f434483cf0d824d0213ecd6b1ad230bc1928d6304fa15e42bb8d471ac212dc6b283a723b109f69b88c951ace472413e8cee864b1a142b88c9526e21c346b3823126aa219c43791b70ef21fa48e4832519dd1cfe2b886c88bd33aa434a962f23560e9e0318a86824f0da49db82e5000e1cec38d91e7277a080c09383a68b53358c6b586ad0cba1cfc45987770b522cdcb51975b1ac116a632e86ad1ad61cfc458884b10561a8c2f4871d25f6351c34187d524f659e46b385f51aca535c2d48c95079a349c09684490cee33bc207896e8bd319743568d6b0e7e22bc424883b1ac6358449f870b00be27242fa8d67053632541e685e88dd70cf40dc837b10d9145e2b485168daf167c2cc919c8da70a9c556421f87c2087a1a2c2e106891b46873945f222115ce25382c4802300442b946cb80221baa27dc01109f51b2600886d68d8b00443e146c380221e9213bc01104ed1ade0088c428a33004428c418980220622245c01109150076008801c8cf300443e3424f8022093a32dc0110da1049600881248a4f004429346318022234a0a6c0110299186e0088ca28bdb004469d45e5802226d22ecc0110d851706008972c8b770044637400d802200322d2c01112c51526008913e8a8300447ee43b980220ee2274c0111305136e008892688fb00445c442038022080a20ec0111735106e0088a9287bf004451242dd802227ea15ec01113f106de00889ee819700444f440bf8022) (q (ReplayFast.packedGroup 6 0x459a097c019009a41440dc81c71bee03f47d940f58392455206ec59722cd026600c829322cd02464348b4a80bb03c47d9846101b900663a5805d22d2013482890b302ba3d3407a9167098a13348b1915907ea024484782bf022a06ec0978131003202648ae40198012222400c825f04a245ac2f191028033013400c9050826304bc02e9167098a458c266915907ea42cc7a680f5037a12a48b4804d20a20574024810d026213848ae845907fa18341f185c1091e45ac1cd91410842098490d4131825e024415f8a90825f3d34048908f2166013482881bb057e03d40ae812e812301748b384c5099a45648b184cf1e9a06f42549169009a4144859815d1d4604644928fb3062a02440f08131044245540e29123021a183402c915d07fa24448f58455091e19cc35a895d06a62652098c04d20a2057409841e1809a414422c95c103c104c60269051170e455460f927f1112457402c860d18c200240989102844342cc026916922ce249418a8fb30232017426284cd22b2458c26784bf1e9a03d401a81bd20a2012475184dd03c208848ae891105e2450408282e5091a2a3c11d819b087245acaed898a8443458c254804d20a20f3402c8f1f0816041430e83290919078622284592af6435c8ae41bda2d213ec8b3405da2d201740b1c25722cd0176411908f00ba058c8b190b3009a41448b38def1e9a02e426e8312817321143d192970c6610842ae405d82c6458c8b490b3009a414402480b92cd245040b9858509f62ee4afd9643062a10dc8ac803b07ea57cc02e800882e7001c0b7d16702d33e942af4163a2d23a8c25e916709ee164c2a34113a2d23a8c27b84bc821f03d43a98f4c81f703d407880dd1e9a3ecc237832681bb3a8c07c80f501e2448c7a68fb3064e03ec217843d055d0136026916881a34b8484740ad9bde4b82034c5a122cd013603481d911ba01a40ec804d015a3d3407780f71f66448c23082b50b3a3f342c0404d809a3d34056c06901a2459a026c06902e20764026915d2b6a00bca2a404d821e423c01a80ad2282458c0b680dd00d2076402683f1022649743ce93c92aaa3ffa089c0ad228201a40b8825d04c2448c0db916a821f1fbc03440ad80d2076475188d90daa02b406e811f044251441aa40dd80d207649e48fff211e31e497080d1820625aa056c0ad1f6601a40ec8a1122aa072c3f7908e815b01a407e896b22cd01a685980ad00d203448b183931066423c8aa8e97021e3a5c0b58fb3012a07148918271021a00f4018829d054a581488140d181a2078c46e40d188c6423c85980ad1f66025406e8fff02c603448aa81c5049e448a068d0b308c6423c7d981bd02ea02b40689154821f078c50840dd80d2179a068c095216645040b48031038a0a9489184b9220502268a08259022501a6859816f015a137427c850922c645740b5804d07e203747ff803702e603440878f4d0112459c0f0806900b5044e1fb90de8113458c1f8804d216605ac751858522ce022425381131f66108421995b122b25b043c5880907dd0226859916322ce45047ff816b1d460024044825d1c4e1f44afd879d2d82515c8474113a2823ffc01b9163199a04348b5883504c21dfca04880709525b041e591bd0b721aa4307410f82e6450406e8fff006e13e48b1850922ba0fc402690b302d613740b780ad021e161475a91671f6610ecaf4908f022606f48779123199a45ac41a95f902ce1e4cb609439088a45b2087cfff22c60fc485984dd22ce043c0f0c4a903c103460b980dd1ffe00dc859816f029603420f0c01d1b2d043ea239157021e044c0dc8427211d05ce75181e102e613e48b190b302d602b475181df03c615d42b5908f22aa3ecc8b38095087640540e28687224505ce0b980dd1ffe13e48b1850922ba0fc402690b302d613740b780ad0542077c0f1908f22aa3ecc6af8113038a448c36081b722b25b048b580b31caa181c0b342a1815a42cc99a908f142206f49998fb3004e56820fed167003a2a820f0c00711b10376281850b1d4642cc0b781e112ca03720f0cea300720bdc86f416f81ea03c47a68eb51f6503760b78117029e03468a084f922c614248ae83f1009a42cc0b580ad037243bc89181b724be09848b540ad815a4f240ef80b98e960afa056c19f1dce077c9b540899f6642cc8a0800901ba06e40de831522d2423c05691030542047caa69163006a3ecc002825d216605a407c929924620224040915d07e207843f180d10b0a1aa433640ad823e55348b190b300120244056803504ba03e494c923122ba25f40f0878b0b0a56c405c84210cea38f4bb190c081bb0244056800902d203e40fe80310f760a741509297220602e4a2f867480b30584270915922d60fcc01a80490eda448c28d87f700b22014407881101ba25842e885d30c021114881877900d9146e024916b22b213840b0876d2246146c1f980350bf620444208533106a181c3b880f5071a42ca2fdc76d22460fcc01a80dd12c217442e985f90bf6111488194090ef354dc0778fb28edb0fcc01a80f704be1df43b894090ffe20443fb85f901b91d4e07891672a3e3eca3a5cdef22cd0fde8a0825304c2440c896916a810f170c136826f04c600248a0916b22060fdc04380f708763d3233cd57b1f650ba6174830a831f063c33c474786721db418543ef873a) (ReplayFast.packedGroup 6 0x42c247842100921374290935b07c645641cd83b1101e1e7c09a404980b645741fe8069006e1614085848f0842019402c8fb3009a414400c8fff0222056c02491530266071c3ce908f0f1a56c406e4049806e161402d915d1dd2042c032804d20a200647ff811102b601240358061010e0754b4d914104ba098489186bb22d5016e0348059006e16140239163009a414400c8fff0222056c02483f109c245a4032808700fa042c02d91590112024c21081488127042c247848d00024932044c04722c6013482884e107e200647ff811102b6059ca4e80b30842181cb61916a80fb00647ff804d20a20c54144915280d300dc2c2806500b20134023916320a201a48ae84e1088a3ecc00c8fff00fa033c18a810b0222056c024808700b645644b0850d102501f6023916307e24574034c45922d1016602c916880b7100c0344059806e016c02c915c80d30934044817d004501660239163009a4144270858500323a8cafd810108c2423c03481db2892209c7a6840308165b0402c40698b0a011c00c8fff009a414485982890376459c8a996c10866407202dc0370b0a011c00c8fff009a4144233806900b601f485995fb02020ff42479167211e10cc0dd96c122a501f601b85851d46076c1fe882680b701a42338585008e458c026905100323ffc088815b09ba1474a9c915902661e74405810107fa56a4247839b084201f201bc04722c600640269051017200dc8b484e122ba016c04980191ffe569c71280d080d357ec030405b809a3ecc8288069003200dc05c84dd22d2016c3c2825718f20176adf8b9480b70064026831516b213ec3c240378172011c8b1804d20a200647ff811100d600dc02d91ef00ba3ecc034c1cd22a901760dc8019015a529c8b480fd172a165cb4d405b817201ac0239163009a414400c8fff0222459c02d853501da2e7202dc04d00b602b418a405ba2ce12a48b4859700b900de05c806b008e458c026905100323ffc0ad8037009203d402d884700d22e7207ac04722c6013482880191ffe056c04491592d8214c4421879b294101ae0239163009a414400c8fff0222056c03583f507f20fc48ac916b22ba0a24318914101ea051c3d487a30fe21e6c2208529066503d602690511d460c7c10d91028173459c05c8eb7154102e602381fc80d3058c8b44047809a414400c8fff02b6011c2c28069216603ec05c81ff008e01a400c8b5901db095c8b440b980d242cc02680b920a101a603480468173070c8aa40ad8032024ea5383c4810f00dc9c64065895205ca02ec00702d1011e204805d00c2013482880191ffe011c859817f0216084c0dc922e808f017484791671bde3d34030804d20a200647ff811102b606ec02384a90266442c3cc84210f1e024cbaf8560808f0174847804d20a2459c6f78f4d008e02e2030d08f00323ffc0568c7880bb102400c805d051205fc08580231f160ce41c8405d80ba137400c8fff009a414403080650216021c8ac9167086603b2043c0650216018402e84dd00323ffc0269051010e459c076c5651cde12a40dc9152810f017426e80650812042c0bf8023009a414400c8fff022200dc8b3808706720c2206ec0dd1e99019602e84dd009a414400c8fff0222056c03281450f421ee485980dd175a3d3206ed5e922cd024e2049237091a05647a684450cf1018602e84dd00c2102400c8fff009a41442a8817f1fea019602683152bf645a2030c40900323ffc026905109524bdcbaf915302b2577418a405d80320184716805d22d10186204947905110176859805d2bf6013418a804d20a200640328ffe80ab050c0994019803200ec049908e8077013482880f5009a414408a8019008600ecabb80190216010c0bb804d20a2458caab916922ba16741fe888908b23ba424786730bb100ee01d80ed22c500ee00c810b00763ecc06e91668077013482881150032025401d806101de03cc7a6912300aa168c8ac4055803205dc0db916b0f521fc43d1804d20a2044c881811b22ba0ff402a9141063e0cd208dc5d30741044e00c810b02ee013482880491d464a0c13283fd22ba0e741d0876f0ba2085412282b3055a250cb06403b812a013482881610f4e1e543d181150032042c0bb80491dda0a740899123036e45aca0f90df04d6008c20183fd22b2457401d839d07423d243b785d1220608541224113809a41440b087950032042c0bb8049152a440c3f9916b07f2097ca9a881922b245cc7a640ed808600648b385a11db903768b4809983b635f2049c0930b91010e02185c90032010c049c1d522d1010e8b4801901ba423c089915d0a0e046c280804d20a2045404991590132458c1fa816109ba00640bb8ea3025e001c17b80431222437c3d387ab05e220748a0853328d620d4076899f04e60e4208dc01902ee3a8c254811a822701348478099079a23fc08984a902dd044e0499159073a013482881150132458c1fa816109ba0064097804307421e8c3d387ab0ffe205c40e807d076a258429984210bf211148b5810b2d8502667a781128127006404984c9080a459c0bb85a10aa1024e8b4801901ba02647a6916309ba006409880931c86423a049c019009a41440bb81150126010c3d3879525ea00640bb81db1f66455407789572aca0a8c8819123021209942018f6c82630064097908f1d0e))))) (q (q (q (ReplayFast.packedGroup 6 0xdc1c681b10b6a0c341848953240e0acc37086db218208f48ec861313320f443144069809601a40ea917a80d3021c061838b006e0e348a2804b037200fc034909711ca1e643c7806520ae3fd426e80cf22f606e40ed8fbb012a02ea067c265071a49fc90340bb8af61114069829d0b69021e1c6804b00d7231c032c1d922f5012e1c6868b010e0b5c05d803f071604241c68213249a39bc0b880d1019e0194b3d920d24fe1a7c01b8ead228a45d4531899900d6148c5ce804b0bc2022415b40cf87164764b08406581a200fc926808705ae483493f80650c52033a068c109007e39bc04382d301760e2c1c680b31cc6476418680650db618a48ed80cf8112299a043c0bb07160e3406785b5010e01aa067c0bb071a451205dc38b02120e3406780d10176011c06e87ef271e009c09080e306ae43f48438fad06860a9460840dd871a0e2c06780d101763cdc82540bba3d2477ca88927f01760eaa068c38b008e0b4c14e80cf07160e34043830d12a6398c36d929d23b60344825832321fa0ac47d681cd26ca1ec48d640cf871a1a2c03280c3071a0e2c1868087063a033cadf8f0b036246b2068c37306ea0cb45b840cf871a0e2c03280cf05a6398c043831d01a20d0c81040d181a24a7459087b1140d03461c692b905620bba067c31d07160e342da80872571030e0619003071a0c6c7fb40c39fd6030c01f838b071a04240b8928304ca25c42da830d240e1b8436d86e703260f6c11e850e81930dc453540c3a0063f4c1c6834e817f0e2c3a6903481734764094406b80d6415a059d14522ea1c948be40ad8daa3822038d5bf0c6901a684b81a72005012e7a881b1200500fe025820f041a0e2c1c68071015a222c034820d009600fc161917a815b222c034838d07160834043803f0b6a012c10791a90c5e1d9c93f8825089e473436d830d027a00bc1f580ad1422028c68f40ad81661684177838f03ea02b420f40b3923236641c781f5184e02b61b282d480d30e341c5820d010e00fc2da804b000e095c3a78069015a222c05980b912320e3c3d88c268173095c01d40b3815a222c1c5838d041a021c01f804b041e0424059813d004e038c1778d98816702b4034838b04ae31e2056c0690716095c025820f28b257cc5ca4069871a0e2c10680870096083c0388068810f4f24061938e80e351644a9819680d30834025803f058e222c03480a3147a28440f885cb102a4fcc34782ef117e230406491d70fb21edc2b382a9039e061c5484069841a284401f91a9239a0bba025c59d041a01c41c6838b00d2021c09c803f00960834445917b014728f45088a3b06fa2902038c38d071601a40438139280a00fc106810900e2095c025888b006e45ec0518767104a1b6c77f40a387560dac18380bb06ca2bea038c38b00e201a48d18e1d0d8a00fc2448e8880e308341c58069280a001c08485430d5601c426d86cb0b8638742e682e5006e0164314897b00b5021e003830d0dce383c2d084d680d70c7c88440698212083c05f838b280a08341c68069099a132403586c51c3a0b949e4808707161b1470e8109041e4a0c1c691ad228a45d482b910922fa4aec3928a5280d7042410780bf071a01a426484cd0716501401f8e89078201aca64830b0bca4ad404391bf008e02261c189a113e9021e01b8ec50c5101ae1c59405007e083408482192c364dcc0148fcf2792038c1778a11010e00da034c38b071a3e2c73183c10d8900fe107807308fe01a41c5963705ae00fc0358037146627d4107807308ea1124179403f841e01cc01f854300d2001c16b82d3041a0e2c084838d0e7246a435191db261e49fc36c94c904ae107426891e3078219ec10c857280d7083c039803f00d20e2cb1b82d7041a0e34163806b0aa650ac02381970a86016403e8bb5011217d469f8881234e5c4431440898c520f440d4909b210e1c94851406b80d20e2cb1b806500fa0e2cb1b806905ae01643408629041e01cc01f8543041a0e3416391792296465c3918725244e081450e82fc807f0e2c023820f00e60e2c035847f00d258dc16b820d058e00fc5088a33014602b4534808914ed02b61b18a5714b202bc4fa8681269225dc45840a39442288c044c44912da27d41bd9178807f58dc106803f0c5e50a40cb803b1232021e3d8807b85fa2b8201fc47f00f60d841b38cdf016e00fa03dc07d0e02021a035c38d071601a4b1b82d7041a0b1c12b85a1261e01ac03280590c5201f445c87070d0201ec04382fd0cc228747b4408795c21bac5d4407d9a5e2eac1b28bf080d70e2c023820d1422095c98782d3071a0e2c107806100d258dc00382d700e60b1c5198b3f13ea01ac1df85f50c2634fc2e788830e1e1dcc7b485b30b1101ae2b1806985a6083c1c5838d23b2501403040658716011a030ce63027a00b4b0d82e880b72f341b083671a2d016602c836506c22faa02ccba506ce347202ac3c30cee543c1ef4049829e055425281211d0100eea53909f097603a47b181a900760bec2c783b6808f006401b810f216500de00c8ea3006e3ecc07780f31e9a448c8b4859d22ce07ec35a845e806f3a8c8b481db08c2167492680a2803345a402c80370b0a013482880191ffe04440ad8065008e42cc18a828900a9011e01b858500d2019402d915d07fa011c8b1804d20a200647ff811102b6) (ReplayFast.packedGroup 6 0x59662781650abe158409d852682d3313c7974167abe2247a0b2c0370915058e12b810482b74c241e186770886102ca41415986d2011a0a7ca5114fe2a6455b93512bce050455f89fd20b505260a48aab02c61b4a0a4c163155a1ce45548a2b0dda0524548849d0e3a053c45491cf02b21274305894f14c20b7c8d694d082b30d8c3058a60829f4c8c1b18496829305245538aa90dda058c5568a2b0cc205940a78a3d02ce2e8c2ab8a7b1542056ca6c8158829f28ac0a48aa71552058c556814f06c6298461b83d4829f0b2413c86ed052a161c0a7416794224edc173416582922a9c55486ed02c62ab451586850cfe1a0c51e8aa514f61c6c9ed856d1542056444d877326460d8c61b8a6082c705245538a2b15521a0497b8aab02c61bb434087070cc21d5ca7f88bf0cce212c5519309276e17d46958a3c82c72aac3aa8a2b14c23afc113414988e2051c0a4823315550586add8aa882932aa453d8161155a1a3451586210cd61ccc33981470e0e052454892eb2b7622fc45e835f06c6298439d93b72a2228f452484b3130e2a943498611154616fc0fb85f5081e17bc32b935b0bad0526556814914c21f9c5244149a76e1cb451e8a49154a1a442fc814882c3051c0b0848315410586ae78a91155229ec2c28523256a209493f86d9154a222411283cf1546462c984898d0c323ef20a3c5590aa62a840a38aab155a28ac55486ed27b222cc3bb81612eb6573c548416194561564555855315422aa437693d9115e2124458884b0cd6051c5568aa702b22a440ad92fb14f5056eb3c814924f5056602f85bd029317d49848aa2828f29245158149028e28f492388bb0ee64f643768aa8828f051c9db8a60829f088c8dd8aa28293156455541478ab22aac524814506c628aa0a2c37505c21c4c31641438dae169a09aca7708922b22099c0750a2904c643481aa825f3b8c12a90fc816710643cb4087810e02ca094c5690359016602c8a328247266c4d740419316010208dcba31605044e39c8122822314f446a410984ae157a07ac2570ac103b6041832e813303f404c40d1882e532a067c59f031102fe39d82ec80a7014c13b40ab8ae2193a049c6e103250216042823c80d3087ca75404b8b3e0e9201fc391072600de1c68093007e02fc003838b017600dc0258087088e113c8da830b03b618ec32180aa807f03440cb803f021237dc067838b0126505401b804b071a01a404340cf812600fc1c68109042605c46fb838b0096033c60a80ec8127024c05f40d1871a03440bb868a81db04248a290572212057c12983310fda1e6c7148df72005024e1c58037009603b4043838d0126042401f8df70716254a076c38d0716024c084803f1bee01a2049c207017e03441c5803700960b1c0498c4f27ce19640768c7306c22e4c5c887070e2903b663f8361172d0346003838b071a54449db82e51c3a0c2c81a81252c35024e04980bf80962922059ca4114aa0d8c50f40ab8716476413590c1058a02fa034cf8b00d1024e1c580370096021e04383651931021e5c2836718f901f679090a080d714ec24e840308da1492030cc1106ca15ba025c0b3021200fc025817704260e2c1c6806124fe57248ed85e701da5322030c38b006e012c0bb80b300e60b5c16980d101ea042401f808704260e340f8806b022208bc089806100b2298c03e862901261f74100857511821ddc7e889db0b15018674f80b305ae0b4c07a8109009605dc1c5838d0e6e476446193e702ca430403084cd097e1904a6489290155024e084821303b200dc003805900fa18a43ee8201117e21acb458d050126046c4188060823715ec08bc49d0a760f6c78f411381660e341c5803f0096021c08481770426034407a807300d60444158803703de54842f3853b022618a40db93248227012ca9085e7093a045c74f80b305ae03d4084817707160e3439b91d911864f9c0b284cd0c8202aa088c0c303b2043e8a6831b222501ae01b810902ee084c7569097035245e47a881fb056601aa059c0d1010e042401f804b02ee084c003838b071a16d405985ed017e40d401b80c30c52179cae4973b00fa08046088cc11a0902ce01f82d90166533c54640b3871a021c084803f009605dc109838b04e6022c2da80d1006e030c31485e72b9201f41008c1106fe02cca91917881a304241c591c9276e034407dc2e51dfd03d60258109007e05dc10981d503a20e34064d07122f5021e0258177007e0e2c084838d0192084c01b808701ea07440618e9f26e6037207ac087071600dc064888b01b903b68f180c281bb022453040d39c3a008a043c38d071600fc02580c9021205dc10980d32392313c8ec8737006e001c46193e7299e471c26684bf0c761904321942b027202ac061858f058a02fc043826b04e643847a8916f1d1e45f2055c265250643044af830b299202ac10e910700220f642a040d3a3b207440ea80c321820c2c8d6917a81a3012c0bb805105ae042401f821307160e34445951103a247a424085610c09032693f804b02ee00fc1c58109071a084cae485e701863e4c8f1830a818718944634069a3b2398a025c0c307160e3401b8069009618943f780c9034e41fc18d908681930e34034838b182902ee98a81d52829021e51e8ef30191012e1c6838b009601a40618c150212081c94182650716)) (q (ReplayFast.packedGroup 6 0x47c33840c781b6049a060d1c90182533c66c40c18182533c153836f008e0d845d740c19a6e4bdc61f408f816e0d84b068f44810b11ec684407fa39234245e98aa900eb0d841b7804680e329bc2248aa680c31a5c69940578d320292016c07f007e031c195807f008e572401c8037040e082403a800706720494038808f005a01340d782bb00ae4f9c0438d3d0c52080403089d924161c7c1ed8085014a04ca030c22f0482085c68286752c925b245e6402d808e01846ed82430492517c016821d022e04f4188408f80fe00e444586c30b5248040ea86d907ae1954965851080c357240308c1123b2313c1b0899116fa2dfc5c18b73127101c603a8339018e01fc02395c9006e0824038958b285600a4a67808f0576376c030408f82f6090a03ac0c700fe011c01b80092b92137401c8207041206e40d580c113460a3403a81d501ba562ca15808f02be43848198f9720f2062c15180f305ea1eba0afd0c105fe57d43098e1081bb0a449738f0b05fe3fd477d407580120a440d583d31dd64b9c7a882a3042e28f403a89d8818f01fc02380370012572401c82091ef6076c44583d31e5603041488f511e360d0c06e8a6a8183037451c40938ac2051c2af407f8126076c0ea820d00fe0e2401c8037037203042f6836f0012031c14e815f02de051c2b0416fa2f2427c8a590651f8e04540798f04818f00dc0d58009147a092408b855f22f20a8c7e340c18126076c0ea857500fe57240608209040e00dc045820d15420e241af803903e206ac1178fd7091e19cc43888d70cfa031c1b7815f806e157c72340c7a5ee186c0af80c715022a0c61c8a7c82bf2b441fd88aa818f031c5548c391545031e5668abb1586231491996ee8183022c0498575041a4ce2049c037071200e400484dd037241a48bd8065229901fe01c820d00c641a401b8009041a018c1c481b9229a13748bd8065863a057c255404d85761fcc4f04039809a075c01b8039057601940e881d9041201fc51e800711163044049803f2b92030497e8b73018e0d8473282ff181103060308046812707440eb803700720aec0ec806500fe222c026838906de57242b788ed001237e47e590a1021e34947e88c0a809b075c01b8039057601940e881d9040e082403f8a3d02a6009c2f380c10d5d00e60eb81d9041a00dc103804d0712001c01c85e702a6024c016830f04c6517c90491e3045a17b41a6968f0c260efc32a816e807301340e881d9071201940eb820d006e06e4004800503763f2c850914d21d20a8c07980950dfa097401c82d10f261aa40019199151e25f48d08401232106ee0eb81d9006e098ca2f91e300ea17b20d7c647089501360ec804d035e013403281d103b200dc10481bb0486099c01f41bba8be1be41759116835f4dc4506404d809a00fa03ac34d0ca601d20bdc6f926f23ee203ac0570d3e09fc38f83db014a021403a850e809b075c01b81d903a20824026817b069a011c9bc807c82f7276437c8f2a80ef11cc0ad404d807e075c0e881d9006e4c3c929805727ce013406e8d3c80831a94020402586c2011a00bc52326410036003874d00ee009400b82e5007e387419d86b7001a00dc13e920082e706bc865412586760ce4011400d8b4a003203bc02505ca4ad414b8825007e387488f86d90caa0cec35b802308ee29142d4857c804b480401282e5000e1954143828500ea01dc08681bb024a008c1168a45062200cc08c93bc80ef00940b982dd00ee4bd41ca417380ee0094041946f04261adc01f40d3823201bc136830c80ef0a1c14280750caa16a452282e5004a01dc08580d280ff3c3c7ce829f1f4d01de143828500ea19542d48a45004a01441ca4025867600fa006c5610019005e20482e500ee0c340c0831104da008c085801705ba0094003873b08fa153c47486e90512113203bc02508120b94003873b02f601dc1ae807f00460b7423e810b020e3864397813911d213c4a8181bd06b64edc5068f5f22ca431c0d78172837b195414382850a8101fe1728025295a1d1a03bc1bb09d1009617280070e7658dc90093bd0b521954143807702f65174012807f09e210242a795770b32243a03bc40905ca001c1868311030209b401182dd002e042c2a7921d00ed06ee1388e0c836314e485741ad8c06136206ec75501ba00dc1c491d900124f9c62794cf23921faca1587510cea0b248608f23147903761c48047006e1d5406e888b276e4dcc4a58a3d142a376a0d5c2bb0e85006e00d8e028327332c11b4189a79212620c3c6a91b45060e01b8008814b0a0c05282b9058105fe6ed80c315c905f61c4804682e7443c89b8f5f22ca1f841e48fc482df2ec4235848c82cb042c7f9413783d616b45a541238ec6341208fc037023e04dc0b781050a321b2c0b2812302f60544a2c8e031116223a0b2c16f02ca09d401d41238246059401b96bc826f00dc0b28137070e0c648ce81f90209048e16c8165023e048caf98037158200dc08f8599020905c639c875c826f047c0b282d9006e0a3c091c17b09d1047e0b282d905b600dc0b781050b561ae424184892c1a1ad416e811f0b820e4c16c803702de04140b282dd0b561ae4241960d0d6a047c09b8369024603a208fc037051e38041c3899b0306047c82081be82df46740b2c16f02ca00dc0b181dc82df00dc0b195f31df2) (q (ReplayFast.packedGroup 6 0x63c2a38c5d243d063ea3e8313232d02ee36d80eb0e361c7436c932b06aa0d5cb97803f031e02ec1ca8655043609c4118806111122992118c1051899086e965874483f7086c50880e70d9d07e625a9036839f1fd4b1481cf048e39020e7c08305a65a220acc063154103ae0e7871b0e3a06040758b8b178e2f0c5e291d1276e2dda075c1cf01d60d9c0ac40eb8e3a2a6c38d871d152e1c745238181276e1c7451e80eb1531073e38e81cf0e3607ec1268231276e090c0c080eb03f10716831918d23290656a5380a12d7a04e40ca41a989962842077c249018500660ef8177213e00ec7e3942b1ec606a4077801905f6042c01d8fc71ec603bc84f81a9003200d401b825b0072071212dc03b232e452c0b6800500123f9412e8407233e0fe4392928b0b0a078e031919c83bf396c24c41c5a79212ea0b5c5530b0a0364106812881e317cc0cb407b8f6201ea018d06522f2001cae48031029600b47308d97093a13549a78403012a0e5c18c80731825025617d911f024900c601c91970b0a052c0dc919d2192077c2ba81e30a1205ac84f9179000a3f1c8c7809507e20cdc86481c5001218348cf827500620a7415285372222100ca2f8cdd01e200c492f829d054a096c3684275a19204140e2803100120a7415282d90c1a149c35c91110b5e0922139c2192a0206ba00bc0170be109b600b89f484d7005c69e4269802e187a044c0170111021e00b808680d7005c0354135802e04d202dc01700b501ee00b807a84cf005c1c14053802e014a132c0170f79098e00b85ce84c3005c2794067802e019a06cc01701b102ce00b80b280b3005c02c4109802e042207ac01701e9095600b899284a7005c96d4251802e32ca126c0171949091600b8b488487005c61d4241802e33a211ec0171a9508e600b8af6846f005c5864233802e2fb2118c0171b4108be00b8dac845b005c67e4225802e2aaa111c017146d088600b8a54843f005c54e421d802e29a210dc0171591086600b855e842f005c6e44215802e342a109c0171975081600b8dd283ff005c62841fd802e31aa0fdc0171b3907e600b8d9e83ef005c5f841f5802e37120f0c0170ab5076600b8c8483af005c5ea41cf802e2f220e3c0171751070e00b8cf2837f005c2b141af802e15820a3c01701ea051c0844129802e15842b185390039048e5a98127001206bc09181bb0252070c0df82c915b5070e28b870282532d1428b8128837f2bb43b481f4837715a45a041238a3e00240d781bf26e2070c0dd81291392048a0e1c017261e09a20dfc1af04ae147c26e81bb0252039c8cb41bb8a3e137493f91a927aa095c8cb876109ba465c07383ff13a22d820d7c12716a6209492a82571682147c2cc91968317005c5aa412382462c220c0c3690019045601d891480db005c2b380530ad601b408a81810fde139c85841818302451cb5e892513010606a248c5a82bb0d7c72b8b66822b15ac2b4856716ae2cac5a980170f7e2d52036c59d002e13740c0805300da419484f811500763f1c2c290c901e252140ae95928303005c0368053012f00ec48c406d802e014c2b5859d03110096424884b10d619ac13d834b0e621c242fe860910ee17acb4387270fb60b2c166839f012e0fc40b6841300d9005e012801682f715ec0ee416f82ea07b2052c6a30149057e24283028267049401f4131a47e1a249fc408fad9e049a012c08f0eaa0092094c129195d015e22992ff00ae5682094cb1d01b62cea063c0c71a0d045e106873e81e70e1cac240dda8423eda060cc93219502be3f794730d91024e0578c10802b13bc68f80151f0d01fe9db80c1010d01d60c086b080d3001c11c40618126005e8e4807506de471c8d280dd01e6018400b807f00ea08046278cae802f01fc03a82010182005c58187fb1715005e03f80750182005c100836f234a313c64d849d005a1c1c1008017022e197c3408b8b06c2119413d859517fa0b1ca37848d00d231d208bd257117e20845c58c9b245615d464640f381ba01d4619807e81bb3404627836f238e469406e807f00ea1d5442a8cd909be197c03a86810eaa01fc42597610bea180c2fe883f1a0a108c9fc84110531037603a8c4f0eaa01fc67a801710a9033e0a48a26818301fc03a91c916b901d60128075155902e6016820a80eb02e403a80251b5d02e6012808f819e5db203acc4f00ea00945eb407581825db42c280250842472403f80b700ea0dbc94e804706c237bc68c860313d63d9a03acdc7004b0a9c8e4802518e601d45c54025804a023c9b880b901e60304bb685550b7210848e48c4f0c3a123471e8def1746065c97a8ff8817301fc2fa86030bf203746dd408f822e03cc37d80c12eda155401285b90842472403f80630252313c098808f0266031493f80b902be180c9dd415f80fe057c5e880b706c23d2a0afc42101ce0e9c1a4919a826716e42108c4516f2180c1d3408f8cca01fc1b8808f0c0604ca047c421011e2f42099c6850ef60d246bb411781825db40798555004a19948e4807f015e340460881170252313c67a8d070a46180c2514117818203cc37d802523922e8405b80af1822108403f93711a0a17e4118836f141a583405c8f3281e70094060976d0842472403f855d06da095c06d9371261e304442e8d04804b4724153836f0c724a740128d0281bb) (ReplayFast.packedGroup 6 0x2ae1c0826a812702ac51a809314c2022453080ab01262b3cb0b8a528157024c530864d1559024e5248aa914c2024c50882250dda04b4515409381562a9c55482250cba02ac00c8aa124fe033c21086ed0e16148c0498741115e212439385fd198e17a2067cba300321232055c0cf0d2a089426e8a61256a209493980ab035e06341af803f06560cec554870509ba1cd437685230e56063c8bc8ecb232e226c832833f198a2244271918e819f1a5411284dd14c249cc0c68363019e28d2076c6d7096d024e07681490125033e5c580db019d03b699781268127024c22480ed19b20d8c5114093812603b4077c6ed2972248c1354093810e2e8c508835f00324bec5508a9101ce13b40a0852320a60dcc1be809314b103b610e82210d5204d41338ba314220dcc1af822301da28f43e98263003204c4550821f09da07ea076cba3142208844b692fb1542087c07384ed276503961b2804681bb00dc890808102aa57c495540d3801200dc0b3811c819b1c7436140a5800e068a048c05d2569020e0418b430faa2ca2041c05715fa18fc59640578a461bb49a08b4e805300647e691aa8033020c00c930f05c649fc8d4873905ae0ef42ce80572b420664791802913b1020e0488019261e034c2cd85430a8a0124039808301da3dca041c019261e034c2cd809104ae0b8c8d4944901060654074408380324c3c069859b0122150c2a28073072a01248ed86cd05c61ce412b862f0af20174041864301e63f3c9558a108107006498780d30b3602442a1854500e60e5493f8049019a476c36682570c5e46a440d82e30e7215e405280e501060be450891b1029d034e069801905c603348ed811716a1034e048801923b61b6498782570d9a134417186a323521ce420195a102021244141842a819b00648ed86cd261e095c317809105c61ce42bc80cd022e57ec2ce92aa819b18bc00c91db235249fc171805d16a603345a1824516522c5438883ac819b0064171809123b64c3c12b86cd0c5e039c8d4927f10361ce42bc8a64812300648ed805d05c6223c00c91db00ba1c1493f862f235208d404880a384ca049a048c253024e229435680cd093602440518cb11b7a0b8406e40a3824e56f453640919a0a56f4684404980e60e5a00cc62f003215c43b391a9041a1b24024816f121d01261e395e303d2009cb0740198c5e46a402492b50032045c43a932923ae4aaa00cc049104a095c8bc8049256a1b3441282570c5e46a493f80911036006402e80a3072e4e8c97f8ddb01de463a051c11f0145024602492b500ba048c0488d988033034c02492b50d9a20942cd805d0db2095c26884a91422065c241801881a700dc0914049809249fc31791a901a632ba048d27f23be209412b91a9239a024450840d381a62d42024c5570c5e039c02481370d910126024803701e104de024862f01ce167409b862f24fe22242ce82571422062453281ba826f18bc0738049026e1b242b8801d1422051eb2c96bc826f18bc07386c90ae20074024927f02a2114409b8a9f14222ee417d824b01862c0a09bc62f01ce4cdc36440498c5e04dc8d481b925fe012491490b0822f18bc0dc8116826f46a40dc92ff0c5e095c3b38117809201740cb40f18aae2bbc00482c915b903be5768af1079e2ba2075d0c9251a45e2069cd8b188a354c1558dba8123047c21440818dca064a02ec03323521c74445805d065600fc1a88081012215c408b820d1bc612c2048c88b00ba0cac019803f06a202048d4871b0e3a48a49948091006e2a7c12580c31bb62ff2048c0332352222c02e832b007e0d4404093290e3a48a44c08090810300cc8d4871b0d46073a02ec88b006646a438d805d0d460a040e7405d80661fd436d803323521c7491493290102260401b805d06aa0e248a28fad039a412a02ec03323524ca438d864b096a0d448d581ab04ae514408c805c810300cc8d493290db61c6c38e8091006e284404084b506a2376c02383a9047102061aa8081153e092a048d3730066192c1a891ab008e095c0ae8a10810300dca14838902fd01260c9942905dd00ce38e8033012200cc6d580ef0dda1c6c550804900c64edc0c08047007e0d9c1958b8d17b22f6cb258b7a809306e402480331b561c6c412808127424934311931501a6468465b85fd197102060dc80490db600cc55080ef01d61c6c2ff836926560d5425a80811f620d9c5c68bd9206e2dea040c6db26560f22024c0330e3a1b6c36693b1022601240ab922902b20204013940d01c604da077c033154200cc38e87850e3603ac36d8369042608140dc932b06aa4ec40fc81fe806703c4019871b028e08845278a53139203ba0a3c03317160da4023836704a103c601980eb0a4632c2077c033030232ba05dc0b703b100ce05d80eb0e361c7401980ef01e248a491a8a9f028e27645739176828f1814123808b1bfa0f9c0e240f1a66203be01980bb0db603ac38e80f106ae018c0c780ee81e300cc05d80eb0e3a48a407780630b920172077d24514210176023805d02b900ce05d86db0e361c7436c93d501de051c07a857d246a018c238803281df1b6c1ab806300c1034e38d93a107121da4077406f8a462d4a019c355050e0d5ca888033043206bc40080f101a601bc5148f1c817702ec9ea421b80c2467205dc3690175063e36c86cd0bce)))) (q (q (ReplayFast.packedGroup 6 0x13c028405583ea34c433480191b8e32bc6e187c116a1009e013812680a30364553404f80a22d440278027024e12740fa860b276e1c1438e8c451b8e370c9f986ed27c101460278027024e32bc0fa80511b8e1c4c5e8866b0e5a4edc55382cf188a0d9c6e1837f26c501461c2804f9a0e013c024c04903e9013e02188a9239e2a9c68381f506ca21546578377123a5a8c5a84043804e049c0fa92bd280e00ce6d980131a61009e6578027008600cc6e184a91b160e140634027808600cc6e181f5004e2e8c37a84a90e6232bc6a9804f018e36ec02e869b2dce22bc9e3404f8a3a20e40af83cf062e0c84aae4043808a010a024c365154d01160fa93a9154d010e6e381f527da22a48d38043195e491c62240439b8e4edc657805703e900ce5a88caf0066371c0fa86f507024f14a1940339b861d6c68380270b0a00cc066857d27a900ce65792fb1b162d440138585173a12a497d854700660a2c8b8837d0282417c0218c44805f4bec0144027954e36a4013836903ea4ea4023402780322152009c013004e01642a98049261217d46d481f51b861bb4a0d88af1092017c6c54027a37608a4984826f078619dc013898d09a61b7c2508045081a013c2218107013a008c43c854523ea368a013d1bb04524c2413786ff027204ec027805500ed004e39d8049261219dc02886130026177c85e85dd0c16032c32b401380924c241e186ff06d2004c0178027017e04e4a1e85491c16154c03a40138cee46ec1e19309009208a4028836905ca1cec02781bd0772023432b835b0d36176c04d81910c16110c2c184bf0096018400986311d8101468dd930904de0142024d1bb261209bc024872d00a3102c3114049809246ec984826f07861bfc3118637060a0142024c0492376127438f87fd00a301640234049a6321944024815b00c2016402380631da9012626e83c3084212a438c83e10ba23aec6618eb280875c9c914940c807b0034b1b80fa806b00d401f800d021a1d6201ac00d2c6e2984023805904da00d43408789044e019a01ac04714c2016413683430682221c03f400d823e02240068037007a001402481e1029a00d435d86b90d6a010c1c9919d0aea014404782ff01b9012601e8005006e0e4c19d8526807b047c01a803701da06040494035807a047c50882d7006e00d412b8a1108f24bfc075403d823e284416b82d905b600dc00283930092411401e40898122573c049403d832600f4295400d801a001416c82dd0276047c00680050d9602241b480928113012c927843528fa253a01ec54b007a0e4a021c037049e0e4a006c11f05b20b6c01f800d0676049435b824f0b4a100c04982692b9e298404980890085037606e8a610112011a06ec93b1115035601f8005072d034e06a862b112903260168092817b454480081a7212101e610c84ba80e75a6c01f403380ba474a007c03901fa4e3c01380e2800b01e40398033000a0b5c08f800f147a0de43478789044e099a03cc073000a047c530407383020012019c005023e00ca002c00500e6018c019407380e600140318aa680e70014031835f0d02089432e816080af05146834033955a003e002800f00c62844007803300ae573c039405780f21c743b2803300ad01e6019800f01b900ce0028063260a00cc8ed407385b600dc0408cd301c6408c95540338066024a02bc00500c6003c39c80370c76192c32486a108d2064caf98061021a25144d9405188061642007c3692b9203c4002c387006e0d7c00294f7104a4c3cabc800f0fca05bc89080ff0e79003e93f91df2af253dc163934b123e2d2c5a9818b1656003c02b917b021e32ba007cb450c122d0a002c00f000a012608f8a11006b00dc08e8cd3123d00160078005006a054401b922902ae009c8ce92ed0382018201ac00f000a0e1c01b835f018203246578237161e31ec580400f806e003c0f495f303da4674030836903ba046403c400f800a00dc007919d00c257cc2f381dc801f00dc0f58035001e0b5c35a86b900923b544b4404982d24672007c00f1b4500d601b81eb000a00d40a985e7004e048401b81eb000a0144744940d25da0122028cd151edd012696f8092806b03fc00282d700a211dc39e400f81c24482002c387006e00140c78035000645ec03980170a7601241b4800e80e700d40c78003000a00dc0ba80bd084900d60c78005006e46746f7803500e638f46d18439082a065c10c806102764b7a039c035233a0014039817f04324f242724035870e00d40db8005058e034c9928b52806b063c8904005a33a0e1c01b8369043204a4002806103d6529c06f8f1725be38bc1828cfb1eca24cc850842d08723fe40d087251cda0abc4764005abe600dc002944b03ba0182002c387043200dc094849d2be645ec7b28433006a001c1b48111287a135ca4b8079036e0c140028431031a0b4c03983ed2e82091c097914d21964c947f1418da64a23b205ec037018257cc0cb8a11246a467410c8129093a06340ca851107ca116c05e4195aa4607720c7c11f0435063629d817f87fa14420b7d5c9104a44844874165aaee00b40b24167839241a20acc2cf1669053e8bd8fcb039a41a209bc36103ad02ee05d8b8a826b14e425b413186c63d1c05b8b2682471afc50841178d4600a2079c4a9043103c60318092819f082c049c0931521) (q (ReplayFast.packedGroup 6 0x50f421c89950d3a07b406a81870f9a22649674059815e06bc10c80072bd210e40678ed5287a26540ee813b01aa243cae4809500d60162067c0af06ba0772060c3c917460f1a057c0c12cb202ba060c1e3177102be05780e9255e018cb3840af81460092052c0870fba09aa049c43901d502261b0836503ad020601286c9014a030203fc0031c3101ce62c863d00a2018c11780e51a010156104804300aa04ca00dc19f2792006a038c01304aa0d9c1b0824080db00ac012404f99fe329c1b88c3c8067338c11e8c8b0d7e353200dc01300360092015c02b111606e40198005007e4cd429593b72be100ce019810b138d00ce01589c703720da4039402b80da00ac019800f0fde00cc036802b276e003c4a580ce806701b4015800f276e00941e4891e805708341b48067276e00cc106807100da1614022873b2a2216a4526802b0026036400382e511164dcc192864300fe02044a4893b009e08ac044841a8103001c2c280d90a7205ac9408b8e80ff00ac0098a0d000e0834475960f0a0a052c00e95ef2cb22d9409e85bb020a10a2038c585008a0da4038801304060362038c36900da4edc038871704223e6a038c025040613b40a7406d80e24edc0098257003e01b40128081014623ac07c4071802601b410680250b2e083c9db81551116252c8584027804a02bc06040139492004c530802701fd004e1cc8027155a01c40098092804f089432d8027012601c60228aac804f01c40228027004a01c4022822515521bb43228aac80e329840388853155901c6530822525f601fc97d814900e1041e00f95fb0b3a095cb2c80dbad7a00949e4898081a700341cb40cf829e0092044c40b011101860cb8060814706e40c4811480ff01fc0518077024e036c02283af2b7a32b438d869b2dce22bc3a48092814701dc37b812680ff01140518077024e1bc43178b9d1d7a365a03bcbd3042e01146848077004a32c41708373098d01de10b804504a62e8c93f8d091b7a3554ae48d8d019e034c66385f50bee049c6da93090d6501460cb800e80470454012401580fe01dc011400f820e4f240078db121420144012400fa2f6005400c8061020e4284012810d001e0142086c025021a2982083d0a1004a059c8bd400f801e0a04083410d86f613f2030c0150096050a00ad19d00c2005408693c9004a16b4a5392de821b02a400a40fd886606ba037c0fd2d3500560128cf700de009400a81e5294e1abc03041078fde377c9c740f9804a2604a538f3924c903de023802502ba3b9ca5388f104ae041c13940c58af607ba041c67f184901ee07b80f91e5101be2ff81e90049019e006839480bb10ec0d74051a2f6072c7e5402f8b0201b42c140298402071a012c0250032043a012c10d004a00a45918369021a062c02386e3142100a619e810d004a2c3c0c58a1106ca2b8c13d94311152473c27e8864804b00949b88a11008a018c03d8046804b00940098025005e019c014402f96a62d3c012800d1606019c5a5802f0bea17e4028805d169900be0468b270e1a062c376800d001219a49858513116222bc459852d0a4614bc43588490eee23e447d92bf24b203e42c640259696062c5a98111005e0314012811b010500960178b53018a43dc088818b1696009403784ad03162d4c4578849060217f45a7402596a601140c586ed0cba2c5447c88fb16860b845088365297a1f5445888af1152009456d40c582221c6c0178111008a062c5a986ed1696197458b94b91606223c5a088af0e1a01bc4248a1129ce0c042658b4d0bea2bbc98493db035e031456e8063026100be08881170d3600ba08bc04516a6062c97d8117160604748e88aee823b062c32e8af103523412088c6270315043e5ab810d821a062c58b8b03276e2bbc92388bb0ee62b74a188a10821b062c0918b02820f23a42bf404f8d52013a009d5cf0025041635486f28087010c00940ff8302004a07dc27d002503c60b8801281db058c009404d809a004a038c6a900e103ae35485b08043008400940e38d520ca2000c00100250036006801281bf05a400940dd8986004a068c1050025033627a801281971aa460740c98d521172063c6a9267102fe41280128173121c009409d8b4a004a04dcc03002502464388012811f120c009408d88e2004a044c6a90c4501fe30b801280ef185400940758d32004a033c6950025017e339801280bb19bc00940598d521a9a02bc6a909290156240801280a31af40094033830200ca027d4e5037e59445b290af2e4900ce019802d007900ce0228a3d01b216144459373014e0da42d48007007a07c40ea82092aee562c0278051043200cc60783dd0b1a213c4268773234e05640fe9431170501462bb8c9d2a75013e2c281af233900f64e3810d0079012621681ae808b0174a099372807b0da401e4043803e16da01ac0b90191008600c80208067127c0684027805a0da401a89c68027009c0fa80130cd2198c01940138026370c0fa8dc710aa01149db96f91889004e01380131b52013c6c58dc3195e07d43768049008622bc42480511a0e017c2fa89051152473c41d88b110d6148c3868bd1025a09ec5a8834517460c7418d8d5309d60c0c1e6829b1b75012601380491a0e014602e85e4802707d40138caf0032371c0288b5100aa4fd400988bb162636ca028c0190b0a) (ReplayFast.packedGroup 6 0x74c103820903721fbc0068009009a002c00a945f035e02c486991791c623f1a00accd90002061400a8b731fde470c5fa40158002061441b8347171500460158000800b00040028257004e001400881290006007429f80d301720492002c015003e0014000801103621b2200ac001000a04640369009006d003e00180fe800b0004001808f2c865af2000c0050002008c00a838902ca4dcc00c801b00c601cc0078183176e397c22b81b9040e00e4022852300ca069200dc015041a003c02984ba80330014000801b0032018a00dc03b001d0066001800128560234010820d005e003a002c031002a386a000c015006a1abc0198005006a006c00181db000200b401c8019004900d60198005005a00e4001801b0046529ca15958b00be027c078802580060234062401b800a0054008802d033d00660018023002a006401f80dd0975001600a801b10fe001c002801900790016007802504ae0012012c01b004a008c1ac8015179602f40558086800b005400d887f0152001200dc00f004a008c1ac8007002a000c00d942b0206562c02f809f01e2011c043826b070202f412b843f0d5615fc96782188063005496f4023802a000c0068035004600c4020806301f6026c0858055061a0c246c085c51cde02b403c4041806a008c00a86ae806300d42ce8030806b192c3298015006a012c02040358006034400a8ef8806700540cf402382064de200ac023002a014c0078033041a0072019c023002a014c00785a12a6207a2018c20d001d00560118015001e000c0768015004a008c007809927920bba00ac01500060ce40118179013a06ba00ac015008600c47954015804600c471780d502ee01144458003006a00b41048039017e00341af917b0766148c00a80b3009e1dd406f8032802b008c0bb8031000e000c03a8ed5009200543908947097e01a2024c003012206ba022c88b000600b41048039017e00346c681ef22f615344768df301c2022c1f48015013608fa021c03101aa00ee104803907a500a613080bb016e00a40fb40318046000c02180ec8047008c018803b233a010c734403b800600c4011808f285500c60288031003e1b24018801f0b0a006406c85392a420112018c0310bce000c0688045001d00c6028800301a200ec0f3813f00ae04e40188d7b0091015e00180d1002d014601293c90229008e0748023041a008c8ce80438006018c02a40238006010c046800f27920144257802280a30064017404380864f2404b8024808703a401680430076179c0f740438006010a01bc19d01b500ae012802b032d00462c2801901b1000e0018011004a00dc2ce802b00a100de00880250006012c01b86c9020e028a020c9b11c0100de00880030b32014439d80808023000c2c2801f00221b2401b80e701b100de001801f00221b240258135008200dc024c49921ba4aba020c003003e00443648135009613fc0208003003e011601d81e68083000c00f80110d92012c01bd0af028d004610680038006004401b835f00c63fec1c48183261e4dc4abc94f71c46061c06383fd0d8e4bd41248039018615340204037806e011a020c24d0106327a01ec113000900de0088045006e04dc10a4037802201143af4011800607c4008803700c6075402393bd00e600b401e808504d6021c0528201118208b43bb936c807b0d941b380ef174d00de01b8011005a000a01bc011000655dc434803d006e021413580891fa24be41164037806e04ac0018011008221a40c281f103661ed442c858c806f000c00881b9008207440e99577233a08640d78433007a00dc21c800709ae171c05686df134a01241c4830f2412002a024c04100ae124a01ec0032aee00448ce8219035e10cca1e84390092010401e81bd26e500f608583fd0196116c4e2803c80af57a48ce4041808201748ce4041911601cc00181f10b1a1abc03e884f008e1dcc01b8305298e2bfc0eb403f835e077a01ec20902650046012802b0022018c0284011800602a401280030056065c002c025007e01bc1774003815e000c0318007000a004401281f3007a39b400d819701ea0424172857f005e108425484dd016a12744888445133a133407b403d8022000c0318045032e006a008c003007a018c0088ba3008e02bc0d78219002201dc0388683010e1c340018063007e0e54144832b058e0bfc8dd805b0dde06b2008c00300c6011c01f8395010a09ac04380a506560b1c34087070baa3f4410088bf117a016c0e3884b10921984bb38d3f0e5233642fa93090385001601e8072800700f4001800f015e06bc210843308760afc96f830500fe0bec7b28cfb1e2e42840b681a1217e429412c81eb0192430c079892f00f60014004400380c202bc02091e1000602548bd95e9019204041e380c11eca57fc2a680d5024a11b469480b716e5000e02080a1000e02bc98780e101ae015ca258ed5043208eca4b81af098255a415e801100b214ec001871f01c639741884059a94e05ea02bd1e1015e3b54af480490192568c04980570a2215342108433055e102c6c6800900f6432c8cc91a1230e464436e8b9d04be24ba020c09500b202bc10c81af0866525c76a943d2bd210e40cd8f65014e010436380d513720e1c0b9804680b302bc0d7843300b201ac04ac0af2bd2033a035c0af043206bc21980071daa))) (q (ReplayFast.packedGroup 3 0x1e0048003002200140058007001a0bec19d8017121e467407e92ce801b002400280d48007001400180d08017000c03380098002065c00087ef000600340dc81d50412081c0e9800900be002c1c48183009a00040019497019a0e8a005c00100060754004808d041a00b41dd80bf03e2011c135808500e202243b5852319e90026000958f041a000c01695770776075405f81f10012021c135808504021c4c00583670dda375c9ba400b801608b42918f58801300040ea8003017e0834ac780090f8a002c0d78f628017098401480b7046500260f88001030a075400180bf041a22cc3d981b3025606d445491cf02fa) (q (ReplayFast.packedGroup 1 0x3c0028009000e0004b2c944b00060772003c00b00025964004800d05f65af2002c0090006001400080070142066c08c81010f0606bc10c84332879) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34499 : (runProg 6 (evenMask 217) (s34499,get4 s34499 0) p34499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h64 h78 h86 h90 h91 h95 h96 h104 h109 h124 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34499 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R (R Z7141 u46 46) u95 95),(R u1 Z4 1)⟩,⟨(R Z781 u32 32),(R (R Z4733 u78 78) u86 86),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u68 Z1854 68),(R Z5216 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,Z5974,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z168 68),Z3826,(R Z7339 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1064 117),(R (R Z4856 u78 78) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2068 104),(R (R (R Z5446 u45 45) u91 91) u109 109),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u53 Z2808 53),Z6430,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4092 u45 45) u109 109),(R Z7593 u46 46),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u90 Z1329 90),(R Z4957 u91 91),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2226,(R (R Z5559 u45 45) u109 109),Z2226,Z2226⟩,⟨(R u121 (R u90 Z2981 90) 121),Z6751,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4410 u124 124),Z7810,(R u68 Z592 68)⟩,⟨Z1572,(R Z5071 u86 86),Z1572,Z1572⟩,⟨(R Z2451 u109 109),Z5785,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3675,(R (R Z7187 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z859,(R (R Z4754 u78 78) u86 86),Z859,Z859⟩,⟨Z1924,Z5256,Z1924,Z1924⟩,⟨(R Z2716 u124 124),Z6054,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3862,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1135,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1135,Z1135⟩,⟨(R u121 Z2119 121),(R Z5477 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2846 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4160 u45 45) u86 86) u109 109),Z7650,(R u65 Z427 65)⟩,⟨Z1355,Z4977,Z1355,Z1355⟩,⟨Z2247,(R Z5584 u124 124),Z2247,Z2247⟩,⟨(R (R Z3050 u91 91) u124 124),Z6788,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z654,Z4567,(R (R (R Z7852 u47 47) u64 64) u128 128),Z654⟩,⟨(R u65 Z1689 65),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,(R Z5814 u124 124),Z2493,Z2493⟩,⟨Z3422,Z6974,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,Z7233,(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R (R Z4799 u78 78) u91 91),Z956,Z956⟩,⟨Z1970,(R (R Z5286 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z6186,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3885,Z7472,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1179 u95 95),(R (R Z4895 u78 78) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2173,(R Z5495 u91 91),Z2173,Z2173⟩,⟨(R u57 Z2917 57),(R Z6678 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,(R (R Z4224 u45 45) u109 109),(R (R Z7696 u64 64) u128 128),Z512⟩,⟨Z1449,(R (R Z5021 u45 45) u109 109),Z1449,Z1449⟩,⟨Z2275,(R Z5705 u124 124),Z2275,Z2275⟩,⟨(R Z3180 u64 64),(R Z6835 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z710,(R (R Z4636 u45 45) u109 109),Z710,Z710⟩,⟨Z1752,(R Z5159 u86 86),Z1752,Z1752⟩,⟨Z2585,(R (R Z5831 u45 45) u109 109),Z2585,Z2585⟩,⟨Z3489,(R (R Z7021 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3780,(R (R Z7286 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4818 u45 45) u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2012 104),Z5306,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2757 53),(R Z6314 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z327,(R Z4028 u78 78),(R (R (R Z7538 u64 64) u95 95) u128 128),Z327⟩,⟨(R u57 Z1248 57),(R Z4919 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5532,Z2198,Z2198⟩,⟨(R u121 Z2941 121),Z6718,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4350 u91 91),Z7761,(R u4 Z555 4)⟩,⟨Z1508,Z5047,Z1508,Z1508⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5753 u45 45) u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3254,(R Z6879 u46 46),Z3254,Z3254⟩⟩,⟨⟨Z746,Z4674,Z746,Z746⟩,⟨Z1808,(R Z5179 u86 86),Z1808,Z1808⟩,⟨Z2648,Z5859,Z2648,Z2648⟩,⟨Z3546,Z7077,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R (R Z7157 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u96 Z792 96),(R Z4739 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R Z5220 u91 91),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2683,(R Z5994 u95 95),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z172 68),Z3830,(R Z7358 u46 46),(R u68 Z172 68)⟩,⟨(R Z1070 u86 86),(R Z4863 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2073 104),(R Z5454 u91 91),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u53 Z2818 53),Z6466,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4110 u124 124),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 Z377 68)⟩,⟨(R u90 Z1335 90),(R Z4961 u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2233,(R (R (R Z5563 u45 45) u109 109) u124 124),Z2233,Z2233⟩,⟨(R u57 Z3001 57),(R Z6761 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z607,Z4420,(R (R Z7817 u64 64) u128 128),Z607⟩,⟨(R u96 Z1644 96),(R (R Z5093 u86 86) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2476 u40 40) u46 46) u47 47),(R (R Z5791 u45 45) u109 109),(R (R (R Z2476 u40 40) u46 46) u47 47),(R (R (R Z2476 u40 40) u46 46) u47 47)⟩,⟨Z3373,(R (R Z6931 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,Z7197,(R u65 Z29 65)⟩,⟨(R u90 Z899 90),(R (R Z4759 u78 78) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5263,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u53 Z2722 53),Z6094,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3873,(R (R Z7422 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1153,(R (R (R (R Z4880 u45 45) u78 78) u109 109) u124 124),Z1153,Z1153⟩,⟨Z2136,(R (R (R Z5481 u45 45) u91 91) u109 109),Z2136,Z2136⟩,⟨Z2859,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z436,(R Z4182 u86 86),(R (R (R Z7659 u64 64) u95 95) u128 128),Z436⟩,⟨Z1367,Z5003,Z1367,Z1367⟩,⟨Z2256,(R (R Z5672 u45 45) u109 109),Z2256,Z2256⟩,⟨(R Z3074 u64 64),(R (R Z6792 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,(R (R Z4590 u45 45) u109 109),Z660,Z660⟩,⟨Z1706,(R Z5113 u86 86),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5819 u45 45) u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,(R (R Z6981 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,(R Z7244 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z5290 u45 45) u109 109),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2744 117),Z6226,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,(R Z3976 u78 78),(R (R (R Z7485 u46 46) u64 64) u128 128),Z281⟩,⟨Z1186,(R Z4899 u78 78),Z1186,Z1186⟩,⟨Z2177,(R (R Z5500 u91 91) u124 124),Z2177,Z2177⟩,⟨(R u57 Z2928 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z518,Z4238,(R (R Z7726 u64 64) u128 128),Z518⟩,⟨Z1471,Z5027,Z1471,Z1471⟩,⟨Z2290,(R Z5714 u124 124),Z2290,Z2290⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z6845 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z717,(R (R Z4643 u45 45) u109 109),Z717,Z717⟩,⟨Z1762,(R Z5163 u86 86),Z1762,Z1762⟩,⟨Z2608,(R (R (R Z5835 u45 45) u109 109) u124 124),Z2608,Z2608⟩,⟨Z3505,(R Z7034 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u68 Z1006 68),(R Z4824 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2023,(R Z5311 u124 124),Z2023,Z2023⟩,⟨(R u53 Z2761 53),Z6342,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z332,(R Z4044 u78 78),(R (R (R Z7565 u47 47) u64 64) u128 128),Z332⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4926,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2213,Z5540,Z2213,Z2213⟩,⟨(R u121 Z2945 121),(R Z6727 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4361 u91 91),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5052,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2433,(R (R Z5764 u45 45) u109 109),Z2433,Z2433⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6897 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z754 u95 95),Z4690,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1816,(R Z5186 u86 86),Z1816,Z1816⟩,⟨Z2659,Z5864,Z2659,Z2659⟩,⟨Z3579,(R (R Z7094 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u96 Z804 96),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u53 Z1874 53),(R (R Z5227 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,Z6022,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z176 1),Z3835,(R (R Z7366 u46 46) u95 95),(R u1 Z176 1)⟩,⟨Z1090,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1090,Z1090⟩,⟨(R u104 Z2079 104),(R Z5463 u91 91),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u53 Z2822 53),Z6486,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4122 u86 86),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u90 Z1339 90),Z4968,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2237,Z5571,Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z6769,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z639,Z4506,(R (R (R Z7831 u47 47) u64 64) u128 128),Z639⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5098 u86 86) u91 91),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z5795 u45 45) u109 109),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3384,(R Z6943 u47 47),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,(R (R Z7201 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z935,(R (R Z4763 u78 78) u86 86),Z935,Z935⟩,⟨Z1959,Z5272,Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z6110,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z237,Z3877,(R Z7450 u47 47),Z237⟩,⟨Z1161,(R Z4885 u78 78),Z1161,Z1161⟩,⟨(R Z2157 u46 46),(R (R (R (R Z5485 u45 45) u91 91) u109 109) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2884 u40 40) u64 64),(R (R Z6626 u64 64) u128 128),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4196 u91 91),Z7668,(R Z461 u26 26)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5009 u124 124),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2264,(R (R Z5683 u45 45) u109 109),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6809 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z669,Z4604,Z669,Z669⟩,⟨Z1734,(R Z5131 u86 86),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5823 u45 45) u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3452,(R Z6998 u47 47),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,(R (R Z7256 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4809 u78 78) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2003 u47 47),Z5296,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2749 117),Z6246,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z304,(R (R Z3992 u78 78) u91 91),(R (R Z7500 u64 64) u128 128),Z304⟩,⟨(R Z1207 u32 32),(R Z4903 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2183,(R (R Z5506 u91 91) u124 124),Z2183,Z2183⟩,⟨(R u121 Z2932 121),(R Z6702 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z541,Z4252,(R (R Z7737 u46 46) u95 95),Z541⟩,⟨Z1481,(R (R Z5032 u45 45) u109 109),Z1481,Z1481⟩,⟨(R Z2294 u124 124),(R (R Z5727 u45 45) u109 109),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3208 u128 128),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z732,(R (R Z4647 u45 45) u109 109),Z732,Z732⟩,⟨Z1787,(R (R (R Z5168 u45 45) u86 86) u109 109),Z1787,Z1787⟩,⟨Z2613,Z5839,Z2613,Z2613⟩,⟨Z3534,Z7042,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3793,Z7302,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R Z4843 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z2059 104),(R Z5422 u91 91),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2781 117),Z6354,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4054,(R Z7575 u47 47),(R u4 Z339 4)⟩,⟨(R u90 Z1317 90),Z4932,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,Z5546,Z2217,Z2217⟩,⟨(R u57 Z2949 57),Z6734,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4366 u91 91),(R (R Z7787 u46 46) u95 95),(R u68 Z577 68)⟩,⟨Z1564,Z5056,Z1564,Z1564⟩,⟨Z2437,Z5774,Z2437,Z2437⟩,⟨Z3323,Z6903,Z3323,Z3323⟩⟩,⟨⟨Z758,Z4702,Z758,Z758⟩,⟨(R u4 Z1827 4),(R Z5192 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,Z5868,Z2663,Z2663⟩,⟨Z3586,(R (R Z7117 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7175,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4748 u78 78) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z5232 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,Z6038,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z202 65),Z3858,Z7390,(R u65 Z202 65)⟩,⟨Z1100,(R Z4872 u78 78),Z1100,Z1100⟩,⟨Z2083,(R Z5471 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2836 117),(R Z6518 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4134 u86 86),Z7641,(R u65 Z418 65)⟩,⟨Z1344,Z4973,Z1344,Z1344⟩,⟨Z2241,Z5576,Z2241,Z2241⟩,⟨(R u57 Z3015 57),Z6777,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4555,(R (R (R Z7847 u47 47) u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5103 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u104 Z2485 104),Z5802,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3412,Z6960,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3718,(R Z7223 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z942,(R (R Z4767 u78 78) u86 86),Z942,Z942⟩,⟨(R u104 Z1964 104),(R Z5282 u124 124),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u53 Z2736 53),(R (R Z6168 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3881,(R (R (R Z7460 u64 64) u95 95) u128 128),Z249⟩,⟨Z1174,(R (R Z4891 u78 78) u124 124),Z1174,Z1174⟩,⟨Z2163,(R Z5490 u91 91),Z2163,Z2163⟩,⟨(R u104 Z2901 104),(R (R Z6650 u64 64) u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u90 Z476 90),Z4210,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u90 Z476 90)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5016,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨Z2269,Z5697,Z2269,Z2269⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6824,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z705,(R (R Z4626 u45 45) u109 109),Z705,Z705⟩,⟨Z1743,(R Z5146 u86 86),Z1743,Z1743⟩,⟨Z2560,(R (R Z5827 u45 45) u109 109),Z2560,Z2560⟩,⟨Z3469,(R (R Z7006 u47 47) u95 95),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3764,(R (R Z7271 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R Z4814 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 Z2008 104),(R Z5300 u124 124),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨Z2753,(R (R Z6292 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z316,(R Z4010 u78 78),(R Z7519 u47 47),Z316⟩,⟨(R u96 Z1226 96),(R Z4910 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2187,(R (R Z5524 u45 45) u109 109),Z2187,Z2187⟩,⟨(R u121 Z2937 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R (R (R Z4340 u45 45) u91 91) u109 109),(R (R Z7747 u64 64) u128 128),Z546⟩,⟨(R Z1497 u95 95),Z5041,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2391,(R (R Z5731 u45 45) u109 109),Z2391,Z2391⟩,⟨(R Z3233 u64 64),(R Z6875 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z738,(R Z4663 u124 124),Z738,Z738⟩,⟨Z1794,(R Z5173 u86 86),Z1794,Z1794⟩,⟨Z2639,(R Z5854 u124 124),Z2639,Z2639⟩,⟨Z3540,(R Z7064 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R (R Z7319 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4848 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z2064 104),(R Z5427 u91 91),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2787 117),Z6402,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4085,(R Z7584 u46 46),(R u4 Z351 4)⟩,⟨(R u90 Z1325 90),Z4936,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2222,Z5555,Z2222,Z2222⟩,⟨(R u121 Z2977 121),(R Z6745 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4392 u45 45) u109 109),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u68 Z586 68)⟩,⟨Z1568,(R (R (R Z5065 u45 45) u86 86) u109 109),Z1568,Z1568⟩,⟨Z2447,Z5779,Z2447,Z2447⟩,⟨Z3339,Z6910,Z3339,Z3339⟩⟩,⟨⟨Z771,Z4718,Z771,Z771⟩,⟨(R u4 Z1838 4),(R Z5212 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z5958,Z2668,Z2668⟩,⟨Z3594,(R Z7133 u46 46),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u1 Z8 1)⟩,⟨(R Z783 u32 32),(R Z4734 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5217 u91 91),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2677,Z5978,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z169 68),Z3827,(R (R Z7342 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u117 Z1065 117),(R Z4857 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 Z2070 104),(R Z5448 u91 91),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u53 Z2809 53),Z6442,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4094,(R (R Z7596 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u90 Z1330 90),(R (R (R Z4958 u45 45) u91 91) u109 109),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2228,(R (R Z5560 u45 45) u109 109),Z2228,Z2228⟩,⟨(R u121 (R u90 Z2982 90) 121),Z6752,(R u121 (R u90 Z2982 90) 121),(R u121 (R u90 Z2982 90) 121)⟩⟩,⟨⟨Z595,Z4414,(R (R (R Z7814 u46 46) u64 64) u128 128),Z595⟩,⟨Z1573,(R Z5072 u86 86),Z1573,Z1573⟩,⟨(R Z2453 u109 109),(R Z5787 u124 124),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3355,(R Z6923 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z7189,(R u65 Z26 65)⟩,⟨Z864,(R (R Z4756 u78 78) u86 86),Z864,Z864⟩,⟨(R (R Z1945 u40 40) u46 46),Z5257,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R Z2717 u124 124),Z6058,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3863,(R (R Z7397 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1137,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R (R Z5478 u91 91) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4162 u86 86),(R (R Z7651 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1358,Z4978,Z1358,Z1358⟩,⟨Z2248,(R Z5585 u124 124),Z2248,Z2248⟩,⟨Z3068,(R Z6789 u46 46),Z3068,Z3068⟩⟩,⟨⟨Z655,Z4574,Z655,Z655⟩,⟨(R u65 Z1694 65),(R Z5108 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2495 104),Z5816,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3424,Z6975,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R (R Z7237 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4801 u78 78) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1975,(R (R Z5287 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2741 117),Z6190,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3886,(R (R Z7473 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R Z1180 u95 95),(R Z4896 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2174,(R (R Z5496 u91 91) u124 124),Z2174,Z2174⟩,⟨(R u57 Z2918 57),Z6682,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z514,Z4230,(R Z7700 u95 95),Z514⟩,⟨Z1450,Z5024,Z1450,Z1450⟩,⟨Z2279,(R Z5706 u124 124),Z2279,Z2279⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z711,(R (R (R Z4638 u45 45) u109 109) u124 124),Z711,Z711⟩,⟨Z1755,(R Z5160 u86 86),Z1755,Z1755⟩,⟨Z2598,(R (R (R Z5832 u45 45) u109 109) u124 124),Z2598,Z2598⟩,⟨Z3498,(R (R Z7030 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3782,(R (R Z7287 u46 46) u47 47),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R Z4819 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z2013 104),Z5308,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2758 53),Z6322,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z328,(R Z4032 u78 78),(R Z7542 u46 46),Z328⟩,⟨(R u57 Z1250 57),(R Z4920 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z5533,Z2204,Z2204⟩,⟨(R u121 Z2942 121),Z6719,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4352 u91 91),(R (R Z7762 u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1509,(R Z5048 u124 124),Z1509,Z1509⟩,⟨(R (R Z2399 u78 78) u109 109),(R (R Z5761 u45 45) u109 109),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨(R Z3258 u128 128),(R (R (R Z6880 u46 46) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z749,Z4678,Z749,Z749⟩,⟨Z1813,(R Z5182 u86 86),Z1813,Z1813⟩,⟨Z2649,(R Z5860 u124 124),Z2649,Z2649⟩,⟨Z3550,(R Z7078 u46 46),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3637,(R Z7164 u47 47),(R u1 Z13 1)⟩,⟨Z793,(R Z4740 u78 78),Z793,Z793⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5221 u91 91),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2689,Z6002,Z2689,Z2689⟩⟩,⟨⟨(R u68 Z173 68),Z3831,(R Z7359 u47 47),(R u68 Z173 68)⟩,⟨Z1082,(R (R Z4865 u78 78) u124 124),Z1082,Z1082⟩,⟨(R u104 Z2076 104),(R Z5455 u91 91),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u53 Z2819 53),Z6474,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4116,(R Z7609 u47 47),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u90 Z1336 90),(R (R Z4963 u91 91) u124 124),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2234,(R (R Z5564 u45 45) u109 109),Z2234,Z2234⟩,⟨(R u57 Z3002 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z620,Z4474,(R (R Z7826 u64 64) u128 128),Z620⟩,⟨(R u96 Z1646 96),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5792 u45 45) u109 109),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7198 u46 46),(R u65 Z30 65)⟩,⟨(R u90 Z905 90),(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z1951 104),Z5267,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2724 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z225,Z3874,(R (R Z7433 u64 64) u128 128),Z225⟩,⟨Z1155,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1155,Z1155⟩,⟨Z2138,(R (R (R Z5482 u45 45) u91 91) u109 109),Z2138,Z2138⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R (R Z6598 u64 64) u95 95) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨Z440,(R Z4184 u86 86),Z7662,Z440⟩,⟨Z1394,(R (R Z5004 u45 45) u109 109),Z1394,Z1394⟩,⟨Z2258,Z5675,Z2258,Z2258⟩,⟨(R Z3075 u64 64),Z6798,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z663,Z4595,Z663,Z663⟩,⟨Z1712,(R Z5114 u86 86),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5820 u45 45) u109 109) u124 124),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z6987,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R (R Z7247 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R (R Z4806 u78 78) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2000 u40 40),(R (R Z5291 u45 45) u109 109),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u117 Z2745 117),(R (R Z6230 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z301,(R (R Z3978 u78 78) u86 86),(R (R (R Z7487 u47 47) u64 64) u128 128),Z301⟩,⟨Z1195,(R Z4900 u78 78),Z1195,Z1195⟩,⟨Z2178,(R Z5501 u91 91),Z2178,Z2178⟩,⟨(R u57 Z2929 57),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z526,(R Z4242 u124 124),(R (R (R Z7729 u46 46) u64 64) u128 128),Z526⟩,⟨Z1472,(R (R Z5029 u45 45) u109 109),Z1472,Z1472⟩,⟨(R Z2291 u124 124),Z5723,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3205 u128 128),Z6846,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z719,(R (R Z4644 u45 45) u109 109),Z719,Z719⟩,⟨Z1764,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1764,Z1764⟩,⟨Z2609,(R (R (R Z5836 u45 45) u109 109) u124 124),Z2609,Z2609⟩,⟨Z3527,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R (R Z7292 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z4825 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2029,Z5312,Z2029,Z2029⟩,⟨(R u53 Z2762 53),(R (R Z6346 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z333,(R Z4046 u78 78),(R (R Z7566 u64 64) u128 128),Z333⟩,⟨(R u121 Z1279 121),Z4927,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u47 47),Z5541,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2946,(R (R Z6730 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z564 4),(R Z4362 u91 91),(R (R Z7768 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u96 Z1530 96),Z5053,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2434,(R (R (R Z5765 u45 45) u109 109) u124 124),Z2434,Z2434⟩,⟨(R Z3263 u95 95),(R (R Z6900 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z755 u95 95),Z4691,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1817,(R Z5188 u86 86),Z1817,Z1817⟩,⟨Z2660,Z5865,Z2660,Z2660⟩,⟨Z3581,(R (R Z7106 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z806 u78 78),(R Z4744 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1893 u45 45),Z5228,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2695,(R (R Z6026 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z180 1),Z3837,(R (R Z7367 u47 47) u95 95),(R u1 Z180 1)⟩,⟨Z1093,(R Z4869 u78 78),Z1093,Z1093⟩,⟨(R u104 Z2080 104),(R Z5464 u91 91),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u117 Z2833 117),(R (R Z6490 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4124 u86 86),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R u90 Z1340 90),Z4969,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2238,Z5573,Z2238,Z2238⟩,⟨(R u57 Z3012 57),(R Z6770 u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4510,(R (R Z7832 u64 64) u128 128),(R Z646 u78 78)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R Z5099 u86 86) u91 91) u124 124),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2481,Z5797,Z2481,Z2481⟩,⟨Z3385,Z6944,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R (R Z7214 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z938,(R (R Z4764 u78 78) u86 86),Z938,Z938⟩,⟨(R u104 Z1961 104),Z5275,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2729 53),Z6122,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z242,Z3878,(R (R Z7452 u64 64) u128 128),Z242⟩,⟨Z1162,(R Z4887 u78 78),Z1162,Z1162⟩,⟨(R Z2159 u46 46),(R (R (R Z5486 u45 45) u91 91) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z6628 u64 64) u128 128),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z462,Z4198,(R (R Z7672 u64 64) u128 128),Z462⟩,⟨(R Z1418 u26 26),Z5011,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2266,(R (R (R Z5684 u45 45) u109 109) u124 124),Z2266,Z2266⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6816,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4611 u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1735,(R (R Z5135 u86 86) u124 124),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5824 u45 45) u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R (R Z7000 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R Z7260 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4810 u78 78) u91 91) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z2004 104),Z5297,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u117 Z2750 117),Z6254,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z307,(R Z3994 u78 78),(R Z7508 u46 46),Z307⟩,⟨(R u96 Z1213 96),(R Z4904 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2184,(R (R Z5507 u91 91) u124 124),Z2184,Z2184⟩,⟨(R u121 Z2933 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4314 u91 91),(R (R Z7738 u47 47) u95 95),(R Z543 u91 91)⟩,⟨Z1490,(R (R (R Z5033 u45 45) u109 109) u124 124),Z1490,Z1490⟩,⟨Z2385,(R (R Z5728 u45 45) u109 109),Z2385,Z2385⟩,⟨Z3209,Z6861,Z3209,Z3209⟩⟩,⟨⟨Z733,(R (R Z4648 u45 45) u109 109),Z733,Z733⟩,⟨Z1788,(R (R (R (R Z5169 u45 45) u86 86) u109 109) u124 124),Z1788,Z1788⟩,⟨Z2623,Z5845,Z2623,Z2623⟩,⟨Z3536,(R (R Z7052 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3795,(R Z7303 u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R Z4844 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2060 104),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u117 Z2782 117),Z6374,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4056,Z7576,(R u4 Z340 4)⟩,⟨(R u90 Z1319 90),Z4933,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2219,Z5549,Z2219,Z2219⟩,⟨(R u57 Z2951 57),Z6738,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4368 u91 91),(R Z7789 u95 95),(R u68 Z580 68)⟩,⟨Z1565,(R (R Z5058 u86 86) u91 91),Z1565,Z1565⟩,⟨Z2444,Z5775,Z2444,Z2444⟩,⟨Z3331,Z6904,Z3331,Z3331⟩⟩,⟨⟨Z762,Z4704,Z762,Z762⟩,⟨(R u4 Z1828 4),(R Z5208 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z5869 u124 124),Z2665,Z2665⟩,⟨Z3589,(R Z7124 u46 46),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7179 u95 95),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4749 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1909 117),Z5233,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2705,Z6042,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z206 65),Z3859,(R (R Z7391 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1101,(R (R Z4873 u78 78) u124 124),Z1101,Z1101⟩,⟨(R u57 Z2086 57),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),(R (R Z6530 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4136 u86 86),(R (R Z7642 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1346,Z4974,Z1346,Z1346⟩,⟨Z2242,Z5579,Z2242,Z2242⟩,⟨(R u121 Z3036 121),(R (R Z6778 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4558 u45 45) u109 109),(R (R Z7848 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1659,(R Z5104 u86 86),Z1659,Z1659⟩,⟨Z2487,(R Z5808 u124 124),Z2487,Z2487⟩,⟨Z3413,(R Z6967 u46 46),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R (R Z7226 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z944,(R (R Z4769 u78 78) u91 91),Z944,Z944⟩,⟨(R u104 Z1965 104),Z5283,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u117 Z2737 117),Z6170,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3882,Z7461,Z250⟩,⟨(R Z1176 u95 95),(R Z4892 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2164,(R Z5492 u91 91),Z2164,Z2164⟩,⟨(R u104 Z2904 104),(R (R Z6652 u64 64) u128 128),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u90 Z482 90),Z4214,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u90 Z482 90)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5017,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2270,Z5700,Z2270,Z2270⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6825 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z706,(R (R Z4632 u45 45) u109 109),Z706,Z706⟩,⟨Z1744,(R (R (R Z5149 u45 45) u86 86) u109 109),Z1744,Z1744⟩,⟨Z2576,(R (R Z5828 u45 45) u109 109),Z2576,Z2576⟩,⟨Z3470,(R (R (R Z7008 u64 64) u95 95) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,Z7276,(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R Z4815 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 Z2009 104),Z5302,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2754 53),Z6298,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z321,(R Z4016 u78 78),(R Z7527 u46 46),Z321⟩,⟨(R u96 Z1228 96),(R Z4912 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2188,Z5526,Z2188,Z2188⟩,⟨(R u121 Z2938 121),Z6714,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4342 u91 91),(R Z7751 u47 47),(R u4 Z548 4)⟩,⟨Z1498,Z5042,Z1498,Z1498⟩,⟨(R Z2395 u109 109),Z5738,(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6876,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z740,Z4666,Z740,Z740⟩,⟨Z1799,(R Z5174 u86 86),Z1799,Z1799⟩,⟨Z2644,Z5855,Z2644,Z2644⟩,⟨Z3542,(R (R Z7067 u64 64) u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R Z7323 u95 95),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4851 u45 45) u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z2065 104),(R (R Z5428 u91 91) u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2805 u86 86),Z6406,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z361 68),Z4087,Z7586,(R u68 Z361 68)⟩,⟨(R u90 Z1326 90),(R Z4952 u91 91),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2223,(R Z5556 u124 124),Z2223,Z2223⟩,⟨(R u121 Z2978 121),(R (R Z6747 u64 64) u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4394,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u68 Z587 68)⟩,⟨Z1569,(R Z5066 u86 86),Z1569,Z1569⟩,⟨(R Z2448 u109 109),(R Z5780 u124 124),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3341,(R Z6913 u46 46),Z3341,Z3341⟩⟩,⟨⟨Z773,(R Z4722 u124 124),Z773,Z773⟩,⟨(R u68 Z1848 68),(R Z5213 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2670,Z5962,Z2670,Z2670⟩,⟨Z3595,(R Z7134 u47 47),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7150,(R u1 Z9 1)⟩,⟨(R Z784 u32 32),(R (R Z4736 u78 78) u91 91),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1859 68),(R Z5218 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,Z5990,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z170 68),Z3828,(R Z7349 u46 46),(R u68 Z170 68)⟩,⟨(R u117 Z1067 117),(R Z4859 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2071 104),(R Z5452 u91 91),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u53 Z2810 53),(R (R Z6446 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4106,(R Z7600 u95 95),(R u68 Z372 68)⟩,⟨(R u90 Z1331 90),(R Z4959 u91 91),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2230,(R (R Z5561 u45 45) u109 109),Z2230,Z2230⟩,⟨Z2999,Z6754,Z2999,Z2999⟩⟩,⟨⟨Z599,Z4416,(R Z7815 u47 47),Z599⟩,⟨(R Z1574 u32 32),(R (R Z5088 u86 86) u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2454,(R (R Z5789 u45 45) u109 109),Z2454,Z2454⟩,⟨Z3357,(R Z6928 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,Z7191,(R u65 Z27 65)⟩,⟨(R Z885 u26 26),(R (R Z4757 u78 78) u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5258,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2718 u124 124),Z6074,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3866,(R (R Z7410 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1146,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z5479 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2848 117),(R Z6581 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4166 u86 86),(R Z7655 u95 95),(R u65 Z430 65)⟩,⟨Z1363,Z4991,Z1363,Z1363⟩,⟨Z2249,Z5586,Z2249,Z2249⟩,⟨Z3072,(R Z6790 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z657,(R Z4579 u124 124),Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z5111 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u104 Z2498 104),(R (R Z5817 u45 45) u109 109),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3425,(R Z6978 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3727,Z7238,Z88⟩,⟨Z966,(R (R Z4803 u78 78) u91 91),Z966,Z966⟩,⟨Z1977,(R (R Z5288 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R Z6218 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z3895 u78 78),(R (R Z7482 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1181 u95 95),(R Z4897 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2175,(R Z5497 u91 91),Z2175,Z2175⟩,⟨(R u57 Z2921 57),(R (R Z6685 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z515,Z4234,(R (R (R Z7704 u64 64) u95 95) u128 128),Z515⟩,⟨Z1469,Z5025,Z1469,Z1469⟩,⟨Z2281,Z5707,Z2281,Z2281⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6839 u95 95),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z713,(R (R Z4641 u45 45) u109 109),Z713,Z713⟩,⟨Z1760,(R Z5161 u86 86),Z1760,Z1760⟩,⟨Z2602,(R (R Z5833 u45 45) u109 109),Z2602,Z2602⟩,⟨Z3501,(R (R Z7031 u46 46) u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u68 Z1002 68),(R Z4822 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2014,Z5309,Z2014,Z2014⟩,⟨(R u53 Z2759 53),Z6330,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z329,(R (R Z4038 u78 78) u124 124),(R Z7558 u47 47),Z329⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4922 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2210 u47 47),(R (R Z5534 u45 45) u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2943 121),Z6720,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4354 u91 91),(R (R Z7763 u46 46) u47 47),(R u4 Z560 4)⟩,⟨Z1510,Z5049,Z1510,Z1510⟩,⟨(R Z2400 u78 78),(R (R Z5762 u45 45) u109 109),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R (R Z6882 u47 47) u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z752 u95 95),(R Z4682 u124 124),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1814,(R (R Z5184 u86 86) u124 124),Z1814,Z1814⟩,⟨Z2657,(R Z5861 u124 124),Z2657,Z2657⟩,⟨Z3575,(R Z7079 u47 47),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3639,(R (R Z7166 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u96 Z794 96),(R Z4741 u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u68 Z1864 68),Z5224,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,Z6010,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z174 68),Z3832,Z7360,(R u68 Z174 68)⟩,⟨Z1087,(R Z4866 u78 78),Z1087,Z1087⟩,⟨(R u104 Z2077 104),(R (R (R Z5456 u45 45) u91 91) u109 109),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u53 Z2820 53),(R Z6478 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4118,Z7610,(R u104 (R u68 Z379 68) 104)⟩,⟨(R u90 Z1337 90),(R Z4964 u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2235,(R (R Z5565 u45 45) u109 109),Z2235,Z2235⟩,⟨(R u57 Z3003 57),Z6764,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4498,(R (R Z7827 u46 46) u47 47),(R Z621 u45 45)⟩,⟨(R u96 Z1649 96),(R (R Z5095 u86 86) u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R Z5793 u45 45) u109 109) u124 124),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3376,(R Z6937 u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z7199 u47 47),(R u65 Z31 65)⟩,⟨(R Z913 u86 86),(R (R Z4761 u78 78) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 Z1952 104),Z5268,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2725 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z228,Z3875,(R (R Z7443 u64 64) u128 128),Z228⟩,⟨Z1156,(R (R (R Z4882 u45 45) u78 78) u109 109),Z1156,Z1156⟩,⟨Z2145,(R (R (R Z5483 u45 45) u91 91) u109 109),Z2145,Z2145⟩,⟨(R Z2881 u64 64),(R (R (R Z6600 u64 64) u95 95) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z447,(R Z4188 u86 86),Z7665,Z447⟩,⟨Z1403,Z5007,Z1403,Z1403⟩,⟨Z2259,(R (R Z5680 u45 45) u109 109),Z2259,Z2259⟩,⟨Z3076,(R (R Z6805 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z664,Z4599,Z664,Z664⟩,⟨Z1726,(R Z5129 u86 86),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5821 u45 45) u109 109),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3441,(R (R Z6991 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,(R Z7248 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R Z4807 u78 78) u91 91),Z970,Z970⟩,⟨(R (R Z2001 u40 40) u47 47),Z5293,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 Z2747 117),(R (R Z6232 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z302,(R Z3984 u78 78),(R (R Z7488 u64 64) u128 128),Z302⟩,⟨Z1198,(R (R Z4901 u78 78) u124 124),Z1198,Z1198⟩,⟨Z2180,(R Z5504 u91 91),Z2180,Z2180⟩,⟨(R u121 Z2930 121),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z532,Z4248,(R (R (R Z7731 u47 47) u64 64) u128 128),Z532⟩,⟨Z1473,(R (R Z5030 u45 45) u109 109),Z1473,Z1473⟩,⟨(R Z2292 u124 124),Z5724,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3206 u128 128),(R (R Z6847 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z722,(R (R Z4645 u45 45) u109 109),Z722,Z722⟩,⟨Z1765,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1765,Z1765⟩,⟨Z2610,(R (R Z5837 u45 45) u109 109),Z2610,Z2610⟩,⟨Z3531,(R (R Z7036 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3791,Z7297,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z4840 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 Z2057 104),(R Z5420 u91 91),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u53 Z2763 53),(R (R Z6348 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R Z4048 u78 78),Z7567,Z334⟩,⟨(R u121 Z1280 121),Z4928,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2215 u47 47),Z5542,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4363 u91 91),(R (R Z7773 u47 47) u95 95),(R u4 Z566 4)⟩,⟨(R u90 Z1533 90),(R Z5054 u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2435,(R (R Z5766 u45 45) u109 109),Z2435,Z2435⟩,⟨Z3317,Z6901,Z3317,Z3317⟩⟩,⟨⟨(R Z756 u95 95),Z4692,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1818,(R (R Z5190 u86 86) u124 124),Z1818,Z1818⟩,⟨Z2661,(R Z5866 u124 124),Z2661,Z2661⟩,⟨Z3582,(R Z7114 u46 46),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7172 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z811,(R Z4745 u78 78),Z811,Z811⟩,⟨(R u117 Z1900 117),Z5229,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2698,(R (R Z6028 u64 64) u128 128),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z186 1),Z3840,(R Z7368 u95 95),(R u1 Z186 1)⟩,⟨Z1098,(R Z4870 u78 78),Z1098,Z1098⟩,⟨(R u104 Z2081 104),(R (R (R Z5465 u45 45) u91 91) u109 109),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u117 Z2834 117),(R (R Z6492 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4130 u86 86) u91 91),Z7638,(R u1 Z398 1)⟩,⟨Z1342,Z4970,Z1342,Z1342⟩,⟨Z2239,(R Z5574 u124 124),Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z6774,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4522 u45 45) u109 109),(R (R Z7843 u46 46) u47 47),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5100 u86 86) u91 91),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u104 Z2482 104),Z5798,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3386,(R (R Z6945 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3713,Z7217,(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,(R (R (R Z4765 u78 78) u86 86) u124 124),Z940,Z940⟩,⟨(R u104 Z1962 104),(R (R Z5277 u45 45) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2732 53),(R Z6154 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,Z3879,(R (R Z7458 u47 47) u95 95),Z243⟩,⟨Z1165,(R Z4889 u78 78),Z1165,Z1165⟩,⟨(R Z2161 u46 46),(R (R (R Z5487 u45 45) u91 91) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u104 Z2895 104),(R Z6642 u47 47),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R Z464 u26 26),Z4200,(R (R Z7681 u64 64) u128 128),(R Z464 u26 26)⟩,⟨(R Z1419 u32 32),Z5012,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,(R (R Z5685 u45 45) u109 109),Z2267,Z2267⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6817 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4612 u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1736,(R Z5136 u86 86),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z5825 u45 45) u109 109) u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3458,(R Z7004 u95 95),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R (R Z7262 u47 47) u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4811 u78 78) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z2005 104),Z5298,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2751 117),(R Z6278 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z310,(R Z3996 u78 78),(R (R Z7511 u64 64) u128 128),Z310⟩,⟨(R u96 Z1216 96),(R (R Z4906 u86 86) u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2185,(R Z5508 u91 91),Z2185,Z2185⟩,⟨(R u121 Z2934 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4316 u91 91),(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z544 u91 91)⟩,⟨(R Z1495 u95 95),(R (R Z5034 u45 45) u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2386,(R (R (R Z5729 u45 45) u109 109) u124 124),Z2386,Z2386⟩,⟨Z3211,(R (R Z6862 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z735,Z4652,Z735,Z735⟩,⟨Z1789,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1789,Z1789⟩,⟨Z2634,Z5848,Z2634,Z2634⟩,⟨Z3538,Z7053,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3799,(R Z7304 u47 47),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R (R Z4846 u78 78) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2061 104),(R Z5424 u91 91),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2784 117),Z6394,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4064 u91 91),(R (R Z7577 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R u90 Z1320 90),(R Z4934 u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2220,(R (R Z5551 u45 45) u109 109),Z2220,Z2220⟩,⟨(R u57 Z2952 57),Z6740,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4382,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z581 68)⟩,⟨Z1566,(R Z5059 u86 86),Z1566,Z1566⟩,⟨Z2445,(R Z5776 u124 124),Z2445,Z2445⟩,⟨Z3335,Z6905,Z3335,Z3335⟩⟩,⟨⟨Z765,Z4708,Z765,Z765⟩,⟨(R u4 Z1833 4),(R Z5210 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z5871,Z2666,Z2666⟩,⟨Z3591,(R Z7125 u47 47),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z7184 u46 46),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4750 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),Z5234,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2713 u124 124),Z6046,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3860,(R (R Z7392 u46 46) u47 47),(R u65 Z207 65)⟩,⟨Z1129,(R Z4874 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2112 121),(R Z5474 u91 91),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2844 117),(R (R Z6532 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4142 u86 86),(R Z7648 u46 46),(R u65 Z422 65)⟩,⟨Z1347,Z4975,Z1347,Z1347⟩,⟨Z2243,Z5582,Z2243,Z2243⟩,⟨(R u121 Z3037 121),Z6781,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4563,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z651 u109 109)⟩,⟨(R u1 Z1663 1),(R Z5105 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2489 104),Z5809,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3417,(R Z6968 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,Z7230,(R u68 (R u65 Z62 65) 68)⟩,⟨Z947,(R (R (R Z4776 u45 45) u78 78) u109 109),Z947,Z947⟩,⟨(R u104 Z1966 104),Z5284,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2738 117),Z6174,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z251,Z3883,Z7466,Z251⟩,⟨(R Z1177 u95 95),(R Z4893 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2166,(R Z5493 u91 91),Z2166,Z2166⟩,⟨(R Z2907 u128 128),(R Z6673 u46 46),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4220,(R (R Z7687 u64 64) u128 128),(R Z488 u78 78)⟩,⟨Z1447,Z5019,Z1447,Z1447⟩,⟨Z2272,Z5701,Z2272,Z2272⟩,⟨Z3158,Z6827,Z3158,Z3158⟩⟩,⟨⟨Z707,(R (R Z4634 u45 45) u109 109),Z707,Z707⟩,⟨Z1749,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1749,Z1749⟩,⟨Z2581,(R (R (R Z5829 u45 45) u109 109) u124 124),Z2581,Z2581⟩,⟨Z3471,Z7014,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3776,(R (R Z7277 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u4 Z987 4),(R Z4816 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 Z2010 104),Z5303,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2755 53),Z6302,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z322,(R (R (R Z4018 u45 45) u78 78) u109 109),(R Z7528 u47 47),Z322⟩,⟨(R Z1231 u86 86),(R (R (R Z4913 u45 45) u86 86) u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2189,(R Z5529 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6715,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4344 u91 91),(R (R Z7753 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1499 u95 95),(R Z5044 u124 124),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2396 u78 78) u109 109),Z5745,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6877 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z742,Z4668,Z742,Z742⟩,⟨Z1803,(R Z5176 u86 86),Z1803,Z1803⟩,⟨Z2645,Z5856,Z2645,Z2645⟩,⟨Z3543,Z7071,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3809,(R Z7328 u46 46),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z4853 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z2066 104),(R Z5429 u91 91),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),Z4088,(R (R Z7587 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u90 Z1327 90),(R Z4955 u91 91),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2224,Z5557,Z2224,Z2224⟩,⟨(R u121 (R u90 Z2979 90) 121),Z6748,(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4398,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u68 Z589 68)⟩,⟨Z1570,(R Z5069 u86 86),Z1570,Z1570⟩,⟨(R Z2449 u109 109),Z5782,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3351,(R Z6914 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R Z779 u32 32),(R Z4728 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2671,Z5966,Z2671,Z2671⟩,⟨Z3596,Z7135,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R (R Z7151 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u96 Z790 96),(R Z4737 u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1860 68),(R (R Z5219 u91 91) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,(R Z5993 u95 95),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z171 68),Z3829,(R (R Z7352 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z4860 u45 45) u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2072 104),(R Z5453 u91 91),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u53 Z2817 53),Z6462,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4108,(R (R Z7601 u46 46) u95 95),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u90 Z1334 90),(R Z4960 u91 91),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2232,(R (R Z5562 u45 45) u109 109),Z2232,Z2232⟩,⟨(R u57 Z3000 57),(R Z6755 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z602,Z4418,(R (R (R Z7816 u47 47) u64 64) u128 128),Z602⟩,⟨(R u96 Z1643 96),(R (R Z5090 u86 86) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R Z5790 u45 45) u109 109),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,⟨Z3359,(R Z6929 u47 47),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7193 u95 95),(R u65 Z28 65)⟩,⟨(R u90 Z892 90),(R (R Z4758 u78 78) u86 86),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R Z1949 u46 46),(R (R Z5260 u45 45) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2721 53),(R Z6086 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3868,(R Z7414 u95 95),(R u65 Z218 65)⟩,⟨Z1151,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1151,Z1151⟩,⟨(R Z2131 u109 109),(R Z5480 u91 91),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2857,(R (R Z6586 u46 46) u95 95),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4178 u86 86) u124 124),(R (R Z7656 u46 46) u95 95),(R u65 Z431 65)⟩,⟨Z1365,(R (R Z4994 u45 45) u109 109),Z1365,Z1365⟩,⟨Z2254,(R (R Z5664 u45 45) u109 109),Z2254,Z2254⟩,⟨(R Z3073 u64 64),Z6791,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z658,Z4586,Z658,Z658⟩,⟨(R u65 Z1700 65),(R (R Z5112 u86 86) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),(R (R Z5818 u45 45) u109 109),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3427,(R Z6979 u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3729,(R Z7239 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4804 u78 78) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1990,(R (R (R Z5289 u45 45) u109 109) u124 124),Z1990,Z1990⟩,⟨(R u117 Z2743 117),(R Z6222 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z3963 u124 124),(R (R Z7483 u46 46) u47 47),(R (R Z280 u78 78) u86 86)⟩,⟨Z1182,(R (R Z4898 u78 78) u124 124),Z1182,Z1182⟩,⟨Z2176,(R Z5498 u91 91),Z2176,Z2176⟩,⟨(R u57 Z2922 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,Z4237,(R Z7709 u47 47),Z517⟩,⟨Z1470,(R Z5026 u124 124),Z1470,Z1470⟩,⟨(R Z2289 u124 124),(R (R Z5709 u45 45) u109 109),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3183 u46 46),(R Z6844 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z716,(R (R Z4642 u45 45) u109 109),Z716,Z716⟩,⟨Z1761,(R (R Z5162 u86 86) u124 124),Z1761,Z1761⟩,⟨Z2607,(R (R Z5834 u45 45) u109 109),Z2607,Z2607⟩,⟨Z3503,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R Z7290 u47 47),(R u4 Z154 4)⟩,⟨(R u68 Z1004 68),(R (R Z4823 u78 78) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2021,(R Z5310 u124 124),Z2021,Z2021⟩,⟨(R u53 Z2760 53),(R Z6334 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,(R (R Z4040 u78 78) u124 124),(R (R (R Z7563 u46 46) u64 64) u128 128),Z330⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4923,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2212 u47 47),(R Z5539 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2944 121),(R Z6722 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4358 u91 91) u124 124),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1520,Z5050,Z1520,Z1520⟩,⟨Z2432,(R (R Z5763 u45 45) u109 109),Z2432,Z2432⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z6883 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z753,(R Z4683 u124 124),Z753,Z753⟩,⟨Z1815,(R Z5185 u86 86),Z1815,Z1815⟩,⟨Z2658,Z5862,Z2658,Z2658⟩,⟨Z3577,(R (R Z7081 u64 64) u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R (R Z7167 u46 46) u47 47),(R u1 Z15 1)⟩,⟨(R u96 Z803 96),(R Z4742 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1871,Z5226,Z1871,Z1871⟩,⟨Z2692,(R Z6018 u47 47),Z2692,Z2692⟩⟩,⟨⟨Z175,Z3833,(R (R Z7361 u64 64) u128 128),Z175⟩,⟨Z1088,(R Z4867 u78 78),Z1088,Z1088⟩,⟨(R u104 Z2078 104),(R Z5462 u91 91),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u53 Z2821 53),(R Z6482 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,Z4120,(R (R Z7627 u46 46) u47 47),Z387⟩,⟨(R u90 Z1338 90),(R Z4965 u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2236,Z5570,Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z6767,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z637,(R Z4502 u124 124),(R (R (R Z7829 u46 46) u64 64) u128 128),Z637⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5096 u86 86) u91 91),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R Z5794 u45 45) u109 109),(R (R (R Z2479 u40 40) u47 47) u64 64),(R (R (R Z2479 u40 40) u47 47) u64 64)⟩,⟨Z3382,(R Z6942 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7200,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4762 u78 78) u86 86),Z917,Z917⟩,⟨(R u104 Z1954 104),(R (R Z5269 u45 45) u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2726 53),Z6106,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z236,Z3876,(R Z7449 u46 46),Z236⟩,⟨Z1158,(R Z4884 u78 78),Z1158,Z1158⟩,⟨Z2151,(R (R (R Z5484 u45 45) u91 91) u109 109),Z2151,Z2151⟩,⟨(R (R Z2883 u40 40) u64 64),Z6602,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z453,(R Z4194 u91 91),(R (R Z7666 u64 64) u128 128),Z453⟩,⟨Z1404,Z5008,Z1404,Z1404⟩,⟨Z2261,(R (R Z5682 u45 45) u109 109),Z2261,Z2261⟩,⟨(R Z3078 u64 64),Z6808,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z666,Z4600,Z666,Z666⟩,⟨Z1729,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5822 u45 45) u109 109),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,(R Z6997 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,(R Z7254 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4808 u78 78) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5294,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u117 Z2748 117),Z6234,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z303,(R (R Z3990 u78 78) u91 91),Z7499,Z303⟩,⟨(R Z1203 u32 32),(R (R Z4902 u78 78) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2181,(R Z5505 u91 91),Z2181,Z2181⟩,⟨(R u121 Z2931 121),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4250,(R (R Z7732 u64 64) u128 128),(R Z540 u91 91)⟩,⟨Z1479,(R (R Z5031 u45 45) u109 109),Z1479,Z1479⟩,⟨(R Z2293 u124 124),(R (R Z5725 u45 45) u109 109),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3207 u128 128),(R (R Z6852 u46 46) u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4646 u45 45) u109 109),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1782,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1782,Z1782⟩,⟨Z2611,Z5838,Z2611,Z2611⟩,⟨Z3533,Z7038,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3792,(R Z7298 u95 95),(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z4841 u45 45) u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z2058 104),(R Z5421 u91 91),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2780 117),Z6350,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4052 u86 86),(R Z7574 u46 46),(R u4 Z335 4)⟩,⟨(R u90 Z1315 90),(R (R Z4929 u45 45) u109 109),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2216,(R (R Z5543 u45 45) u109 109),Z2216,Z2216⟩,⟨(R u57 Z2948 57),Z6733,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4364 u91 91),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u68 Z574 68)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5055 u124 124),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2436,(R (R Z5767 u45 45) u109 109),Z2436,Z2436⟩,⟨Z3319,Z6902,Z3319,Z3319⟩⟩,⟨⟨(R Z757 u95 95),Z4694,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u4 Z1822 4),(R (R Z5191 u86 86) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,(R Z5867 u124 124),Z2662,Z2662⟩,⟨Z3585,Z7116,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,Z7173,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4746 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),Z5231,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2699,Z6034,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z193 1),Z3854,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u1 Z193 1)⟩,⟨Z1099,(R Z4871 u78 78),Z1099,Z1099⟩,⟨(R u104 Z2082 104),(R Z5468 u91 91),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u117 Z2835 117),(R Z6498 u95 95),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4132 u86 86) u91 91),(R Z7639 u46 46),(R u65 Z415 65)⟩,⟨Z1343,(R (R Z4971 u45 45) u109 109),Z1343,Z1343⟩,⟨Z2240,Z5575,Z2240,Z2240⟩,⟨(R u57 Z3014 57),(R Z6775 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4552,(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5101 u86 86) u91 91),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2484,Z5800,Z2484,Z2484⟩,⟨Z3390,(R (R Z6958 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3716,(R Z7218 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z941,(R (R Z4766 u78 78) u86 86),Z941,Z941⟩,⟨(R u104 Z1963 104),Z5278,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2735 53),(R (R Z6166 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3880,(R Z7459 u95 95),Z248⟩,⟨Z1167,(R Z4890 u78 78),Z1167,Z1167⟩,⟨(R Z2162 u46 46),(R Z5489 u91 91),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u104 Z2897 104),Z6646,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u90 Z469 90),Z4206,(R (R Z7682 u46 46) u47 47),(R u90 Z469 90)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5013 u45 45) u109 109),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2268,(R (R Z5686 u45 45) u109 109),Z2268,Z2268⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6818,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z678 u46 46),Z4620,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1738,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5826 u45 45) u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3465,(R (R Z7005 u46 46) u95 95),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3763,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u4 Z143 4)⟩,⟨(R u4 Z982 4),(R (R Z4812 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 Z2007 104),Z5299,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2752 117),(R (R Z6290 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z315,(R Z4002 u78 78),(R Z7518 u46 46),Z315⟩,⟨(R u96 Z1217 96),(R Z4907 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2186,Z5522,Z2186,Z2186⟩,⟨(R u121 Z2936 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4338 u45 45) u91 91) u109 109),Z7746,(R Z545 u91 91)⟩,⟨(R Z1496 u95 95),(R (R Z5035 u45 45) u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2388,(R (R Z5730 u45 45) u109 109),Z2388,Z2388⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6868 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z736,Z4656,Z736,Z736⟩,⟨Z1793,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1793,Z1793⟩,⟨Z2635,Z5852,Z2635,Z2635⟩,⟨Z3539,Z7058,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R (R Z7306 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1023,(R Z4847 u78 78),Z1023,Z1023⟩,⟨(R u104 Z2062 104),(R Z5425 u91 91),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2785 117),(R (R Z6398 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4068,Z7578,(R u4 Z346 4)⟩,⟨(R u90 Z1322 90),Z4935,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2221,Z5553,Z2221,Z2221⟩,⟨(R u57 Z2954 57),(R Z6744 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4390 u45 45) u109 109),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z583 68)⟩,⟨Z1567,(R Z5064 u86 86),Z1567,Z1567⟩,⟨Z2446,Z5778,Z2446,Z2446⟩,⟨Z3337,(R Z6908 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z767,Z4714,Z767,Z767⟩,⟨(R u4 Z1834 4),(R Z5211 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2667,Z5954,Z2667,Z2667⟩,⟨Z3593,(R (R Z7127 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7185 u47 47),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R (R Z5250 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2714 u124 124),Z6050,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1134,(R Z4875 u78 78),Z1134,Z1134⟩,⟨(R u121 Z2117 121),(R Z5476 u91 91),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2845 117),(R (R Z6565 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z7649 u47 47),(R u65 Z424 65)⟩,⟨Z1349,(R Z4976 u124 124),Z1349,Z1349⟩,⟨Z2245,Z5583,Z2245,Z2245⟩,⟨(R u121 Z3039 121),Z6783,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z653,Z4566,(R (R (R Z7851 u46 46) u64 64) u128 128),Z653⟩,⟨(R u1 Z1672 1),(R Z5106 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2491 104),Z5812,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3420,(R (R Z6970 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,Z7231,(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R (R Z4781 u78 78) u124 124),Z950,Z950⟩,⟨Z1968,(R (R Z5285 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z6182,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z254,Z3884,(R (R Z7467 u64 64) u128 128),Z254⟩,⟨Z1178,(R Z4894 u78 78),Z1178,Z1178⟩,⟨Z2169,(R Z5494 u91 91),Z2169,Z2169⟩,⟨(R u57 Z2914 57),(R Z6674 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z493,(R (R Z4222 u45 45) u109 109),(R Z7688 u95 95),Z493⟩,⟨Z1448,Z5020,Z1448,Z1448⟩,⟨Z2273,Z5704,Z2273,Z2273⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6828 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z708,(R (R Z4635 u45 45) u109 109),Z708,Z708⟩,⟨Z1750,(R Z5158 u86 86),Z1750,Z1750⟩,⟨Z2582,(R (R Z5830 u45 45) u109 109),Z2582,Z2582⟩,⟨Z3472,(R (R Z7015 u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3778,(R Z7283 u46 46),(R u4 Z147 4)⟩,⟨(R u4 Z989 4),(R Z4817 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z2011 104),Z5305,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u53 Z2756 53),Z6310,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z323,(R (R (R Z4020 u45 45) u78 78) u109 109),(R (R Z7530 u64 64) u128 128),Z323⟩,⟨Z1235,(R (R Z4918 u86 86) u124 124),Z1235,Z1235⟩,⟨Z2191,Z5530,Z2191,Z2191⟩,⟨(R u121 Z2940 121),Z6716,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4346 u91 91),(R Z7760 u47 47),(R u4 Z554 4)⟩,⟨Z1500,Z5045,Z1500,Z1500⟩,⟨(R (R Z2397 u78 78) u109 109),Z5748,(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨(R Z3237 u47 47),(R (R Z6878 u46 46) u47 47),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z744,Z4672,Z744,Z744⟩,⟨Z1805,(R Z5178 u86 86),Z1805,Z1805⟩,⟨Z2647,Z5858,Z2647,Z2647⟩,⟨Z3545,Z7072,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R (R Z7331 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1062 117),(R Z4855 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2067 104),(R Z5430 u91 91),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u53 Z2807 53),Z6422,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4090 u45 45) u109 109),(R Z7588 u95 95),(R u68 Z366 68)⟩,⟨(R u90 Z1328 90),(R Z4956 u91 91),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2225,Z5558,Z2225,Z2225⟩,⟨(R u121 Z2980 121),Z6749,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4406,(R (R Z7802 u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1571,(R (R Z5070 u86 86) u124 124),Z1571,Z1571⟩,⟨(R Z2450 u109 109),(R Z5783 u124 124),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3352,(R (R Z6916 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z780,Z4732,Z780,Z780⟩,⟨(R u68 Z1853 68),(R Z5215 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2672,Z5970,Z2672,Z2672⟩,⟨Z3606,(R (R Z7136 u64 64) u128 128),Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34499 ok34499)
