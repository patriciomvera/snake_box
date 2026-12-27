import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s25981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138547525812229) (lf 90117) (lf 90117)) (node (lf 3959775267) (lf 9298185932829023305780) (lf 3959775267) (lf 3959775267)) (node (lf 14698569875) (lf 1044959918857977888) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367650955440) (lf 114362497499206) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2885787659) (lf 139646903238710) (lf 2885787659) (lf 2885787659)) (node (lf 16174686353) (lf 9150548933142830039098) (lf 16174686353) (lf 16174686353)) (node (lf 1126020867820175514) (lf 1022435876628267088) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 13872496543863466164312)) (node (node (lf 3825410071) (lf 1117015861816655968) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 9298194958719975735382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 7231862348601457147924) (lf 1876195) (lf 1876195)) (lf 3326229)) (node (node (lf 15100813465) (lf 9298122878036193493036) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 16845471756) (lf 5436416069) (lf 5436416069)) (node (lf 909355) (lf 1044925280483246116) (lf 909355) (lf 909355)) (lf 3211609))) (node (node (node (lf 1597587) (lf 1116987274514333740) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 119852807864374) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106587207) (lf 1044959919260631078) (lf 48934106587207) (lf 48934106587207)) (lf 2023651)) (node (node (lf 2214731791) (lf 1135009369605242938) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 9150611983537613340730) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980353243) (lf 78074720927756) (lf 16980353243) (lf 16980353243)) (lf 1024123)) (node (node (lf 14563942553) (lf 1144039658604183652) (lf 14563942553) (lf 14563942553)) (node (lf 4228341815) (lf 9150666044325327929434) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 5903651740395191353366) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375405)) (node (node (lf 55528894341157) (lf 9371981911925203976236) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1022407285298987028) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 882802288551755824) (lf 2056363) (lf 2056363)) (lf 3457381))) (node (node (node (lf 581639) (lf 1026919677798285319) (lf 581639) (lf 581639)) (node (lf 1062944631225090188) (lf 1117012562409111606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108004270019068054) (lf 12348842040) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1024117)) (node (node (lf 11879587985) (lf 136347495546887) (lf 11879587985) (lf 11879587985)) (node (lf 1098977826827436180) (lf 1080983764853276750) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523571279) (lf 114358605185036) (lf 8523571279) (lf 8523571279)) (lf 139105000128748)) (node (node (lf 10805747853) (lf 1144052852743716988) (lf 10805747853) (lf 10805747853)) (node (lf 104465954111648) (lf 9298240000213807661152) (lf 104465954111648) (lf 104465954111648)) (node (lf 66527500755045) (lf 127553416003606) (lf 66527500755045) (lf 66527500755045)) (lf 3227961)) (node (node (lf 1368103) (lf 7896044232040197341236) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802430476) (lf 1022408384944848918) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16175177901) (lf 114361557975096) (lf 16175177901) (lf 16175177901)) (lf 3482023))) (node (node (node (lf 1384583) (lf 117656670355510) (lf 1384583) (lf 1384583)) (node (lf 62125695672361) (lf 1135043453861691446) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762043081) (lf 936853182742134846) (lf 136903762043081) (lf 136903762043081)) (lf 8523800679)) (node (node (lf 14161207443) (lf 1144031962157006934) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 1144046255204073550) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287299617) (lf 104463134605326) (lf 53332287299617) (lf 53332287299617)) (lf 3178761)) (node (node (lf 270359) (lf 1008900880973873196) (lf 270359) (lf 270359)) (node (lf 125357748953220) (lf 1022395190134030348) (lf 125357748953220) (lf 125357748953220)) (node (lf 136904835899593) (lf 107762877497376) (lf 136904835899593) (lf 136904835899593)) (lf 3375437)) (node (node (lf 3825606697) (lf 9150548929844295155764) (lf 3825606697) (lf 3825606697)) (node (lf 132506252353681) (lf 124804905009178) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089199) (lf 15570108476) (lf 2089199) (lf 2089199)) (lf 3375485)))) (node (node (node (node (lf 286739) (lf 837764097616855084) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 9371981916323250487348) (lf 11611234467) (lf 11611234467)) (node (lf 5973368853) (lf 1022418281489170468) (lf 5973368853) (lf 5973368853)) (node (lf 974947) (lf 118761215164496) (lf 974947) (lf 974947))) (node (node (lf 13624254603) (lf 963872583764852794) (lf 13624254603) (lf 13624254603)) (node (lf 3557187619) (lf 8412697184591615311930) (lf 3557187619) (lf 3557187619)) (node (lf 6510321755) (lf 15235416144) (lf 6510321755) (lf 6510321755)) (lf 136905775456473)) (node (node (lf 5972893717) (lf 1144037459580928096) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998078618) (lf 9298276023513268551766) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876069) (lf 7231952420594004721684) (lf 1876069) (lf 1876069)) (lf 3326231)) (node (node (lf 15100813465) (lf 8855419034664868462636) (lf 15100813465) (lf 15100813465)) (node (lf 7047094345) (lf 1022405085873045518) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 104464611000356) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067))) (node (node (node (lf 106501) (lf 1144008871808172039) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 136347495546934) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 1022424879364341808) (lf 48934106488855) (lf 48934106488855)) (lf 2056403)) (node (node (lf 3288473613) (lf 117656804573262) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 9298239979323086733370) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510305359) (lf 87970325725196) (lf 6510305359) (lf 6510305359)) (lf 2072827)) (node (node (lf 12550627475) (lf 1144040758115811430) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 9372063002007264231514) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 90170020102166) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 88255274414894044026257412) (lf 9372062976718496792620) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14698504387) (lf 124804502355988) (lf 14698504387) (lf 14698504387)) (node (lf 7584194661) (lf 114361021104176) (lf 7584194661) (lf 7584194661)) (lf 3408231))) (node (node (node (lf 1630343) (lf 1080962875541815348) (lf 1630343) (lf 1630343)) (node (lf 11879637135) (lf 1035951066443415606) (lf 11879637135) (lf 11879637135)) (node (lf 1777753) (lf 124807320944700) (lf 1777753) (lf 1777753)) (lf 958517)) (node (node (lf 1204243) (lf 139646903238734) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 1026943867054456910) (lf 34638441930775) (lf 34638441930775)) (node (lf 712783) (lf 81373390077966) (lf 712783) (lf 712783)) (lf 2089087)) (node (node (lf 87971266199692) (lf 810742496161595436) (lf 87971266199692) (lf 87971266199692)) (node (lf 97322144410151951708749891) (lf 9372081019704308629600) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454227497) (lf 10335256602) (lf 62129454227497) (lf 62129454227497)) (lf 3391803)) (node (node (lf 10847144904496058220550) (lf 8855274923874838855732) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436465167) (lf 1022424877619511318) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 882809985133166652) (lf 1957999) (lf 1957999)) (lf 3473779))) (node (node (node (lf 1384581) (lf 119855827861558) (lf 1384581) (lf 1384581)) (node (lf 11216124826914660876304) (lf 981886979388588090) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1117015867454570696) (lf 15235268670) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 7986798647)) (node (node (lf 10182836929063844724740) (lf 1026940570868416602) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 8265123247394833252438) (lf 12416622761) (lf 12416622761)) (node (lf 123709890896033) (lf 8117504219226196017166) (lf 123709890896033) (lf 123709890896033)) (lf 3293449)) (node (node (lf 1812127759) (lf 8264979109117012951084) (lf 1812127759) (lf 1812127759)) (node (lf 98531217821732469624815622) (lf 1022407284762116108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 120957017227296) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457359)) (node (node (lf 11879653543) (lf 8412697181293080428596) (lf 11879653543) (lf 11879653543)) (node (lf 131956429430928) (lf 15234973722) (lf 131956429430928) (lf 131956429430928)) (node (lf 13577312605488510992464) (lf 8117504245614475083838) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 981879285692973100) (lf 1138823) (lf 1138823)) (node (lf 12550758563) (lf 9298276004821570879540) (lf 12550758563) (lf 12550758563)) (node (lf 6241853461) (lf 1044959919126413348) (lf 6241853461) (lf 6241853461)) (node (lf 679987) (lf 127558113624156) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1026922978548154426) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 9371927876426256826426) (lf 12148170899) (lf 12148170899)) (node (lf 8389369947) (lf 15235481688) (lf 8389369947) (lf 8389369947)) (lf 136904835801273)) (node (node (lf 10268893333) (lf 1035953267681312868) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 8855446081551400173658) (lf 33539064504365) (lf 33539064504365)) (node (lf 107598678076773038304280612) (lf 855765297222090772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195173)) (node (node (lf 3422871587) (lf 8412724198492798189612) (lf 3422871587) (lf 3422871587)) (node (lf 14564270279) (lf 1022425976594284558) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 101166210285606) (lf 1941707) (lf 1941707)) (lf 3539291))) (node (node (node (lf 1155205) (lf 837768490630152199) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 1008923970718318646) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748119) (lf 1022438073504071728) (lf 119311441748119) (lf 119311441748119)) (lf 1728691)) (node (node (lf 5436219409) (lf 123154362794062) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 981902372551442510) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523620439) (lf 7231952416195958210572) (lf 8523620439) (lf 8523620439)) (lf 2072701)) (node (node (lf 14698373275) (lf 1144046255673950320) (lf 14698373275) (lf 14698373275)) (node (lf 12819308721) (lf 9150612004428334268512) (lf 12819308721) (lf 12819308721)) (node (lf 128108608413863) (lf 990874387568099350) (lf 128108608413863) (lf 128108608413863)) (lf 3424565)) (node (node (lf 125906229436579) (lf 963869282075590708) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436383245) (lf 1022435872601735188) (lf 5436383245) (lf 5436383245)) (node (lf 8389501029) (lf 882806686598266936) (lf 8389501029) (lf 8389501029)) (lf 3359083))) (node (node (node (lf 335889) (lf 1135006071204577332) (lf 335889) (lf 335889)) (node (lf 12819161231) (lf 1144037459110920246) (lf 12819161231) (lf 12819161231)) (node (lf 6510288969) (lf 124808529051708) (lf 6510288969) (lf 6510288969)) (lf 16980549861)) (node (node (lf 1812127763) (lf 1008923973335646294) (lf 1812127763) (lf 1812127763)) (node (lf 93694038668630720082395158) (lf 1144037459110920270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321753) (lf 84671925010446) (lf 6510321753) (lf 6510321753)) (lf 140204511772862)) (node (node (lf 120956615032972) (lf 8855247897879028072492) (lf 120956615032972) (lf 120956615032972)) (node (lf 13624729795) (lf 9372063007504822370404) (lf 13624729795) (lf 13624729795)) (node (lf 108807456308923179341512744) (lf 7231862355198526914592) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178813)) (node (node (lf 1384489) (lf 981883680853704756) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 1022438071759241238) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 990899676335603772) (lf 8523735143) (lf 8523735143)) (lf 3309943))) (node (node (node (lf 1646737) (lf 125353251864630) (lf 1646737) (lf 1646737)) (node (lf 1450129) (lf 1080966172667134010) (lf 1450129) (lf 1450129)) (node (lf 9150593986187843141784) (lf 15235317828) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 16712130791)) (node (node (lf 5838921751) (lf 1135026961925505114) (lf 5838921751) (lf 5838921751)) (node (lf 16711622809) (lf 9371927891819419615318) (lf 16711622809) (lf 16711622809)) (node (lf 123709823844512) (lf 127552879132686) (lf 123709823844512) (lf 123709823844512)) (lf 3260685)) (node (node (lf 221199) (lf 9371783753541599313964) (lf 221199) (lf 221199)) (node (lf 963880284776317062) (lf 124803965485068) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579047833768) (lf 7231952429390097743908) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260753)) (node (node (lf 12416524453) (lf 8412724202890844700724) (lf 12416524453) (lf 12416524453)) (node (lf 712787) (lf 1022418281220735008) (lf 712787) (lf 712787)) (node (lf 13577312604388730732592) (lf 120959030493246) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 1035922481221517356) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 1008908577555300406) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262711205908) (lf 1022418281623388198) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 2007267)) (node (node (lf 11611021453) (lf 1080966174076698682) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 9150593969139103825978) (lf 1482805) (lf 1482805)) (node (lf 8389402717) (lf 15235514460) (lf 8389402717) (lf 8389402717)) (lf 9187586568371679461560)) (node (node (lf 10805780629) (lf 1117018059967332359) (lf 10805780629) (lf 10805780629)) (node (lf 1423171021246464044) (lf 9150612001129799385178) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 128108474179749) (lf 107762072190996) (lf 128108474179749) (lf 128108474179749)) (lf 3162407)) (node (node (lf 12013854883) (lf 9298167914032467279916) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 15234875406) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 104464745218086) (lf 1958091) (lf 1958091)) (lf 3514795))) (node (node (node (lf 1105927) (lf 981883683739484212) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 1144031961552699446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118211661586583) (lf 1022421581366280248) (lf 118211661586583) (lf 118211661586583)) (lf 8121131109)) (node (node (lf 14026940559) (lf 131950321729614) (lf 14026940559) (lf 14026940559)) (node (lf 828761849185206420) (lf 1117010363385823310) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1040481) (lf 104463000387596) (lf 1040481) (lf 1040481)) (lf 14020088513050138345532)) (node (node (lf 14832378011) (lf 1135043454599921784) (lf 14832378011) (lf 14832378011)) (node (lf 104465954111648) (lf 9150621011627589025888) (lf 104465954111648) (lf 104465954111648)) (node (lf 9076843046387410583718) (lf 108861718052886) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408183)) (node (node (lf 8412490009117514285188) (lf 1116991671687888948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249052440094292082700) (lf 16845537300) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8389500973) (lf 7969876246530466807864) (lf 8389500973) (lf 8389500973)) (lf 3375473))) (node (node (node (lf 79791760605869320014184452) (lf 1144013270459334708) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1071961176731369614) (lf 1135033558256894006) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 103972048137830297584074776) (lf 127558583386172) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 8523817079)) (node (node (lf 12013707411) (lf 1135024762902249558) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 1080990361923141710) (lf 1515577) (lf 1515577)) (node (lf 6510223393) (lf 96766553096206) (lf 6510223393) (lf 6510223393)) (lf 3260675)) (node (node (lf 4228128795) (lf 837764092583657516) (lf 4228128795) (lf 4228128795)) (node (lf 125907571876035) (lf 9372081023002843512934) (lf 125907571876035) (lf 125907571876035)) (node (lf 136905372803303) (lf 101165807632416) (lf 136905372803303) (lf 136905372803303)) (lf 3490115)) (node (node (lf 7046766631) (lf 1144013269854961716) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 16845553686) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 13288128572) (lf 17114734831) (lf 17114734831)) (lf 3449251))) (node (node (node (lf 7379454317793767374980) (lf 131950455947318) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686289) (lf 8043744288718243676218) (lf 11879686289) (lf 11879686289)) (node (lf 6107521051) (lf 1022438074980466758) (lf 6107521051) (lf 6107521051)) (lf 16577781975)) (node (node (lf 117657945956486) (lf 1026943867054456839) (lf 117657945956486) (lf 117657945956486)) (node (lf 33539064487963) (lf 9150593984532266614870) (lf 33539064487963) (lf 33539064487963)) (node (lf 827491) (lf 87970862596116) (lf 827491) (lf 827491)) (lf 3195157)) (node (node (lf 516119) (lf 1080958476085739564) (lf 516119) (lf 516119)) (node (lf 4899528773) (lf 1022431474018287628) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 8560118002699601379364) (lf 893003) (lf 893003)) (lf 3473749)) (node (node (lf 15637881001) (lf 9371954894725486215220) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 1022425977802244128) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587536) (lf 114362363281476) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 810742499852582956) (lf 155655) (lf 155655)) (node (lf 3959775243) (lf 9371972909123995729972) (lf 3959775243) (lf 3959775243)) (node (lf 981902380672499858) (lf 15235022880) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085497268139327664) (lf 118760544075846) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 9597722763) (lf 139647037456438) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298122885732774887482) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 1022438075651555408) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 13872496543863466164280)) (node (node (lf 5972893719) (lf 1117015861950873696) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 9150666042126304673878) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892579) (lf 91269397528596) (lf 1892579) (lf 1892579)) (lf 3162391)) (node (node (lf 1319057) (lf 9371909854331165917228) (lf 1319057) (lf 1319057)) (node (lf 5973286981) (lf 1022398488803180558) (lf 5973286981) (lf 5973286981)) (node (lf 811083) (lf 11006345252) (lf 811083) (lf 811083)) (lf 3277145))) (node (node (node (lf 1597603) (lf 1135001673023848492) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 123151745400886) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973401671) (lf 15235072038) (lf 5973401671) (lf 5973401671)) (lf 2023635)) (node (node (lf 3288473615) (lf 1144016568860000314) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 9298185936127558189114) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980386013) (lf 6789068428839538032652) (lf 16980386013) (lf 16980386013)) (lf 1040507)) (node (node (lf 14564139161) (lf 1144039658738401380) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 9298239996915272777818) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 84672461881366) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3440941)) (node (node (lf 88253503491431971867082756) (lf 9298239971626505338924) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 647243) (lf 1022408384810631188) (lf 647243) (lf 647243)) (node (lf 1663147) (lf 11811651632) (lf 1663147) (lf 1663147)) (lf 3506533))) (node (node (node (lf 1171591) (lf 1026919680147488820) (lf 1171591) (lf 1171591)) (node (lf 1062946280693858444) (lf 1135026961187029046) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076770979996205891734) (lf 15235219512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389566517)) (node (node (lf 14027071633) (lf 136348502523982) (lf 14027071633) (lf 14027071633)) (node (lf 1098979476296204436) (lf 1117012562409111630) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 745551) (lf 118756651761676) (lf 745551) (lf 745551)) (lf 139105000128732)) (node (node (lf 14832378005) (lf 1144052852273938439) (lf 14832378005) (lf 14832378005)) (node (lf 12349472928) (lf 9372026976508780085344) (lf 12349472928) (lf 12349472928)) (node (lf 57731273498697) (lf 87971265249306) (lf 57731273498697) (lf 57731273498697)) (lf 3277113)) (node (node (lf 30239321546787) (lf 8043618184630142189620) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436465223) (lf 1022418280549646358) (lf 5436465223) (lf 5436465223)) (node (lf 16980484325) (lf 8117540271112959230008) (lf 16980484325) (lf 16980484325)) (lf 3359091))) (node (node (node (lf 1646727) (lf 119852807667717) (lf 1646727) (lf 1646727)) (node (lf 62125695672337) (lf 1144050653250650166) (lf 62125695672337) (lf 62125695672337)) (node (lf 136903762043033) (lf 972881979761164350) (lf 136903762043033) (lf 136903762043033)) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 1008926172224684122) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 1135043453861691470) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944727638820388896) (lf 8117450176030667472910) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211529)) (node (node (lf 4228128783) (lf 1080958476085542956) (lf 4228128783) (lf 4228128783)) (node (lf 1630279) (lf 1022399588180606988) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 108862389141536) (lf 136904835899561) (lf 136904835899561)) (lf 3440973)) (node (node (lf 7046832169) (lf 9298122882434240004148) (lf 7046832169) (lf 7046832169)) (node (lf 131956429430984) (lf 1022421579353014298) (lf 131956429430984) (lf 131956429430984)) (node (lf 1974385) (lf 8117450202418946539582) (lf 1974385) (lf 1974385)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94566926106668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 9150666023434607001652) (lf 12550774955) (lf 12550774955)) (node (lf 6241804357) (lf 124805576097828) (lf 6241804357) (lf 6241804357)) (node (lf 974931) (lf 120960238452816) (lf 974931) (lf 974931))) (node (node (lf 10403045515) (lf 963872583899070522) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 8855419042361449857082) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 16846028880) (lf 6510321755) (lf 6510321755)) (lf 136905775325369)) (node (node (lf 3825475609) (lf 1144037459110920199) (lf 3825475609) (lf 3825475609)) (node (lf 1126004372998013082) (lf 9372081014206750490710) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 59930430971941) (lf 7969822183543728963604) (lf 59930430971941) (lf 59930430971941)) (lf 3211553)) (node (node (lf 15100813457) (lf 9150566939844758159404) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 1022408384407977998) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 7674728330355460833316) (lf 1958125) (lf 1958125)) (lf 3440987))) (node (node (node (lf 172037) (lf 1144008872412823596) (lf 172037) (lf 172037)) (node (lf 90673421184014633310388236) (lf 138546787237942) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5839052823) (lf 1022431476434206768) (lf 5839052823) (lf 5839052823)) (lf 2056371)) (node (node (lf 5435957261) (lf 119855693643854) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 9372026955618059157562) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523620443) (lf 6789140486433576091660) (lf 8523620443) (lf 8523620443)) (lf 2089211)) (node (node (lf 14698111123) (lf 1144040758250029158) (lf 14698111123) (lf 14698111123)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 91269531746326) (lf 57731273252903) (lf 57731273252903)) (lf 3244337)) (node (node (lf 88255274414894044227608580) (lf 9372080991117006307372) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504331) (lf 1130511268542185492) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 118759067680816) (lf 8389533805) (lf 8389533805)) (lf 3424615))) (node (node (node (lf 335879) (lf 1116991672560844852) (lf 335879) (lf 335879)) (node (lf 16040468647) (lf 1080987063388209206) (lf 16040468647) (lf 16040468647)) (node (lf 6510288983) (lf 124807723647036) (lf 6510288983) (lf 6510288983)) (lf 16980582645)) (node (node (lf 1543675923) (lf 139646433083399) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1080987063388209230) (lf 31339772698647) (lf 31339772698647)) (node (lf 1040471) (lf 5903633721598635327502) (lf 1040471) (lf 1040471)) (lf 14093884496544902529086)) (node (node (lf 990879889287708812) (lf 8043591158634331406380) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 13356277955) (lf 9371981942711529554020) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 104463939911706) (lf 66527500738633) (lf 66527500738633)) (lf 3440955)) (node (node (lf 88859811120682653817520134) (lf 9150422829054728552500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214727) (lf 1022425977131155478) (lf 5302214727) (lf 5302214727)) (node (lf 7584211047) (lf 990896377800671292) (lf 7584211047) (lf 7584211047)) (lf 3506547))) (node (node (node (lf 1646725) (lf 123154228576310) (lf 1646725) (lf 1646725)) (node (lf 1450157) (lf 1008908577555464250) (lf 1450157) (lf 1450157)) (node (lf 1008925627905540248) (lf 16845881406) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 7986667575)) (node (node (lf 12147925139) (lf 1080983766262743130) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 8855419057754612645974) (lf 12416622745) (lf 12416622745)) (node (lf 123709622460577) (lf 114358739402766) (lf 123709622460577) (lf 123709622460577)) (lf 3326217)) (node (node (lf 4228079639) (lf 8412553061706957799468) (lf 4228079639) (lf 4228079639)) (node (lf 98531217821735768226848774) (lf 1022408384273760268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579048063144) (lf 127554087092256) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178833)) (node (node (lf 12416524455) (lf 8855419039062914973748) (lf 12416524455) (lf 12416524455)) (node (lf 1080987069898621072) (lf 1022407286104293408) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510992432) (lf 114361960628286) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 1008900883457245228) (lf 1204359) (lf 1204359)) (node (lf 12550758539) (lf 9372062981116543303732) (lf 12550758539) (lf 12550758539)) (node (lf 5973254165) (lf 15235055652) (lf 5973254165) (lf 5973254165)) (lf 111830139851395718072385586)) (node (node (lf 3020038157) (lf 1026922978682372154) (lf 3020038157) (lf 3020038157)) (node (lf 12550824099) (lf 8412724206189379584058) (lf 12550824099) (lf 12550824099)) (node (lf 8389369947) (lf 16846094424) (lf 8389369947) (lf 8389369947)) (lf 1121531563521933528)) (node (node (lf 10805780631) (lf 1080989263820882020) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 9150593986731289870426) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076771388835266596) (lf 9932603412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227941)) (node (node (lf 87650737709102135901454371) (lf 8486511174787770613804) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012103) (lf 1022431474152505358) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 990883183661121574) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 1220741) (lf 98964972617780) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 1080981565829988406) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804250415303) (lf 1044959919931719728) (lf 135804250415303) (lf 135804250415303)) (lf 9224480056518695862450)) (node (node (lf 9731956877) (lf 125353251864654) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 1008923970718318670) (lf 134702591025317) (lf 134702591025317)) (node (lf 794711) (lf 101164465455116) (lf 794711) (lf 794711)) (lf 14020088513050675347548)) (node (node (lf 981886983751221386) (lf 1144046255204073479) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308705) (lf 9298185957018279116896) (lf 12819308705) (lf 12819308705)) (node (lf 135805189808295) (lf 10066821142) (lf 135805189808295) (lf 135805189808295)) (lf 3473717)) (node (node (lf 125905692598437) (lf 981883680853508148) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241787917) (lf 1022438071625023508) (lf 6241787917) (lf 6241787917)) (node (lf 893029) (lf 972878680487854136) (lf 893029) (lf 893029)) (lf 3457387))) (node (node (node (lf 598033) (lf 1144013269854748677) (lf 598033) (lf 598033)) (node (lf 855780697633505422) (lf 1117018059967332406) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8120967257) (lf 118753900298300) (lf 8120967257) (lf 8120967257)) (lf 16980549813)) (node (node (lf 3422773267) (lf 1026938369496236039) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 1035953265466703950) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321697) (lf 87970459942926) (lf 6510321697) (lf 6510321697)) (lf 140204511707326)) (node (node (lf 120957017686156) (lf 9150395803058917769260) (lf 120957017686156) (lf 120957017686156)) (node (lf 14161600707) (lf 9372081021903331885156) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 90170691190816) (lf 132506789404901) (lf 132506789404901)) (lf 3244349)) (node (node (lf 2751782949) (lf 1008905279020580916) (lf 2751782949) (lf 2751782949)) (node (lf 6510223439) (lf 1044959918186889238) (lf 6510223439) (lf 6510223439)) (node (lf 7449927759) (lf 1044942872669356092) (lf 7449927759) (lf 7449927759)) (lf 3375481))) (node (node (node (lf 1384601) (lf 126452763508790) (lf 1384601) (lf 1384601)) (node (lf 1974449) (lf 1116994970222968890) (lf 1974449) (lf 1974449)) (node (lf 1117015867454455960) (lf 16845930564) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 16712130775)) (node (node (lf 84023517546404981246148614) (lf 1144034161046044762) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1116994424494424216) (lf 8412724221582542372950) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709823778976) (lf 82473304375316) (lf 123709823778976) (lf 123709823778976)) (lf 3293453)) (node (node (lf 516123) (lf 981879282807193644) (lf 516123) (lf 516123)) (node (lf 1035937878814244998) (lf 1022421578413490188) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052578913616040) (lf 7674674287159932289060) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342673)) (node (node (lf 15637749925) (lf 8855446060660679245876) (lf 15637749925) (lf 15637749925)) (node (lf 745555) (lf 87967574491168) (lf 745555) (lf 745555)) (node (lf 132507192074449) (lf 127556100358206) (lf 132507192074449) (lf 132507192074449)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 1035922481355735084) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 1135009369000722486) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262308438036) (lf 124805710315558) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 2007251)) (node (node (lf 774698310208405636) (lf 1080966174210916410) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579237) (lf 9298167921729048674362) (lf 31339638579237) (lf 31339638579237)) (node (lf 1024093) (lf 16846127196) (lf 1024093) (lf 1024093)) (lf 1121531562716496056)) (node (node (lf 12416393365) (lf 1135032458745249797) (lf 12416393365) (lf 12416393365)) (node (lf 1423205656064114740) (lf 9298185953719744233562) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 130307497435301) (lf 114359142055956) (lf 130307497435301) (lf 130307497435301)) (lf 3227943)) (node (node (lf 8338730055520019054755) (lf 9371954890327439704108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 16845488142) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 108862791794726) (lf 1958059) (lf 1958059)) (lf 3375461))) (node (node (node (lf 122887) (lf 1008905281503756340) (lf 122887) (lf 122887)) (node (lf 1062946280693907620) (lf 1008926169741606966) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804116066455) (lf 882806688678707256) (lf 135804116066455) (lf 135804116066455)) (lf 991349)) (node (node (lf 10805715085) (lf 131948912164871) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 1135024762163740750) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107619407) (lf 7674728317161321299980) (lf 6107619407) (lf 6107619407)) (lf 114852565098911132447113276)) (node (node (lf 10403094669) (lf 1144050653720461432) (lf 10403094669) (lf 10403094669)) (node (lf 12752191664) (lf 9298194964217533874272) (lf 12752191664) (lf 12752191664)) (node (lf 9076870067985174806694) (lf 114359276273686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567)) (node (node (lf 8412526037914533249156) (lf 1135006070465806388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124497688330010636) (lf 1022401787874983958) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 892973) (lf 8117450199120411656248) (lf 892973) (lf 892973)) (lf 3408241))) (node (node (node (lf 1106053) (lf 102263507337270) (lf 1106053) (lf 1106053)) (node (lf 1071961176731336846) (lf 1144040757645852726) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 123709622509769) (lf 811068) (lf 123709622509769) (lf 123709622509769)) (lf 8121147495)) (node (node (lf 14161191059) (lf 1144031961552699397) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 1117019159478976590) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555800657) (lf 101164599672846) (lf 53332555800657) (lf 53332555800657)) (lf 3416479)) (node (node (lf 270363) (lf 94563234922540) (lf 270363) (lf 270363)) (node (lf 109964384813188) (lf 9372063014101892137072) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789404873) (lf 990879885126238240) (lf 132506789404873) (lf 132506789404873)) (lf 3162439)) (node (node (lf 3288670245) (lf 8043744285419708792884) (lf 3288670245) (lf 3288670245)) (node (lf 7584096337) (lf 1022405086678351898) (lf 7584096337) (lf 7584096337)) (node (lf 1974511) (lf 13959299132) (lf 1974511) (lf 1974511)) (lf 3473785))) (node (node (node (lf 1138699) (lf 136348368306230) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 8265105217603160948794) (lf 16174686381) (lf 16174686381)) (node (lf 104576584816600607743361050) (lf 1044959921408114758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2039929)) (node (node (lf 117657878806662) (lf 1026943869403299936) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064422427) (lf 9298167937122211463254) (lf 33539064422427) (lf 33539064422427)) (node (lf 843875) (lf 6789140490831622602772) (lf 843875) (lf 843875)) (lf 3227925)) (node (node (lf 1318945) (lf 1116987273641574444) (lf 1318945) (lf 1318945)) (node (lf 5436416071) (lf 1022438071088152588) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 101166076067876) (lf 892971) (lf 892971)) (lf 3490133)) (node (node (lf 1400875) (lf 8486529193584326639668) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1022431475360464928) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 118760409858116) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3539327))))) (node (node (node (node (node (lf 155659) (lf 810742499986800684) (lf 155659) (lf 155659)) (node (lf 10994520700901422022666) (lf 8855473082258443518004) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6241853523) (lf 16845635616) (lf 6241853523) (lf 6241853523)) (node (lf 974965) (lf 120959567364166) (lf 974965) (lf 974965))) (node (node (lf 10403029131) (lf 102263507501114) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 9371909862027747311674) (lf 3691421747) (lf 3691421747)) (node (lf 1126020317460381850) (lf 1044959922079203408) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 13872496543863466033208)) (node (node (lf 2214797333) (lf 1135030260460388448) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 9298239994716249522262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859779) (lf 96766955749396) (lf 1859779) (lf 1859779)) (lf 3211543)) (node (node (lf 15100813457) (lf 8265123224305089069100) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 1022399588314824718) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 7231979450987862016036) (lf 811051) (lf 811051)) (lf 3293529))) (node (node (node (lf 7158066364012550996100) (lf 1144008871808172037) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 125351037091894) (lf 33538124849165) (lf 33538124849165)) (node (lf 7986683991) (lf 16845684774) (lf 7986683991) (lf 7986683991)) (lf 2023603)) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 9371972912422530613306) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553499295962) (lf 81373255860236) (lf 138553499295962) (lf 138553499295962)) (lf 1007707)) (node (node (lf 1269787) (lf 1135033558861054054) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9372026973210245202010) (lf 8523341883) (lf 8523341883)) (node (lf 9003056068993060733092) (lf 87970996813846) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457325)) (node (node (lf 88255274378863047984037892) (lf 9372026947921477763116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 745547) (lf 1022413882368851988) (lf 745547) (lf 745547)) (node (lf 9224444023323630321834) (lf 104465416306736) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539301))) (node (node (node (lf 1237127) (lf 1035926879268028468) (lf 1237127) (lf 1237127)) (node (lf 11879669927) (lf 1144034160575987766) (lf 11879669927) (lf 11879669927)) (node (lf 1108004270018969750) (lf 16845832248) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 958565)) (node (node (lf 14027202705) (lf 138547391594574) (lf 14027202705) (lf 14027202705)) (node (lf 31339772796967) (lf 1135026961187029070) (lf 31339772796967) (lf 31339772796967)) (node (lf 1040475) (lf 120955675049996) (lf 1040475) (lf 1040475)) (lf 139105000063196)) (node (node (lf 14832377997) (lf 1144052852877934716) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 9298276029010826690656) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 96767358402586) (lf 66528037642343) (lf 66528037642343)) (lf 3309881)) (node (node (lf 56628540153895) (lf 8264979113515059462196) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523106831) (lf 82470016352278) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 120958627840056) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 1187973) (lf 119855693643830) (lf 1187973) (lf 1187973)) (node (lf 1369121227708629008) (lf 1144052852273938486) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 136904298930377) (lf 990896378270679102) (lf 136904298930377) (lf 136904298930377)) (lf 8523800631)) (node (node (lf 1220629) (lf 1008926172358901850) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 1144050653250650190) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709890961617) (lf 107761669537806) (lf 123709890961617) (lf 123709890961617)) (lf 3227913)) (node (node (lf 270351) (lf 1135001672419295276) (lf 270351) (lf 270351)) (node (lf 56630687948871) (lf 1022401787203895308) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 114359947362336) (lf 136905372803273) (lf 136905372803273)) (lf 3457357)) (node (node (lf 7046897705) (lf 9371909858729212428340) (lf 7046897705) (lf 7046897705)) (node (lf 123159329702032) (lf 1022431474957811738) (lf 123159329702032) (lf 123159329702032)) (node (lf 62129856913489) (lf 107764890763326) (lf 62129856913489) (lf 62129856913489)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 94567060324396) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 9298239976024551850036) (lf 1400995) (lf 1400995)) (node (lf 5570600981) (lf 1022424878559035428) (lf 5570600981) (lf 5570600981)) (node (lf 974899) (lf 127557308317776) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 981886982274367546) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 9150566947541339553850) (lf 12550840499) (lf 12550840499)) (node (lf 68725987057755) (lf 1022438076188426328) (lf 68725987057755) (lf 68725987057755)) (lf 136905641238745)) (node (node (lf 5972959257) (lf 1144037459715145824) (lf 5972959257) (lf 5972959257)) (node (lf 1126002723126591642) (lf 8412724223781565628506) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57731139018789) (lf 8117396136133673811988) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 2617548835) (lf 9298140892434703007788) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 1022413881966198798) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 107763145932836) (lf 1941731) (lf 1941731)) (lf 3473755))) (node (node (node (lf 303109) (lf 98964972421172) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 139646433083446) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511405016791359471638) (lf 972874283179769904) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1859795)) (node (node (lf 3288604689) (lf 119855827861582) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025196665124454420) (lf 9372062984415078187066) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 794715) (lf 90169349013516) (lf 794715) (lf 794715)) (lf 2056411)) (node (node (lf 12550627467) (lf 1135039056419192944) (lf 12550627467) (lf 12550627467)) (node (lf 2089151) (lf 8486529217773582450784) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798918) (lf 96767089967126) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 99517413499043) (lf 837768490630168628) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436432397) (lf 1022425976996937748) (lf 5436432397) (lf 5436432397)) (node (lf 925805) (lf 120958090969136) (lf 925805) (lf 925805)) (lf 3457383))) (node (node (node (lf 598023) (lf 1116991671687872519) (lf 598023) (lf 598023)) (node (lf 12819243151) (lf 1117015860944044086) (lf 12819243151) (lf 12819243151)) (node (lf 8120901719) (lf 124807857881148) (lf 8120901719) (lf 8120901719)) (lf 16712114405)) (node (node (lf 1812111379) (lf 139647037456462) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 1117015860944044110) (lf 34638307680295) (lf 34638307680295)) (node (lf 1040463) (lf 82472901722126) (lf 1040463) (lf 1040463)) (lf 140204511772910)) (node (node (lf 120957017735316) (lf 8264952087519248678956) (lf 120957017735316) (lf 120957017735316)) (node (lf 13624713411) (lf 9372026978707803340900) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738601) (lf 114359544709146) (lf 66527500738601) (lf 66527500738601)) (lf 3473723)) (node (node (lf 15503515811) (lf 9297996781644673400884) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 1022431474689376278) (lf 5302181903) (lf 5302181903)) (node (lf 8523751535) (lf 1044939574134423612) (lf 8523751535) (lf 8523751535)) (lf 3539315))) (node (node (node (lf 1253521) (lf 123151745204231) (lf 1253521) (lf 1253521)) (node (lf 16174686381) (lf 1026922976333381690) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454570648) (lf 1022431477776384068) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 113039213253971785714155574)) (node (node (lf 12147957909) (lf 1117012563281772634) (lf 12147957909) (lf 12147957909)) (node (lf 16711622837) (lf 9150566962934502342742) (lf 16711622837) (lf 16711622837)) (node (lf 123709823844560) (lf 118756785979406) (lf 123709823844560) (lf 123709823844560)) (lf 3195149)) (node (node (lf 221207) (lf 8855274919476792344620) (lf 221207) (lf 221207)) (node (lf 127008023060679) (lf 1022413881831981068) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855486620552901755048) (lf 96768029491236) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211601)) (node (node (lf 15637749927) (lf 9150566944242804670516) (lf 15637749927) (lf 15637749927)) (node (lf 1080987069898621072) (lf 1022408385615937568) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13577312605488510795824) (lf 8560262132181328658494) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 1026915281966759980) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 9372080995515052818484) (lf 1417261) (lf 1417261)) (node (lf 6241689621) (lf 16845668388) (lf 6241689621) (lf 6241689621)) (lf 2023669)) (node (node (lf 9887652990688889487364) (lf 1035930177802911802) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 8486511182484352008250) (lf 12550824083) (lf 12550824083)) (node (lf 794717) (lf 1044959922884509788) (lf 794717) (lf 794717)) (lf 1121531563521933496)) (node (node (lf 12416393367) (lf 1080989263955099748) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 9298167939321234718810) (lf 68723570860077) (lf 68723570860077)) (node (lf 134705812644037) (lf 8560145015501272629268) (lf 134705812644037) (lf 134705812644037)) (lf 3260709)) (node (node (lf 11208532131) (lf 8855446056262632734764) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1022435872199081998) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 11140562982) (lf 1958115) (lf 1958115)) (lf 3440993))) (node (node (node (lf 1351813) (lf 98965106835508) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 1117010363385823286) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311441649815) (lf 15235153968) (lf 119311441649815) (lf 119311441649815)) (lf 2007157)) (node (node (lf 10805715087) (lf 126450682937351) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 1035945568885194830) (lf 134702591025301) (lf 134702591025301)) (node (lf 8523620431) (lf 882782497342455820) (lf 8523620431) (lf 8523620431)) (lf 14020088513050675347516)) (node (node (lf 10805797013) (lf 1144046255808168048) (lf 10805797013) (lf 10805797013)) (node (lf 12819243169) (lf 9371972933313251541088) (lf 12819243169) (lf 12819243169)) (node (lf 9076870068535266394310) (lf 104463671476246) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522869)) (node (node (lf 125906229502117) (lf 1008905279020384308) (lf 125906229502117) (lf 125906229502117)) (node (lf 6241689613) (lf 1044959918052671508) (lf 6241689613) (lf 6241689613)) (node (lf 7315693613) (lf 12348522552) (lf 7315693613) (lf 7315693613)) (lf 3506539))) (node (node (node (lf 598041) (lf 1144013270325116980) (lf 598041) (lf 598041)) (node (lf 1071961176731369638) (lf 1135032458745249846) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8120901705) (lf 124809065988156) (lf 8120901705) (lf 8120901705)) (lf 16443547829)) (node (node (lf 10134659219) (lf 1026938371845161046) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1117018059967332430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288977) (lf 90169483231246) (lf 6510288977) (lf 6510288977)) (lf 1148555360443678910)) (node (node (lf 2214813719) (lf 9297969755648862617644) (lf 2214813719) (lf 2214813719)) (node (lf 1613893) (lf 9372026979807314968678) (lf 1613893) (lf 1613893)) (node (lf 136904835916005) (lf 91270202834976) (lf 136904835916005) (lf 136904835916005)) (lf 3350935)) (node (node (lf 3288670247) (lf 1080962874132250676) (lf 3288670247) (lf 3288670247)) (node (lf 7583965263) (lf 10067140630) (lf 7583965263) (lf 7583965263)) (node (lf 8523735119) (lf 13153894460) (lf 8523735119) (lf 8523735119)) (lf 3408249))) (node (node (node (lf 1646745) (lf 126452897726518) (lf 1646745) (lf 1646745)) (node (lf 11879686313) (lf 1135009369000886330) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 1022431477910601798) (lf 1794139) (lf 1794139)) (lf 17114783975)) (node (node (lf 83573018345606) (lf 1144034161180262490) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 8486511197877514797142) (lf 1531963) (lf 1531963)) (node (lf 123709555343520) (lf 84672327663636) (lf 123709555343520) (lf 123709555343520)) (lf 3326221)) (node (node (lf 4228046863) (lf 1008900880974069804) (lf 4228046863) (lf 4228046863)) (node (lf 8486466154191170060422) (lf 1130511268005314572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 7969822192339821985828) (lf 909421) (lf 909421)) (lf 3375445)) (node (node (lf 12416589993) (lf 9150593965840568942644) (lf 12416589993) (lf 12416589993)) (node (lf 680003) (lf 124805307662368) (lf 680003) (lf 680003)) (node (lf 132507057856721) (lf 8117459212916736180292) (lf 132507057856721) (lf 132507057856721)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 1080958477495304236) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 1144016568389681206) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262711091220) (lf 1022425978204897318) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 2007219)) (node (node (lf 79174434898054) (lf 1116994971095728186) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538661834773) (lf 9371954898024021098554) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103322218715) (lf 15571116136) (lf 139103322218715) (lf 139103322218715)) (lf 1121530463204868280)) (node (node (lf 14563877013) (lf 1135032459349426276) (lf 14563877013) (lf 14563877013)) (node (lf 1423205656064065580) (lf 9371972930014716657754) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 134705543946405) (lf 120956211920916) (lf 134705543946405) (lf 134705543946405)) (lf 3309863)) (node (node (lf 1351717) (lf 9298185928430976794668) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1022399588717477908) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 114360350015526) (lf 1859787) (lf 1859787)) (lf 3391845))) (node (node (node (lf 188423) (lf 1008905281637974068) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1035947767908483126) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108004270019068102) (lf 1022435875017654328) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8121131061)) (node (node (lf 11879456909) (lf 131950455947342) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 1144031961552699470) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8523571287) (lf 8560172032700990390284) (lf 8523571287) (lf 8523571287)) (lf 14020088509751603462204)) (node (node (lf 14832328853) (lf 1144050653250650119) (lf 14832328853) (lf 14832328853)) (node (lf 12752191648) (lf 9371981940512506298464) (lf 12752191648) (lf 12752191648)) (node (lf 1908841) (lf 118757322850326) (lf 1908841) (lf 1908841)) (lf 3178809)) (node (node (lf 8412526040113556504708) (lf 1144013269854765108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124504285802479628) (lf 1022405086409916438) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175177957) (lf 107764488110136) (lf 16175177957) (lf 16175177957)) (lf 3441009))) (node (node (node (lf 1187975) (lf 8926117942) (lf 1187975) (lf 1187975)) (node (lf 1071961176328683662) (lf 1135039055815114806) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 136904298930391) (lf 1859644) (lf 136904298930391) (lf 136904298930391)) (lf 8121147479)) (node (node (lf 10403111059) (lf 1144031962022789206) (lf 10403111059) (lf 10403111059)) (node (lf 66524279136309) (lf 1117024657037197390) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555800609) (lf 990869989521588238) (lf 53332555800609) (lf 53332555800609)) (lf 3514795)) (node (node (lf 2214780943) (lf 963864884029079596) (lf 2214780943) (lf 2214780943)) (node (lf 1026930679425286276) (lf 9372081028500401651824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 10737909792) (lf 136905372803301) (lf 136905372803301)) (lf 3293511)) (node (node (lf 3825541157) (lf 8265105214304626065460) (lf 3825541157) (lf 3825541157)) (node (lf 101553901350691461298454544) (lf 1022408385213284378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718439) (lf 14496235580) (lf 17114718439) (lf 17114718439)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 136348502523958) (lf 1006739467) (lf 1006739467)) (node (lf 132503030833297) (lf 8486466146488078221370) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020867820241098) (lf 15235334214) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 66528440295513)) (node (node (lf 1677910037) (lf 1080987064797626464) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 9371954913417183887446) (lf 34638576050203) (lf 34638576050203)) (node (lf 811075) (lf 738671706776043540) (lf 811075) (lf 811075)) (lf 3277077)) (node (node (lf 1297089471455625232) (lf 1144008871808450604) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286983) (lf 1044959917515800588) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 855774093315112996) (lf 909411) (lf 909411)) (lf 3424599)) (node (node (lf 3020251171) (lf 8855464075059188760628) (lf 3020251171) (lf 3020251171)) (node (lf 14430134419) (lf 1022435873407041568) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 120959433146436) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 8925921287))))) (node (node (node (node (node (lf 286731) (lf 94566925910060) (lf 286731) (lf 286731)) (node (lf 1417387) (lf 9150620987438333214772) (lf 1417387) (lf 1417387)) (node (lf 5973368901) (lf 1022408385884373028) (lf 5973368901) (lf 5973368901)) (node (lf 958515) (lf 127556637229126) (lf 958515) (lf 958515))) (node (node (lf 11476770955) (lf 102263641718842) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 8265123232001670463546) (lf 3959857203) (lf 3959857203)) (node (lf 1810525) (lf 13959454800) (lf 1810525) (lf 1810525)) (lf 113643491687329514818043960)) (node (node (lf 3825410069) (lf 1144037459110920197) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078634) (lf 9372026971011221946454) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1859747) (lf 7010591491709087449108) (lf 1859747) (lf 1859747)) (lf 3293463)) (node (node (lf 1843361) (lf 8412697176895033917484) (lf 1843361) (lf 1843361)) (node (lf 5973352521) (lf 1022401787338113038) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 8560145024297365651492) (lf 614443) (lf 614443)) (lf 3342681))) (node (node (node (lf 1089541) (lf 1144008872278605868) (lf 1089541) (lf 1089541)) (node (lf 59927477723173) (lf 131948912164918) (lf 59927477723173) (lf 59927477723173)) (node (lf 5973401623) (lf 124806381404208) (lf 5973401623) (lf 5973401623)) (lf 2056419)) (node (node (lf 2214731789) (lf 117653516173319) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 9371981919621785370682) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510305367) (lf 82472767504396) (lf 6510305367) (lf 6510305367)) (lf 1007675)) (node (node (lf 6107389979) (lf 1135033558995271782) (lf 6107389979) (lf 6107389979)) (node (lf 8523341879) (lf 9298276025712291807322) (lf 8523341879) (lf 8523341879)) (node (lf 9003074083391570215076) (lf 7231862349700968775702) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522861)) (node (node (lf 88255274414891845003001860) (lf 9298276000423524368428) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6107553867) (lf 1022418280415428628) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 107763951239216) (lf 1941613) (lf 1941613)) (lf 3359079))) (node (node (node (lf 1368199) (lf 1035926879402246196) (lf 1368199) (lf 1368199)) (node (lf 12819243175) (lf 1026943867054456886) (lf 12819243175) (lf 12819243175)) (node (lf 1108003719927611542) (lf 104460248924220) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 7852564533)) (node (node (lf 7674638256168252850316) (lf 138547525812302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 1144034160575987790) (lf 34638441930791) (lf 34638441930791)) (node (lf 8523538511) (lf 127552744914956) (lf 8523538511) (lf 8523538511)) (lf 1139548161054703836)) (node (node (lf 14832279693) (lf 810742494550982700) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 9372063005305799114848) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 101165404979226) (lf 66528037642341) (lf 66528037642341)) (lf 3359035)) (node (node (lf 10846928731713944436742) (lf 8412553066105004310580) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449747535) (lf 124804636573718) (lf 7449747535) (lf 7449747535)) (node (lf 16980484269) (lf 127555697705016) (lf 16980484269) (lf 16980484269)) (lf 3424627))) (node (node (node (lf 1253509) (lf 119852807667719) (lf 1253509) (lf 1253509)) (node (lf 1369155862660448272) (lf 963872580610670650) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 136904298930329) (lf 12751495230) (lf 136904298930329) (lf 136904298930329)) (lf 7986798679)) (node (node (lf 3556941843) (lf 1026940570734198874) (lf 3556941843) (lf 3556941843)) (node (lf 11511308765289616048152) (lf 1144052852273938510) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709890961569) (lf 108861181181966) (lf 123709890961569) (lf 123709890961569)) (lf 3260681)) (node (node (lf 516129) (lf 1144008871808253996) (lf 516129) (lf 516129)) (node (lf 98530627489893313900199942) (lf 1022405085738827788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803241) (lf 118757993938976) (lf 136905372803241) (lf 136905372803241)) (lf 3490125)) (node (node (lf 11342766245) (lf 8265123228703135580212) (lf 11342766245) (lf 11342766245)) (node (lf 131955422724240) (lf 1022438072027676698) (lf 131955422724240) (lf 131955422724240)) (node (lf 62129454063665) (lf 108864402407486) (lf 62129454063665) (lf 62129454063665)) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 963864887317676076) (lf 1335429) (lf 1335429)) (node (lf 1532075) (lf 9372026952319524274228) (lf 1532075) (lf 1532075)) (node (lf 6241853509) (lf 1130511269615927332) (lf 6241853509) (lf 6241853509)) (node (lf 811059) (lf 120960775323736) (lf 811059) (lf 811059))) (node (node (lf 7453250302387237781643) (lf 1008908580038639674) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 9298140900131284402234) (lf 12148170915) (lf 12148170915)) (node (lf 761947) (lf 14496325720) (lf 761947) (lf 761947)) (lf 136905641107641)) (node (node (lf 5973155865) (lf 1035953267547095140) (lf 5973155865) (lf 5973155865)) (node (lf 9224227823600260169882) (lf 8486511200076538052698) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 101165002326036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424547)) (node (node (lf 2885984291) (lf 9371927868729675431980) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 124804099702798) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 120957285662756) (lf 2056429) (lf 2056429)) (lf 3490139))) (node (node (node (lf 565253) (lf 837768495663366196) (lf 565253) (lf 565253)) (node (lf 97318390292645) (lf 981902372551442486) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441748167) (lf 1022435874480783408) (lf 119311441748167) (lf 119311441748167)) (lf 1859763)) (node (node (lf 5436088337) (lf 123154228576334) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 9372080998813587701818) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510272591) (lf 96766418878476) (lf 6510272591) (lf 6510272591)) (lf 2056379)) (node (node (lf 14698111115) (lf 1135039056553410672) (lf 14698111115) (lf 14698111115)) (node (lf 17114325179) (lf 8855464099248444571744) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798886) (lf 101165136543766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375413)) (node (node (lf 125905692565667) (lf 98961281433652) (lf 125905692565667) (lf 125905692565667)) (node (lf 6241787973) (lf 1022431474555158548) (lf 6241787973) (lf 6241787973)) (node (lf 7584194605) (lf 855785088431390776) (lf 7584194605) (lf 7584194605)) (lf 3309929))) (node (node (node (lf 204817) (lf 1135006071070359604) (lf 204817) (lf 204817)) (node (lf 12819193999) (lf 1135030259721961526) (lf 12819193999) (lf 12819193999)) (node (lf 66526426882073) (lf 114355853721660) (lf 66526426882073) (lf 66526426882073)) (lf 16712114357)) (node (node (lf 5570207763) (lf 981902375437156438) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 1135030259721961550) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 5903651735997144842254) (lf 1843297) (lf 1843297)) (lf 1148555360443678910)) (node (node (lf 120957017735308) (lf 8412526040109193527340) (lf 120957017735308) (lf 120957017735308)) (node (lf 14161584323) (lf 9298276031209849946212) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642281) (lf 120956614574106) (lf 66528037642281) (lf 66528037642281)) (lf 3522875)) (node (node (lf 1035920284480454790) (lf 9371783757939645825076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364581849158054887438) (lf 1022435872735952918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 12751192124) (lf 7584211023) (lf 7584211023)) (lf 3252619))) (node (node (node (lf 1384593) (lf 123154362794038) (lf 1384593) (lf 1384593)) (node (lf 1450153) (lf 1035930175722340410) (lf 1450153) (lf 1450153)) (node (lf 1117012018962432152) (lf 1044959921273897028) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17114800375)) (node (node (lf 810731505810817156) (lf 1135026961791287386) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622825) (lf 9298140915524447191126) (lf 16711622825) (lf 16711622825)) (node (lf 1013430876934635680) (lf 120955809267726) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3244301)) (node (node (lf 4228079631) (lf 9150422824656682041388) (lf 4228079631) (lf 4228079631)) (node (lf 127008023044291) (lf 828739303894351884) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150634525732254580904) (lf 7010591500505180471332) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369)) (node (node (lf 11879653541) (lf 9371927873127721943092) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 1022413883174158368) (lf 1728595) (lf 1728595)) (node (lf 13577312605488242360368) (lf 118760007204926) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 1026915282100977708) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 981886979388424246) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711205956) (lf 1022413883576811558) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 2056437)) (node (node (lf 11610988683) (lf 1035930177937129530) (lf 11610988683) (lf 11610988683)) (node (lf 837768498751226002) (lf 8855446063959214129210) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8389402717) (lf 14764761180) (lf 8389402717) (lf 8389402717)) (lf 1121531563521802424)) (node (node (lf 14563877015) (lf 1117018060839911524) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 9371954915616207143002) (lf 68723570810925) (lf 68723570810925)) (node (lf 134705812644005) (lf 104463537258516) (lf 134705812644005) (lf 134705812644005)) (lf 3309861)) (node (node (lf 12013838499) (lf 9150593961442522431532) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1022438071222370318) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 8560145025396877279270) (lf 2056431) (lf 2056431)) (lf 3490145))) (node (node (node (lf 1613957) (lf 963869285364187188) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 1135024762163740726) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804250415255) (lf 124806918275128) (lf 135804250415255) (lf 135804250415255)) (lf 8389599349)) (node (node (lf 11879456911) (lf 126452897726542) (lf 11879456911) (lf 11879456911)) (node (lf 134702322458773) (lf 1080981565829988430) (lf 134702322458773) (lf 134702322458773)) (node (lf 794703) (lf 9395732492) (lf 794703) (lf 794703)) (lf 14020088513050675216444)) (node (node (lf 10805797005) (lf 1135043454465704056) (lf 10805797005) (lf 10805797005)) (node (lf 12416589985) (lf 8855473106447699329120) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394278) (lf 8117450180428713984022) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359031)) (node (node (lf 6641602578041397330052) (lf 1035926877187260468) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124504285802479684) (lf 15234924564) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1024109) (lf 104465953177656) (lf 1024109) (lf 1024109)) (lf 3285391))) (node (node (node (lf 598057) (lf 1144013269854748679) (lf 598057) (lf 598057)) (node (lf 1071953479747289230) (lf 1144039658134208566) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8120901657) (lf 124809334456380) (lf 8120901657) (lf 8120901657)) (lf 2023543)) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1144039658134208590) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288929) (lf 91268994875406) (lf 6510288929) (lf 6510288929)) (lf 3162371)) (node (node (lf 2214813711) (lf 9371756731943835041836) (lf 2214813711) (lf 2214813711)) (node (lf 827461) (lf 9372063008604333998182) (lf 827461) (lf 827461)) (node (lf 128108608659657) (lf 96767761055776) (lf 128108608659657) (lf 128108608659657)) (lf 3547567)) (node (node (lf 3825541159) (lf 1116991671688085556) (lf 3825541159) (lf 3825541159)) (node (lf 5436465169) (lf 15234940950) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 990900775847247932) (lf 16175194343) (lf 16175194343)) (lf 3424633))) (node (node (node (lf 1646761) (lf 131950321729590) (lf 1646761) (lf 1646761)) (node (lf 132503030833321) (lf 1144016568389845050) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133398278171) (lf 1022435875957178438) (lf 51133398278171) (lf 51133398278171)) (lf 17114783959)) (node (node (lf 963853893275631750) (lf 1026943869269082208) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399027) (lf 8855446079352376918102) (lf 34638710399027) (lf 34638710399027)) (node (lf 1013430876934635680) (lf 7969714097152671875092) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3178773)) (node (node (lf 188431) (lf 1026915279751987244) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 1022425976460066828) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 8117396144929766834212) (lf 893027) (lf 893027)) (lf 3424597)) (node (node (lf 15637815465) (lf 9298167918430513791028) (lf 15637815465) (lf 15637815465)) (node (lf 679955) (lf 1022421579755667488) (lf 679955) (lf 679955)) (node (lf 132506789224625) (lf 8117504248913009967172) (lf 132506789224625) (lf 132506789224625)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 1080958477629521964) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 117653516173366) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 1022438072832983078) (lf 1761367) (lf 1761367)) (lf 2056439)) (node (node (lf 1140973581) (lf 1116994971229945914) (lf 1140973581) (lf 1140973581)) (node (lf 29140480991253) (lf 8855464078357723643962) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305051) (lf 16846225512) (lf 15101305051) (lf 15101305051)) (lf 2056315)) (node (node (lf 12416458905) (lf 1135032459483644004) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 9371981937213971415130) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 127553281785876) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244331)) (node (node (lf 55528894308389) (lf 9371972904725949218860) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638143177) (lf 1022405086275698708) (lf 15638143177) (lf 15638143177)) (node (lf 1859755) (lf 127554489745446) (lf 1859755) (lf 1859755)) (lf 3424613))) (node (node (node (lf 319495) (lf 1026919680013271092) (lf 319495) (lf 319495)) (node (lf 1062946280693907596) (lf 1080983764853276726) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 972895731106496662) (lf 1044959920468590648) (lf 972895731106496662) (lf 972895731106496662)) (lf 8389566565)) (node (node (lf 14026940557) (lf 136348368306254) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 1008926169741606990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 745559) (lf 107761535320076) (lf 745559) (lf 745559)) (lf 1139548161054703836)) (node (node (lf 14832328845) (lf 1144050653854679160) (lf 14832328845) (lf 14832328845)) (node (lf 12752126112) (lf 9150666047623862812768) (lf 12752126112) (lf 12752126112)) (node (lf 62129454243941) (lf 120956346138646) (lf 62129454243941) (lf 62129454243941)) (lf 3211577)) (node (node (lf 8412526040113757855876) (lf 837768491972378676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124504285399777292) (lf 1022407285433204758) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16980517101) (lf 108863999754296) (lf 16980517101) (lf 16980517101)) (lf 3457393))) (node (node (node (lf 1253511) (lf 9060335670) (lf 1253511) (lf 1253511)) (node (lf 1450033) (lf 1144046255204073526) (lf 1450033) (lf 1450033)) (node (lf 123709622509721) (lf 2056252) (lf 123709622509721) (lf 123709622509721)) (lf 8121147447)) (node (node (lf 12013723795) (lf 1144031961552699399) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 1135039055815114830) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555735073) (lf 9529950222) (lf 53332555735073) (lf 53332555735073)) (lf 3383707)) (node (node (lf 4228128791) (lf 981879282806997036) (lf 4228128791) (lf 4228128791)) (node (lf 125357547602052) (lf 9372081032898448162936) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789388457) (lf 104464342564896) (lf 132506789388457) (lf 132506789388457)) (lf 3342663)) (node (node (lf 7046766629) (lf 8855401024664405458996) (lf 7046766629) (lf 7046766629)) (node (lf 132506252353737) (lf 1022418280818081818) (lf 132506252353737) (lf 132506252353737)) (node (lf 1958119) (lf 14764703804) (lf 1958119) (lf 1958119)) (lf 3219847))) (node (node (node (lf 1812045835) (lf 138547391594550) (lf 1812045835) (lf 1812045835)) (node (lf 16174686377) (lf 8855401027962940342330) (lf 16174686377) (lf 16174686377)) (node (lf 1126020867820241050) (lf 16845946950) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 66527500640313)) (node (node (lf 2214797335) (lf 1080987064931844192) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 9371972927815693402198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811043) (lf 7010501419716539875348) (lf 811043) (lf 811043)) (lf 3293461)) (node (node (lf 1319065) (lf 8265105209906579554348) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 15234859020) (lf 7047028807) (lf 7047028807)) (node (lf 909387) (lf 882795691481989156) (lf 909387) (lf 909387)) (lf 3178841)) (node (node (lf 3959791659) (lf 9150611980239078457396) (lf 3959791659) (lf 3959791659)) (node (lf 14698569923) (lf 1022438072430329888) (lf 14698569923) (lf 14698569923)) (node (lf 1085498367919390896) (lf 127556503011396) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 8926117895))))))
set_option maxRecDepth 524288 in
private def p25981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31440d889700f239a40248537123e249a40dc81b112f00d401b8c9f182a14346394843862a0c4c401481b818a185c30f869503ea25ac35586270b2e1abc03c8e69002a012429b82ed04f60cc4421891f112e24ac42388751036068418983231af9247e64f8c250a5631fa40bc8e90c4e187c2cb86171db6205c2ae85fb0bf2147c34a852103ea031401b8079002a210e0fa82ed04f606da40bc8e90b2e205c42181f50ace17ea474c61f0b2e185c2b285f911270e6c3494843902e3b6c449899d0d5e317c14088429127205c76d85a10b2e1abc2ff891f18be210c05f823f05da224c47489c691270c4c4a7484385da210c7258891062620fa421c8930626210a48fc6ad0d562d4c58d891d123e01e41f084ab166528060618078902f3b6c30f86170d2a159c2b28816933b247448f8952902f311462f8ed5102e0c4418982a3133a28045dc4ed58b2e1abc44988911daa3b7403c48178c5616842cb8617129e0af40198817123e01e44a98edd8bfe030c1a14817862a00cc500881700f2254c0c183429403168413d8343028208fa4a7c843140220fc18a807912a6253c04c823e9db718ac30f86af0c2e25ac2ae8c5f05e21a5c6228121023a0af45dc82a31402271c1a1831504f6253a4b5c61f0c2e1a4c091869491d30c5c4b548e791d2239c03c4ed98eea106276ac8931122254a745c7110dc51dbe37287cf0edd278613e80788e271f3c38949d79242248c03c49cb824601e24dcc4c11575254e140827f00f11ee613685db04b11d3e3a787570f211df635586750bba1b3a1ddc3bb13c2272a35cc7d90ef90eee76a86b91422171c4a981ff0b8627fc27c85bf14161a9c2d389d70b9e0f542c487b10fe21e6c3b087b90bda19141ab851304420eea3f7c0c500f11b2e3ab874e8d7326e44a98edb1426126c35c87e10fe21fbc365860d1d153a4e13582548d97170450585cd0d4e3a4c3654e8b9db6284c1928e8b1372254c2e08a0b1db6284c2e686a70d9626e44a985c513fe18fc27c86a70fde1fd43f887d90fc21f1c35c861307de3b6276dc58f0b160cb436947ad8f821eb276cc5910b1e121c249847d13d926e635385a7062a26e43f887e10c821ad24dcc3150e8e26e2743c6a706463a1a4dcc1ff13723b5e353828b06420bfa76ac3a313ad3b4e3f787470d461b2c30682fe9da30c9417f4ecf9c7e1f8235cc6a70b4e1acc35c863f062a27fc2e289529d9b088c2f64ecb86ca31f2764c13106153aa62ce862d090538ee1b2852c9c2b02dc04e46c18b7e1b02709c39900f10c363578e13061a385414982951d511b0e35786c30d8a187471d46e78dce0162709c6af0b4608441098e129d8f1c343a0c7cf0e811d163c987449d8b061c2784ec38a6215ba760c5db0bfd1ece3d985889d7f17643664ebd893a1b0c30d847c9d7719dc3664ea78d5e18c414982951d4e12123f1c6af093e04c4240847f0b4618c418746db8db61f8a75cc3d50bd90c2e357820f06520c2a75bc20f0b490cbe357820f065e178475ac3070c4a1b523c4c7f10f111b1e35786c68f2f176436946dd8dba1e5a73ac0591cea0b9a756c0dd01f511b6357830a88d311a403a846c93c33ab44f084c913ad3ab63578eb513da0fe4756859902621212756ce81142619dc3578eac9d6b130c4eb44458b6e3aca21fc4450c4610fa759c6a30d663ac67488eaf8d4619842e886ca8d7b16dc32086bc9d5b0cbc36746df8dbe1ec42c4478f8dba1e3a755c6af06193aa61d58ea787520092752c3d507793a8e2e3823a9d43141428380249d3f1fa43b2c7c10ec93a762f58e9b8fc61f943dd4e999c2e1ee274bc5cd1d2b1a8c3654e93864626e2748ce7d0fdd1eae3ec87aa9d1f166c2c5823a9d1b166c2cb83069d1719944dc4e898b121e343e087b29d0f0a2c17f4e85822e03d2741c7890fe21d82740c4cd13ad39fe3c48e7d8fe21f8273dc5df039d39e606a80ee9cef177c72c42e585ca016473ac7430dcf1edc37342c3806a079c0ca81ba85730ae430e82c281b70fe423f40d981b603643194e73851a0c1a738c38f07cd39be019811b00f1398e29883931cc539b60ca81b89cd707a40f3823a9cc3081c7304e63808e398a734c04703d601e2733c1e105c50006003800103ba068a732c7df0e51398e0e7802306e939862ef82569cbf01241c980789cbb35ac2f38d649cb7050416047118fbe1c4272bc0471cad39660f38047032a073a72bc1cf001e01e23adc7dd0eb53956355866f1ca7178419686ce9ca3082c120813f0619393e35485c30ca21b02726c6a90946192c3614e4b85de0bc403c4e49873a01e2723ce470d761f8436f87470f860bfc2c286129c8f15dc2bd861305fe39163e387d90e95390e036846a9c831d9c2c486dd0f6938fe3f8874687d31a8c1458665060a38a436543e387c601c41f4456b8ad61212710c6af1c4138f62e3823e9c4b13e432385b51c4938ee2c983069c730a341604e378a02147a363c309061618742c986c69c6b0bb415e4e338c961aa425086c29c630e5c3494e2f8c9638b635486c29c57190c2dc83170d6938a63f987498fca1d22713c6a90d8138960d085129c471abc1834e2184160c2a70fc4b916a9387614583029c370a4c0e74e1986960e34326835c9c2f1fc43f74e15890618c41864e13890615ae1ff8401004915a62b480770ad5) (q (ReplayFast.packedGroup 6 0x7b47314e198d56394a0e7c047039d0dd6024837486e701241b9437180920dc2368c6ab0da11b4e35586d28d9b1aac36646d58d561b520dcc03503711206356848088ff1ab423f430f8d5e0c3a242c6ad090911f6356847c89071ab4241419b8a0e066a29dc5030a7503de02280f681f7011407d40f9808a03e204ec0430139026e018809a81df00cc07740f5808a03d2290c5010a41149628085248a73140c29c45378a0614da29ac5030a6906de01a81b6837f00d40df41bb806a06ea0dec03503790d6e01b835a86bf00dc1af435d806e0d721b0c03706c10c2635783089c0f1a8471545238a02148a293c5010a4d1b1635486c48d7f1aa435f48438086210a3efc6a10fbd1c863508720860f00d418345a18b7a1682639c5c118e5375e3568ea89b2700dc70c4cad8446087c656436586ca381a36bc6d70015303e02c80e90df21b8a55dc3fb07fa0092492cd5d1bb613846ee48c58b3e16740478ea0912b054c0a68085013521a66eb852b1b2517462e8852e908702e4046435186a20dca40cc6190c421a4a046c08d01391f7e35286a7151d1ec626684cb15751d1e2da81a104511c8635286a316550d4e1a986b5809210fa34dcacf098e2bea28fc64d1c62147a2acc69b0ab11a761058137047d0d4e339843f08820d4c1b9469b896a12ac5624559959e130458a44778d36185434e43cb88ca1f7a183c061002a06ea02dc59700d200d402d8033124a189c2ac83070796303c42143cb806600d4607859700d2016c3138559060e395449280370b421ad42dc83cb112220fc438890f124207fc32183231c350f2e032806900ce189c2ac806b1cae016c13985db060e14f472a8eb104aa07ec2d183cb0f6211dc4168323103111de31f84f90b721a840d08287118a144439083230f3e1fc443987d90e8e1f0c33087e70606184c35d812508ee0fbc243848310c91ec631f84f90b721a84440885512520a1433481a10a221c843cf87f10fb21d1c3e187e71c3a184c35d812508ee0fbc243848311e50f2e31f84f90b72176c350882f112a228c0d086610ba21c8444287f10f4e1ec443483cb0b113ac631f85b90c4e15642ed8e550d420c7c75888a3099a2212769ce170f3520662dc86a10c7e2064758c1ff118a21544228e1b8ba2326a462c1ff03420a1c4628720903300d4769882e8d6b165c034805b0c4e15641838c73124a00dc2d08819102a16c440186431caa209c40486a10d6a0c94758430784e6176c107832904aa386c1834ed383423622421c031006a3114421882f062e202264dc6a119350b9608382e49da3186c21886968e5f13e43cd872f0a220aa429e82d90d293a2e31f85b109f21a843cd872f0fc2144c15684150d753a0e31f85b11cfb1a8435a4d8d8a063632390c4f90f361c8428882290a7a097c2fd47338e661c963e087249ccb360c68982a51b69391601980351752302c1528c368d6f1a8435b4d8d8ab219c440b4c9b8d6a39f476947698f821da2612c42f0c6524963138559124a14f401b85a1123a00cc01a85db18e6208c1398e551282363461285d10cc21a8c2da84f90c8e14443cd87f10e8e1e9c64d852f038209540fd820f11420a1c1888ed09b1b00cc01a81a118490a5e14b863299370ca443f88a103fe0c447434c93806600d46074c7f85521e863d087c10e6531ce0188035188b09b4103823c8e471e7c3ec8722984b213c607c2ed05712f667228612975706846054b8183a630825bacee100b126761ab8d8c8d9f176436748c58fe21d1c17f48178bae14da34fce83076d18ae339845d0d25189e2ed82730bf51686280864d0aba147a2cbc597006200d431388170b421a7c2fb823d0d5a1aac31588ef12821304462462b8a7a18aa474c7c10f411a7e2cb8031006e23a2315c63f0b6200cc0188035006e13e434f862b0c2e0d5c24d850f16ea2eac607879f0fb21f9c35d8225054e0b0440148e9991631cc1d88b8090d3174429646e58f9e1b9402c476f87ba1dbc02c46ed80b23a2c0d146298f3e1f643f3461f822a01e22cbc6270dda18a42cb85ff11d2187c30b828112a6392c34b846308ce3b6a381c7dd0e051f7e23380788c53010c02487df0d2221a44ce86288f8b1f943e28612933b322c63f83c5173518a631480450092187c22188a9192610a463f4869808a2f623efc0450d5a1aac3ef8bd910d20b2c6224869808e30923efc88310d2130442f46ed902e189c47486ed0c3e185c76e86970bee267472546f98fbe1be2376c8e9102e02fc1f08c9a84d31bb473282689dcf0c4c4b44ee592ae0c4c4b84c9b8a12326c5c04ee380b20254770c91f0dc53b7e386817c99371ab41b084a518e60ed464d4edd8a121ab476e80bf07c20d842528c9b18e60ed45c04edd8bee159c2d085971dba26e45774edd9dba26762cb80430b42267276ec07908c63b6e3558c15982a3b5676a84a7095212ac55e4ed59daa2b4425d8afc9dab12f42608ab2982b1ab43558c15162e327e55f84c715d1305635686ab15622ee657884af158d2ac625884b515612c6e247849516292bbe23389c787c201e24dcc043133b011c12b473b8fb21cea4b5c6470f8f1f643e38612929f225c5958ae709762c2a48fc7df0dd9225e44b84bd1371225e57784c71589206e09080c100f1189e40b88e90c4e187c2cb86170bf617e434a896b03ea) (ReplayFast.packedGroup 6 0x3ac15e4fe581da09e27f1c53f0a1d3f863c985ea9fbf190c1898e7c9eb317147ac4fdd892e1904359468d8912125c4c6405b8ace016c03c46898d1a1a243194fdb81ee038607080df0c653db62b68f6d0ae51c6607482e30e8a1bfa2fac11503d60bca0e3c719038d17ce2fa85f30b493f6627285fe9faf195429347098eb21c227eac07308e13f4e06283ec9fa302fc1f54fcf824211c27e6c14704813a762d58e9c9f9716442d1823a9f93171c32986be9f7302cc7dc4fc78a320d7238bc19703751bce272846a8a2f145c0dd405780aa014c02b81a30e2e1bfc379800581d2001404a4fc58d220bca7e1c7130dde0252041c083016602727e0c6090c1e3efe74a8e299c520bfa7dec1ef03753a7674e86b29c2700dc7094fbb8a320d827dcc08301353ede3c386829f6b15d474a4fb38cbe197451b4fb18d0a3ebe37487d29f5b00ac017802d1a013eae2dc86411cf93ea651986b695772aec2204fa78c4a18c422047cb871a1f2a7d2c18d03453e8e11981b89f43082c7c68f9f8c3a3aaa7cec11301f11c1607486f90e093e6e329828d1c4e164c7554f9986563e5e184846d0c4a166c36a4f958b663de27c9c6f10df93e461d283be9f1f037407b4f1f88923c7a7c6c5c71c4d3e1e3248f869f1706742884f898342191c2884f878c8a27f27c2c2850f8d3a3619587af9d1a1ebc7134f838cb61f1a7c0c6531c4d3dfe103823e9efb081c12c4f7b83420aa27bcc3570a253dde0da82c093ab0f4c4ea4f7584d60d0a7b9c45d1ed13dc632a8e369eaf190c2dc8f569edf020c0124f6d8ce214ea7b5c26b067d3da63398f5e9ecf09ac7b2c329067d3d8e1948f509ec319bc7af4f4985163d227afc64f05da1a5a7aec11101e93d6e1468eaa9eb306d42904f57862e1aea7aac28d06113d4e1908aaa9ea3083c7154f4f83fe0c5476b4f4d840e09ac11f4f4b8dd21f827a4c285139138d63278e349e8f0a2c1804f45822e03e23d7c58b0b261eba746c6150c3a3a3436a4f438bc2083c3d74f418422388a79fc06d07d93cf614682bc9e77044c07a4f398df21b8279bc1b50b8a149a79ac06d08e53cce2e386be9e631a143c3874a9e5f082c7114f2d8fe61b6c3594f2b8b6218fc3594f29835a08ea793c49f09e13c763388f1c9e4b0d3c1ad4f2386523b82790c6490f8d3c7e29e86929e3b155478c4f1b89361aca748ce911cf93c662ef8534861b04c4186437186960dc278bce7d1d9e0c0278ac7e70eee0d5c20b4f138b66112c32283f1092a3c461ab8417076e3c3e3b287789e1b0e7c29a4f0b865a1df2784c4a309d93c1e0c384f49e0b170c32886be9e070e441c986929e031fcc36d8eff8c823bf624d8eac9df71ed434087710fa53be617684768a3f158428f4e5185b20aea513c64b0fe20e7c34b47d981aa03d23e4c7c90fb2297a3e4ca270f9128ce36d87d4944f394473c8599144e130c7238a3e8f931f245194ef788823bd606e8ef3822a03d2728ce5114953bc60fc856c9ddf18e42a086829ddb082c755471f84b2096c10681ce84cf1b8c38f82669dd715043e6c5b30f993ba673f86ba9dc3083c711470381e61c0c36c4e158116385276ec08b01393b6e33786cc9da309c413780789d7f0cb42f086d29d6b19442e18eb49d7b143c75dc4170ef61e8a75ac4a10d7d3ac624c8ead8b6e1aca754c6771c31394625b8a269c8f0fe471dc49f08f93116669815f19992bbe0f781be8fe3192c34a47e583ee15b213cc27904ea01e23eec02101e91f662668a268faf037407a47d18c76114c34043fd887e10f41fe80f48f9f0fe423e47cd86ae143a3e5c34b06e91f262648a268f871134340472f8c8e1cba3e0c6af1ca11efe3508e468f6f0f7c577456b8d5a15aa28fc5010a3d1ed63338e3a8f671ab475e47af8d563ad21f4c32307d1174627d85d08f4f188c768479d8b823112287c4f90a1d03a601580e88a5b13ec29641a9805a06a20d2c02d0349069e01681a6834700b40d1409580520252079c03d01e5072601f81c8839700fc0e541c7807e071a0d5c02d03550da6020836886cf01041b3436b80820daa297c4fb0a5d1e663f2879c8dd31fc437447718fe21e9a39bc7f10e6d002e3db800a8e2b1edc38a46f18f6e1bc23abc7b70ee11c6e3e7871a8df71f3c37d47358eae1cd2393c7570e4d0d263cc83488ef71e643bd47678f321d9a3cfc7c10f651e4e3e087be83271f640c947878fb21f5a398c7d90e611dde3ec87768ee71f643cf47558eaa1e1a3afc7550ee51d663aa875e8cdb1e4c336472d8f261eba38fc7930e591c763c9871c8e2f1e4c38b46d78fba1b5a38cc7dd0e3119b63e8866c8c271f34309470f8f96184a375c7c90c251ba63e186128b131ed42c443498eb20d22102c71f0409064e387819280b31bac02c46e38dd20162370c6e300b11b66370805880171b640054ea386ae16cc32283bf012209040ce851285ff1a9c17f43058d4e0c12180c6a706010c0e35383028d671a8435946bb8d421aea23dc6a508f5144627c85108a2713e4289435180920d42046c04301193a160228e848d9f1aac3674e158086385240bc503102d165e35485968f73081c3dc47978d561e5a360c6a90d8139ee3558ebe9cf31aac75d4e73808e39ea736c0331cf1398e1058ea29ca7011475640db8d5a036a715c6af1ce538760f38e6c9c37))) (q (q (ReplayFast.packedGroup 6 0x1a5a3d3c43f0ce61e9c21e508d8a0a140c3168621087a422e1c78372a113422455e84c315e1422626484bf158d096e0f8823884a7096c2cd8252a10f13ec2e586de877738b4362864b0ca60eea842cf2f0b8e187435f508384d60cea840c11301ee100423e507f8fd223a42894fe38b523f8a83ec0b51db93bee333844d1df541ee2d58fdea0f31b9c3c18458a0ef02bc76f5075872201e2839c5df0b4941c62f183e2a0df0e641ad424389ce048423940bb873e02ea11cc2390b26090a836c4e508e51c26079870906d102ee09080ba9f8b048c7e245318a62073a835c1230d220e7c237434b86960e341ad5069872e11aa833c1f900f1419605a809ca0c7035407b4471873613ac238400d801a004403c42b385660abc3194005923e001215bc39b056d41861a6835ca0bf0abc0dd4089961a124c5994087810e02242d24fc787323f1a81ac1e7206909f62e0827ca0bb045c7c740bb806202ec03c505b869e0d7a58dc49b1635416605f808901351c7606682a501d11b8e371874505c5072e38e81caa0af01cc03b835d004203ba82ac0230375414e06e8e849c8701c4721505183a606340d3504f818a3922826c39d07cd412e3298651037541260458ea0990b167c64250479742302461b82a7174d32161208a0b047d31be5cf810917f9305e30c8e2693ff0a8c08380e893fb140428189fb93f627fc2a289fc976b2ed4637838119092e0660b8b81182141161538fa4a08704340828bb09cd7167c28185071cd6073a820c035006209027dec6e70cfe1d0c1734c6d814e30ce03f8094941714042838fbc940f282c5034ba198662ea41508ba098670a8c1528c0a982f077c0ec8c06981b00bc0168c0c976b0e241c28c6c8ddb063437646ef814e02bc5bc46e58dca1b8437780058df200125d6c2b111f12e2e01f803b17152e8e5d18c3303aa30825d1c1e303b2305a56cc503176a2ebc5d28ba30bce2eb41e1852b15b1282e29f8a0a91f3140428388f8a07f40f45968547166d40f62a08545165d40ee310862d0a0614141b9844289c33274648867f1885136e2708bff09b62ff2270d03b09c2137c646503b990613746404fd38b0e11ea7acc5010a0e07cc0dd4ebd8b660d5c75e4f0398e2104c648427d84fa17fa761cc9119121384601427784ee07e42fd4e1b85962ef226dc4db17f5230601988c0993f1404281806300c215b2559c0bf07c9224e3108619073a224a49ec6210c323c0a48cc4cd156523e60f881ba91a71b2476a8c9e9183035c0428ea0909b1404281807500e615b2420c39d0bee3f4a28ec12f0256009228ac5cd0cb23a5221dc6551eb10ad601e82b5199910e62c5859304b10dc61c8846e856b10e40208ce706e210d4676843b056a33244208ce51b260d2c2fa86550a2a14746784841856a33240208ce706e210d43e5c41319d90ade06183e4856b10ec0208ce706e210d46768439007e335c73682b7056a193c32a8cd519b617d467287cb19e207b476147cb8cfe143448c45f586960d7221dc04119ce0dc421a8ced087200fc66b836d07260e3c1c68e5919e233ac6728cd509aa1434209840f199233bc73681430caa13d447c437186e201d407c4371887633b40208ce7007e335c70d8cf10bea03dc0888cc908260dc467245f58872008406a8cc90f96147432a835d0a65147621c803f19ae17d466d867f109a104c1528ce519aa14741ae47cb8082339c6c985338826339221dc04119ce00fc66b8e1b19e210e408b839101ee11bc06a864f1b261a3c3268cc919ca336c1618cd5054a14344204439807e335c0208ce717362e6421c8117086a0e4407b802101c214cc1ba4439807e335c0208ce717362e643e58439087618cc07081991182073c03980f4918301046738b99173610ec0708ced007e335c29890371e1633c4460867f1de6336a460c93d099a23023e5c03f19ae010467387cb0a662e645cd80e101f51f2e676803f19ae010467387cb19ca40ec72c8e1b19aa1494678850d11a6113448c503b9c3640ec08a8476a07703dc70d801f08ee40e60f581cea06f14c429986929cdb04447365035832a06da819c1e903ee14e27f6c1bb058607cc29b4f418c4a187471b834b1e310a4e1498f409d4f149c0f98e368ad718e47f642138c623a9a108c5a30422084c2b550318c020cdc23b502f9c9601e42b38476a00b0d5c802502d84f617ea815c6651d2940a62df8f80a04f1f4c342460392a61806301858b0c01409632586c0a04739fc23d4a338d6628cc340502181e234ea77dc5cf09f6151477d501f822a03e23b8c7710fc140763f487930bd13a9e24283ab1d4d406e1fc843c9dbf1b9476f50198a8e1a023fdc6cb0ff63a52394c0a904ca025448f8728a02f3fac34050159d2a160417f44098e621e1c3e382ab08121a12809c7870f79404633c8534a01f154c2eb85f8a01b176473c500b8f3e1baa804cf2506b60d2c21e500791d21e32802c50f076e400e3b387a29c630d841cc8e30a00307cc0df4fff87320d827fec2850dd13fee1cc835c9ff3155434c4ff786aa0eda7fac1ff05fd3fce29e825f0bd539463fb87f511d21e1c2888683033a39427f8c62505753f867f087f68f7706d42e2823a8f331e643dd4fb79f6e1fd27f7c5470a223fac3414fed8a8e143a7f5c7990fa93e2e4748f8a9fd3385c74a4fe78522) (ReplayFast.packedGroup 6 0x34ca307c60f0f8945f654384c314d545ee0488238a2f3049c6864f1595263c5454d8f2b15253ff632f8ffca2ef19748bacfaf0f8545ce1cb83609c833904849517184be17c2305c49508a618ec897854722de23a430587db0d0144961f991248a4f00dc01a8526a1f743ec837516f8c760d5c75d912e9fef14f47fb516d82da0b528b5c239028e0ae28b4c11b01dd3e0e27d8f82a2cf1f0c8b2d155082d44b60da8fd7225a3dda8b1c7770c821a8427c87cd06ae1f1c33e8416a2c3167431947bf851619043df515f852218ca8aec6410d420fc4333460f8b0a183c17f47bf87e21efa8adc3d109dd45660ce8f78829700c4019814aa1d71244875515786ae424a8aac53d06aa38da8a9c99f0a7e26828a8c6710a6944f61ab913ca27318743128698a23f13bc0a6844922710e9e1d1879e85fb1e242d586a10922447c1d382fd210d37a624d83d51bd11efe33587bea29f1a04203856a8db3011c024853a832306440e386d8a223172c888514d8a8a1f0a35bd14b0fce1ada88fc3f3223d452e32f8285081145260ad8d0c8a5f172c2a2865b0a5d406e33b901aa28f127c09880daa28b03340745143805600bc20d51418a8a196c341466789f6199a14bc02100460a5a89fc3d52125441e32285ad220e1f3289ec41b1f22039404881488bcb0d5c32284f9074a123c2d688e90eca1e7c3e685e5076d44ee1d583a9052200940d682baa273039420c5137a0063e42873c4f921cd44d620b877b0e1d44ce7d790f8a2630fe43194f91891e3e423e1c63b0f8543e631d90f8a24718ec891512b8b9e44aa897c3570ad544b61aa80e508351f0e32e87c2a2570f542f447998b9e151c2d4835707aa15ac3cc85e8a253024407281508e9f1d3c68651278e9611ec2c187c6a24b1e4468646678cce1f1a891c4fb0cb64392890c53d0875442e06b80ee8f231a9c3c587910f8e1b2c2c28304881318ec2044db9872e0d6a686c48f2215342e6dc8d0b1a19447e1d3847a9d13123c1d28e88a23b081c881c5010b8a3cdc8819118a23700d40188238875b0eb42f6506f9fae41bc29051199e6e41bc21d4f778caa3dda884c3572211205e0e68816a22f123c8034f858cbe3e1240bc679102d445605e809a9d133a2488551138b761e7a6dccd0d082210546dc4d0b9a12103c6854eb98b9e3ae2888c5450bd5084e107846c842308441098eaaa21f1e4c2f650078c8a0d5c803910b87e6442a886c8e90eca3a8a7f7c5a91fdd442e1d2847aa21316a42a391070ad543f624790fca20f1e642f551058dd21e6a803d0070a25440e1a685a4a2030d341af50ff872e0d7287ec6450b52151c1f98357074a143c803847a9ab719c429b4d3182a602f444a4cdd99ba356c0ae8d30a1f706c40124ff79fee38da87cc65d089a1a1287bc11d01dd43d6024836f004943ce03b846e9e1b11bc1b88f0ca1e314fc5ac50ef9dba094a876c11701ed370e2a28b4a9a1b370c68684131b7543ae1f9847aa1d32b8459284bb160d439e3ea90e58d4a0fcc3e24efb8c763bea871c21104260c3a753c5271d4e06da7c5c5470c7216a47f0851504be1fdc7c5823aa1c309ec2e085fea1bf36241128cb89fe318547f84f2984123ca285ecfe1217a433a7f9c5df04aa3fcc29b50dda03e03e408882bca1b7160474a50d9893e435c28e847f090210041d58024a1af0ffc1d4847c81d70ea41d5851d004a03ac0a650d585723f2c11c813b0905434e73e8ecf1dad43462e0820b0475433e2a38fb79f6e1452866c5bf0d9e18547134fe18b9a16a428a85471fc1432e33786d4a1773a443f085812175432610385c10b49431e24f830ca18b191c2a390a48f671b14716858b0c2a1b5224ec49d0d8a16443d950bf862242fa861c5b50c8e151c8528feb1f113a467488e94938f0f7c4e350c18b56190c32c85150a8e1fdc3fa87f311d21e1c36d85110d060a8473e4ff5850e0c447fa50bf850e07fc17f874d0e961c94398864703421d1c15490bd84be0b6419d50a585ba197c341405b8aca016a796c5ab1e5942762d590bca0c718747974e6b8b1a39aa38cc1070e311fee33287fa9f8315f47e0504585164272815c5cd20553bbe1ca90a494030114500425b83ea096a38ec1070e3913fe0e9904484ef170413b44fd8cb63bba0c9c4ff03250d2627e83488f6b174c3da451783e6145a238c12108e1417e0f8905ea01f04448314fc583f23f12298c1ed0a613e9627582b69f47074c7d2456b8b5215aa642c58d190919862de900e8beb07bc7d145d18cc2174215ac03b05690e361c685f49e6f195479b4351871e0d422cbc58f0b2d387601a8e1c8ff70c8c3fd8e86a13b07fc19182fe9e5b3cb481542918522427285ece9120553dfe1368f7e9cf719bc73d50bb9c7e0bfa85cc34b0a693efe32886c08e9f1d3c18145758aea15ec7df50b7873e11ca85ac6230905272e0fa89caa16707bc0db50b1873a17dc0fb85728db30e1c05886d8a15f0e6c23750ad8cf214e2855c1b71ee206e20d2c18d034942a63268520a14f02e476e4fbb87323eea2fec5c10bf9429601b80bf00f2005c1ae50a38242030c70950a18ce6111a84fc0bf0135413e0fb904ea13b0a3c012509b81720f9284cc5b7074a124c1db4a018226280284bc6770d9d425609681291d41424e1d183b6a123114c24b86850c16105a847c61b0c46)) (q (ReplayFast.packedGroup 6 0x1fd43c387b51682450416c9082888b2b3c2ea8e951d3a1fda17cc55905f21a9c356863b0cf611142348c650cbe18446338def089a2bdc57e902b157e1fd43dcc4050f8d184635387b90bae18442e0827b239e438419d911b0bf605fc0c1839d04ee14f42a9807911f6234427c91768f73184413d8c690fbd184633d8469202e460c6f744458ab20be431d86110cbe11143dc849b157e39265658c479dfa17547f44af589362afe2e68f2c8f732d0c1f191cb15a1111632f863b088a175c33c86d90f72170413d91cf21c20cec88d8e490bf51ee680b849b15e9111680b8c690d5a11143dac27b0fbd111624d84448c23156431d8a510c22292c8e485148c23156452882f9202e25846e78313136a31a41fc86ad23462afc13d91cf1be2292419d81450cf20acc3ce455985f21a9c31d877d230e15643088b3b15f63ecc1f887c50f521e5c5a085450f6a2b3a308cc470cf6461c2348def202e184422687b912fd311e33d9187188d3ed633c85d71fea3a744fb84f921722cca74ec6a703fe444c5674af593363ab43f08e171d2a17544ba47df8bb643241038fcb1cb20952222c99b088a264a308c77d202e126c308865f0d4e18ec8c385590fbe2bd475683f11e951f7e31d87df0b5615142e586b322ee3a743f487e704be23a43c3912f214a45344ee8dcb840e1eea3efcaf71d5a0fc433387e68c2318ec4ca85ab0d661f9c308877d132518468ae918712fd0be631d8611050618341458287149e26d46e5918714a2373c18a896105f2292c85e8515148e1fd42e28777234644b217cc28b149e373c17c8d4b062a25843ef91cf1bd304e46f84dcb8516319633d8c4788d247145184abf8c76111254ac7e90fce1eb43c38a950efa292254ac63b0a8a172c3e1852d0d0228c41b1844920351f7e14591a285f737a43ef863b224a197c17d8a9b150e0fcc2488a95153a319c7da4a95952a425c53d84bb14d5156633d846909f6318c2268af485f72afc2ac8abf188e2c548928de90fbe425c17d4c478cf62bec23491c4957f319c892865f1bd21f7c31d8abf07e6372a55fcabf224a18ec58b8c471622173458d8f2c957f37a480b91250cbe1f7c55f84910f2e319255fc8e511c6261455f85c104f6473c2ec833b0bf617fc724c17f030609dc7245125a24a28ea6f4d17d1bd1463633d8469238a29ea6f4cde9224b293c24884a51be13f4e7e98304a17319542de90b89bd32a1c1458a3a9b971f1c3f38efc988f372c32f87df0c762c545438b17202e26146f489e705ba0c4c80a8c47229537a62e0827b162a2c6c2db86b30fd21f8447487651c2e3a542bf82070f763a8c5864dcb8516463254ac3f30c762a6c54b84910b561acc3f38f830efa2a5217dc65f163631945a08de907e6197c31d84a5074a44942d68dcb05f6402c3be85cb167531961f9863b23d216ac35987e718ca1f1a8f4c3f30c763bf43f38f830efa2cda6f4c4fb0efa2cea55fcb1516222afc25283e31bd1453e31d8547229d31962528c64a02f07fc18a8fab1d9e0bfa2b5c547202e15aa8bec28b22f9479e52891e58982288a715ce2b0b263e02889c3a322253bae31d8eea9f6b1a843e287c70fe61f9c7da479186420a2c0938790a2ef18ec1f89176a3c7140c2b48c9ca2ab1e1c3bb863b083a455434051678dd21dd43e991668903049424051e1864a3fd2760c2731d813b6631d83f1089a1ba476c429b8a8e16a432c863b053514463cc8a6a85371fdc3fa91df11d21e1c288829b0d0545662d99158a29b2bcc8a68b2c98c3178c56483e307aa31828efc54709f21964351863b0fee1fd44748787229e1f1a825c3250a29096e2d98f790f9a067429e8e8f0bf508267278b0d0b7e3e044f391dd0d820c9485f898504f6473c19d814504b61e7471e8209209545d632e863b22e947762df86c4a3b712845688f050f322cd28ecc30323af38fc3cd50078b7e3e0472786c513f22cd424384a1162e049c2d99007033a06844cd827b239e051411c517589f2151c8ba51d5a33216643e751d38fe61d247fa51d18aa617ea8e7c27b067d47361f191cb87aa37aa8e4c7f30db63bf27dacfb50d65471e53d90bb13b947162268deea38704bc1d58484a383170411f51b584d608fc0418f7c8f7309ec2e087b9040e46d285dc32506260a1c2ba90bb1fbd46fe31d83f1089a197462987c6a37b1e1c31d865b0a8a3e0c20286809f570c547d551bb81da0ae28dcc6190a02387415d51b78106095a8dac083047d46ce3e785991cf146c62d991969f9312847e451af93e60f544e951ad8b7e1afa8d5c1ff21a546a65a484cd159d469e48689090049469601b80331a1543ee29390faa347126c527519f9c5a186c30e919ea3430fe4242519f82621284755919d8b46120a8cdd14b0e95466633b86d4a32f0b641ab863b0ee61ddc7bc87cd033a19fc15c80e508391ade31d8b1513ce1adc51d50b98aa642e471b460f8d4e1d243074919899624627f4cfe90fc140563a587f520293f062c28fc0a327464c8cac4cd098a2afa8c9cb1709862b428c8ccdf02ca35728c7cddd1baa104c68945598ab22d228c6ca87098a2a72864c5db2191462e1cb8472a3130e4c21f43fb888210fc1fd83729d6f1aac2f08eb69eab04c47aa4efb94f629ac77d8a94a30f19dc368518588121f9a8c1c44d12fd460666f917f82ee) (ReplayFast.packedGroup 6 0x173484e42fd82520cb4094831f069a0bf229dc53b025218441968129063e1ea457e89f9153a1b1e24d83130f7d184680686c704f6170429d863b040e08ec0ce86110516239477e89f90fce0b7418989d38e620aa2472c65f0c7623924bac3130809239685d84cd13a518463588129063e1842363c53b02520c7c36387a9065a0bf23d4c65f0c76132c8e346c7863e0d3480682fc8a771ab4094863b0a761b1c196827b0b823bf42ed8207223a1fa411d8b3511d24562363c49b0a761a84358865f02520c7c31d867b05fa176473c84691dfa1f9c3f087871c7e1b1c1458f4f12fe0fc42268c8f0dd11b1e33d84690c7629ec1f8844d01e243e478a8d3d05b219547f380fa85fb2a7417e899a8a771ab4094863b04e6176c24d853b040e44742e0823b1d5a06743f488e9099a3e54564453b863e0d362668a6b12ea0bf61459016841343d429d412982520bf451d8209069a293c74691e688eb1284186434d82520d3451d84c314450d361a686a10252082431d867b02623d542368e21061226d42cd896105063bf48cc83170fce11a48df8a30869b04a452882fd18c104a60948f4304110be62d586b2825b017c077412985f204a410490630b8e1afc710820b027e09ac71e4129825211d44fc828504120be4363861d0c5e0a5410486c116860a4c357863b041e0c2c092812d0262469c58b86a507e6343487e878b166a3e0c2e18ea7167a0d3483946c79dc2082223ac2091c560be2094c4c508ea082417c863b0f521b1c25089e716220b7447288e30526197c1858f23025a04a40128327219e3edc586853d0a8a170c7a08b0e8d8f42143638f0502622c344f38b11218626123d4c20905f21b0430e8ee088eb08247aa919285f311d417c46b789f23d2c795447588ea464a34ec5451f6d0be610482f905fa2c5458b86b713ce0c2c1938dcf062e26141358f670b8a1a7235bcf6304110be610482fd162a2c5c5868ee105f20a3458889e7064e430227ec47308850bf6764820885f308243518ec904120a34141865f0c762c5458689e709f20b7417c85b1161e150427e87db0faa23a436d87c50a1e102c35942f9961a13e4104828d13ce2c5431282930bae3fb458d86b7062e261414dc27b21a1082617e82f9053629443d48a3b07e63aa4518844d0412292c3d98e4f090e45bc52347a985fa0be414d8de314a11e5e226863b22cd1a1e1358dca85fb0be472782fc885b38dc1a58f1885fb0bf4145865f0536082431d867b085a39442348797166a2cbc579877d089a15a4596903d224637b43d487d50d0e14ba3cbc42d07e60bf4145865f05360824353863b09f21ba43cd87970efa44bc59b479787e60a2c31d86a70cbe13e4374879b0f2d394614d8e51230e2cd2728c42d07e60bf4145863b0d4e197c27c86e90f360a6c1048ea90f2f44bc5a14687858e1a1a216c2fd0516197c14d82090d4e0be431d8e51085a2c5c58684f9225e1e6c3748ea90f2d10b617e832108593bee1f89174885b0a6c17c84a10f662cd417e828b0cbe1a9c31d8efb085a2bf41f88fb3a20a44ba77dc2f909420a6c8ea8b350f322b42728cb431622378e25087b298c3479451d448181220ef214dc29b23290b4e8e9851485370be4169829b1d6a291a14dc20905a6292c17e82f92096151c2d486590c76477c14d8283136a194c72842d385f23ad4169440585ba0c8c14586590d4e40547e0914a85a7120416e82fd0646082431d82d318ce1fdc3fa88e90f0e2cdc14d914116590b4e17c84a104120bf4145832309020b7432c86a70c762b2c28a829b1f6e1fd429e873b0f0e0b4c87c868518c2070457987c7215a101c202834b1bc52b2e2668aca8903120475a82f889030bf4191828b041212046314b37965e3bac59b4c698ca6128435f859108f9319e28a8eaf166d318e4f98c2d13e1120617e83230516082417c84811f92318a240c2f90ca60bf4191828b0cb21a9c31d81ff09421afc2c8847d07de0fe421686130d9612041824c63932a2644616d1df0a29082617c90cd04120bf480382f884130bf461682f9098a0822616c2f915d312848ee4a958b7e3e0413d833f0676047c179827783e23a3c13b490783fe0c443fd47df84f6096a3cbc3f307e22ba2216c67b08d213e4631844d15e50bf675f8a9d099a29aa17cc63b05f21f7c483842d152a293c51d84910f2e292c2d586b30fc21df452482fd14452a5617c83210fbd241e31d8c67085a0c845278a310cba1e5c5258a951df91ae627d82fa885b319c2168a3114a2131c511442d8cf6319c23486a70c76197c145832316922bf41f8844d085a2d0c64785ab0f8e45dc3f3853d0a8e3eac7ef8b35133610ec4fc442d84e618ec77e85e3089a0fc4191890b120e0a2c32f86a70c761fa43f387250d721e1c3e390f90f8613e42c28577185a0b2417082df05ba14f459a842d13f210ec2de837f0caa266c1338521062a02a40ce822c98cf461c1908c65864a29423efc7df230e1e5c54b877d1df523461938a188fbf2a7450c832705f10bee2a2917685f30be48c682f91536461c17d8a9c8f6b3ff48134611953a2a6c17dca190cbe18ec6238a6a85f30be417d45598b7a474217cc2f90ab22d048e68ace8ab318ec35682f90ab22d24527865f18ce11144cc86110bae170413d91cf21c217ec0c1839d07c918466348b3b1d5e)))) (q (q (ReplayFast.packedGroup 6 0xc44753460f894618ec32f828b1d3a11144c383f30c1e1f5431d81ad0cbe0a2c3538e9105ba398274ec4a3088a3a744c3cf05035a2c744c789871d4f38b432989ee9d3b128c782863b035a197c14586a707e63a4416e83111cc2439c4cf4e919cde128c7828a0f166e280a737c4a313113986251868508923b12478c5c12192081c639826d137217ec2ff88f11f9539463cc8b52890304942404e4989461b12715c5c10bb640b22f6c3db0b5a17b26e5c39506b5319e1118728985b17548894405892a10124b9c4b512e51ec617587b0880b1e1c20241ad897206b24f5c25f1d710e9e2db83a685a709ec6e541ad898a0b4c17a81ac8d3710ec0da8f370a7a0e6434182d905723f9434d49898ca638b24c3c63905160b740d08ff50622274c3a542d3898a0b4a202c453232e1a12169c4b9080a319c191828b185a393c58684a30d8a38b42e38653130e0b4c4f4440598ce04a425191dd0d8a38b42e38653131210144f54ded89464772643c5ad074a0f6c7fb85e898d31a9c0ff85af0f3d319e24e84b905f92c3e31c90188f6301e41798099036a08e23d4c08304ae0b0c2ac8e588e370bac39d457585d6271a29cc5c71f01080e103823a83930a2c19185751cfa2c3c58841ad8e3604a40e481ad064619ec24f81870f621ea41018c670a711ec63d8818704d619ec24f898113a3019c0768d308f6319ec0c3849f0a732c041a141ad830e18ec0d683230516197c24f80db09e21cec092844905b21a143ea87d30e92385c4e841ad8cf606b4623853904560d0a0e4c1c90f61319e13f827b093e1cec1798067023634c2630c20704ad2c064c0812309e1072638d8129039209cc0c38539893e318462341c98252061c094871b039214e22efc6790bbd14e633d83430456311c24f87cf09e216447e28626845701bc03682f283931c6c0e4822a86e3061c19e422b845604a211ac187067d08ae634826b04e6097c191865f0c7619ec63385cd0a2a08d43fb87f503fe16bc39287930f0e0fa42f585ed024a14f42a283d1093e061c0a7814d09ee0244076844906e208ac342819d05b23fc419e82470a72132c5804c6992ea0bac33d849f030e2602633c4cb1609260627890af09e508d626589808393072438d422f845e08d42d24c61818a13ca623c49f030e13c4279845b07cd25e61588152839304a40e4897893a3436c182498d840e446c2e085db1d82189c11d89b911e125e624f818712f203ac3e74979893e061c4bc87cf09e213cc2ed82730e76168c82c845b07c226e41748e6f02a51c6e38d8a8f064e197c31d8c4714d125d60c3834291e307cc4e347518686091c19e471b8cbe0c8c38d831d12ea1d42400c0d721ed1d4631d8c4713a11c6e094871b10020b5c094818705160c8c80b865f0c76176c139834305b20bac17487510d0614f431386010b2617041ef83e11372204403c475186461f4c70b8e950b021d42400cb230c76061c47888ef0e760bac17489c71002263448dc5db21c1200616c81870cbe07fc3a88685089213d23a8c32305161f543e987490e6e45b4182473b84e60d0a38dc31d0646145431d91c88a9f0b6412f8342863b133456242d7899a2b02101c97518c1080627c83572269072619185150fe61d243fa87870e761fdc3c9828b185a173414c83f90d46197c31d849f030e470c06d87cf21ae0494095859107d20c042bd8585040608040ff831d18ce1f1c3a987510a8a153c1fb83f50e36072416b803d0dae2004597891a92f3127c0c380db0f9e2b7c09285d507d207fc07589a2835b0c8c31d8af505160c8c80b849f030e1f3c4bc80eb8b22168c820859904d63f2c4dc81ad01d525e626689788bbf177c29b4481a23e053c1e8848098cf1a042f4844922b5318e8978feb2189318626589de825304a419682fd167b29442668a22966f18ec27c8fb2965f195487d4b2d85ba1a9c308857b0aee466c76b4b118aea3a42587c7e10b0238fc7434af38bbe4042525c6790859291e250919e85fb04a419482fc825b004c096479185161a940938791224e3f4a4cac0df01f526462eb82fe91cb0c547a785d79d9e1aea2acc5d70ab10bf6094832d05f91a7616e8fb08d3706d48b542fda32604a419682fc8ad718ec1ab856a8a231284222c5c70d890bf617e869b0a220a2c222865f02520c7c31d820704d646a475a85c71f9238f411d80830586398447289951f16318c59682dd0d392396094831f16862cdc7698c668d370bf457491a8888b04a419682fd088a1444353828b11ca264434d8b4915fa3ad477d8b348d3704a418f851523be1a6c75a84cb15e526464728b4309962bda472c3f911ca26444cad1db169126461fc88e502520c7c2e685150fee264475a89991d3a0f8c56783d5190d26461458129063e14548ef8b33132231a41698c6291cb2d045a1899518d227cc202c3110809144654b8a9b1d6a1444549444585fa197c094831f15d22a6c4cc8b490d36111427d857d16763a543fb87f30e923ed217ec129065a0bf23ddd16b21a91846350863b05ba0c4c7ef90d30fce16148a5453b8b561a8431d86b30d6e1fa43f388e90f0e453a17ec2fd0a7604a418f863b040e09ac30888e516863bf43f488e9225e2cd43dd89f907c62b4418983d51bb5239632f8129063e18ec7248129063e1ea631d8af48c232a7457a8a96869b) (q (ReplayFast.packedGroup 6 0x10f45ae856b16a6325c3e9c44d0c7606b432f828b0d4e1f1c3e286e91db21d2c3ea877501ca43e420b82dd06aa285479b89ab029a07fc09287c386420c1221ec49f0d4e3ad47248e910b8e10f46ef47b196162c1c75a8b3715fd149e0d681af0e3618ec32f828b0d4e149c35b8ead0fce1e1c3e385771dae2bc458e844d0f863d0429e89ef087623944c7471b87e60fc457845278a4e18ec0d6865f16560fcc3c84527835a197c14586a71c92128c22285c31bbe261c1f98e91087b0c4474e44059cf21664723425b8b86149a0d7cea9080a387c21e825b080a121c4f581af0c76061c3e784f10b321674224845f09361c6a39dc31316591c6e35688f10f6110f612d8405035e06b432f828b0d4e387c243871b0c7619ec0c387cf12f213c4279873b2202210c224845b07c20b64174868513ae1f5427c87c5081635840b28ce4880b10143e9843d05f91f4e4f581af04b6061c24f84f10892117c3e9827b1319157e0b08d3e880b06bc12d83f90c7619ec20289790abe0bf238dc17f0e3525e62de865507f2061c24f835909e61cec23e90d720b225e4837440584b610141fc8187093e13cc6b4847d10860594677436386ae0d8a3e9c63b035a0a2c3d88f4112ae0c8480b47b1835a197c50a89ab05ba0c847988ff4887b18ec4f58453035a10f47a084b713b1157e2af83590f621eee2dc88e48f6306bc2de86550c7606b432f8efd0b6e1fa43f387650f0e1f4429e8e3706aa0d8c4be4359a232005c1ac455f93d610f60d6843c86b316f432a852704f6446479b843b036a0d642af87b10f75101617e89eb0c7606b432f8b1f1dfa16dc3f384050fa52c7e5a985b30c760d5c20287630fce0d8c7588ae693d706bc574825a8ed3059467546dd80e23cd21e7c3a31c810d8e1e99092835f0c840d782fd092a06bc17e8363079e114c31d81ad0cbe0a2c2b5843d1e82405c75687e70fd61e1c36e87d10d0a14f42a282d90ed20f6c271817b0ea2177a3e9c4b715ad1da65a589a10876282221ec4b715cd0f3e229863b035a197c1458b5d092e3d041908a0f202e269475685b70fce1e1c20287d122422d321b1c36304b612840d782fd07c612541ed8e0a86c706bc17e81ad045712dc57041af8642096c356849f0f9e16441d085a30b32036c0928e491d4604ac86b818707f2470c31d81ad0516394411585ab202e3c5c18989d910b221544ab87991dfa147450187e913d606ba115c25b07f2470c0c3849f0f9e435c06d812b0b22392435683a10b4616647518e510c7606b432f867b05161a9c5738a150b5a173c1ea82dd04562c7c5ac8679087a11248298685088e1f6c3e983630ed21cdc1e7817705a910f633c84ef087a11041b680f5188f01b41f3422b893e311c1158dc4835f06bc7e54e518b32168c2c8825b0d5a06b41458e51202e3c5424d81ad0cbe0a2c29d8efa9e2b440c4158b2e9df703ac4cf4e51928a2b9c5978e509d4718ec0d6828b16ba0c842db8efd0936405c30887e9134a283c474876522063a8c5a649eb8f2627aa762c5c31f01387e24a82fc963f15148de87bd0bd1096e754825a9497170c32884530c761ddc3c38e1e90d312443c8458388a60fcc31d90e51d89096e0d6825b1df62cac78a82fd092e3c5417e8453035a096c2c18efb165618ec32f8f4113de2cac31d84a50b6e3bf43f38787080a1f4458e853d0b7a195421d8a4b0a4238dc4c78b1f1cb20d2c18a88689e83197c16e83131f521a1278ac1ad04b6160c77d8b2b035a061c1458321202e263c13d873b131a0bac2db861113dd3bee24783f31daf18ec32f87909da70edc1e884f49d9f1a1416e8a148b0706b412d85831656126c0d685831d9e096c5958b250b5618ec35987e11c7e06b427c8b1d1e9e18444c7868713dd3b3e0d6858304b62cac24d86a7051618ec32f81ad04b6160c5958b250b561acc3f387c70f0e1fa43b2853b163a3b3c203913f158d3b3e0d6865f0d4e1a1434082dd0a7a27bc21d898f158e07fc2e783a68b07096c2c1479186421e42629ce3f0605183e1f9863b035a197c14586a721ca1ba43ea87750d021a1420b853d05ba0d547b88a148b0706b42c184910be1160e1f9863b0cbe0a2c353860f1d5a1f9c3f087c70f12160c09390ea8c1f06b42f8c4c315cd096e0d6860f05fa114c2f8825b18a6393c6ee8b1d06ae45cc6ea425b8be216fc30782fd08a618ec0d6865f18a6393c7c08b1d13de0b741888685131e1f6c13d88e904b5314e7df8c529d8b1ba43ea87751c3f45943e84c5389120fcc2df84530c7606b432f828b0d4e3e0462782dd0d0a1f5487284a909f22b5a627c201140517c630782fd08a606b432f85f1189e2c942d6856b07b62c7432885c31dae1f443ed87930bd2173c5634c4f85fa114c31d81ad0cbe19ec14586a71d8a19442e18e1f0a7a1f443ea90e518a642dc1cf806d02fe0fb45f984d9189d17c630782fd08a606b432f8ecf164a3b4c24385ad0ad60f6c58e86510b863b5c3e887db0eca1e4c2f485f10afe097c1de80910446263c1038e3c9daf14f42a28a4b163d3b4e782856b16393b3e25682fc9c3f12241f98e3706aa105c3bc87750eca1e4c37484fb0afa292c6438e1e9d8b12241f984531d4e3ae62548ad69d4f18ec1004e9d934a2cdc4cf4e61941e280c587c4f91f5e2c3a307c4a323ba0c843074987931e) (ReplayFast.packedGroup 6 0xbac5258e8f138e0f7c2fd86d90add14d63ef8a6d0fa627942d8849b06ae23a42bb84f90d421ec42ba853d0c9e28a43e989e50b621d9453e84f90d421ec432a864f0c3618547578aa715b615fc2e48535077e0e341128dd4954f1e7c1d083a51c762b0a3efc6350fa6274447487df0c9e13344bd47b18eca0e8c3d88c2c8fbf17043ef4a7d8b0e1ec2539c125225129be77f89e494db3c044f243cf86ae0f3a52acf2b0fce1ddc3f4876507e60d5c84c84d5082d129e2e0827b094d2796329864f13ca23c45af4a2587e22892529c3f306ae123c20d4a4b8b823a3c2ff4705819603f43824a258896105a4f5c357226e15da4f1c6a305162f6474349db893e061c27949d193b627ac4e8864f0c6a278c5128a29864a3d8c5394a25893617347968a2893d727444f2c64f0ca6133457149d38b52126c1ab89d31dfd278e3278add13b713344e849d783fe0c5486949d191e227424e9ce9f227d27463e9864f16b616a43298b5f09360d5c77f87e90eca44fc57247d587e644f23e9c7d50c9e195452986550faa193c7b18aa111e22d4433287d306463bfc3f08e171d2a175456a498d8cca0722478c6151c311f567b187d50caa133447848e5899a28923eac7d51e1623924c3c12711bd26063f38efe92f316ac7ee48f194da039451248e58caa1f4c3e188e5024a237c0988b1c91cb19543e18923124223941088b1c91cb130c56b48df9a1a39fc77f48db81ca2a22434c61d0c3604c475585a309091f5643487d50caa236c7a887c291b7185436848698faa19547b1832d0f851f563ea865510d23c043e948698cb23abc74a85d515a51f562668655064a3d8c53647718cb616ac2a28a328a5f16ac29787710d651f4e32a864f0ca62d3c30e8f231546039452a47cd81ca29923e1ca5701ca2a923d8c21b077d1e663cc8a6f1d521334553479994fa29bc2638ebf154d1e5e1c883748f2b09ec8e04791811604ca39dc3c51a751cb60418cde8e370e7483346c589421b12376c39d1de11b4e0e986ec81f303e407a867301c11ae632586be8d3b35846b3841319f10c3e14a830e8d3715d41ab91368cc311242098ed28c233d5c18b81a113a61f9a307c3a50f3d176628091e28b0718bc8dc457d8c8a3de22bbc6451f2915d632287cc8ad716d47c44551832e417a101c26b040514ee2da8f89034231fa293c541169914862d9836289c7126c3df44a7868617fc1748574887b0e6c1f244198da21b4c30a858b1c4d0b861f98868835f07fc4ab40e581ca387c353828b0cbe06bc170843d08320b7425384e2883311341f8863b0cf61062271c2e101ca06b475f849b1429129e07284871e0a47747248e2d0b16171c30a86cd087a11341f882e10c7606b432f828b0d4e3a74730831105ba316c899443d835e0394170843d0e763afc0d681af01ca0b8421e8487161647747828b0718c62bfa21ec48f092a126c4ed8129093a278a13bc27b04ed106687c87d50f8a31046478123080f43cc17943f7862226aa170c0e51c3e19ec0d780e5090e0b821fac5f116550d6603a8c4685c3061c58084f109e626041a1839b00da274413d83e685bf1764870419383de0d0a072cebf035a06bc16f83f111b6237c38d83f507ee0fbc072863b0cbe19ec1458ae91616101c7a089e51dfa16dc3f487e70fc21c943c38e3f0d0a1a0417091970a7a2bfc2de83590caa260c290915503fe0c5480b819d01d20c0c163822d0dee01fc0c986d6880f0fc438d8ae9161618ec2248453080e04a40c3849f1dfa16dc27b87e9157a0f443b2909285fb3c3c1df42df81ca178c31d865f05161a9c17e86b7087a3d04253858509f615dc35987e70fc21ddc3c38e3f0832105c3428681070a0b7c2a8872d05c21bfc07480cd0f85129e32f82fd0c761a9c14587c709c510f631d865f0d4e0a2c17e81af035a114c22681291dfa1f9c3e387990f222bc217ec0e5035e19ec17e844d087a11a42538c8f01ca06b431d865f0d4e1134145820116a616f43e287970faa195476744a78cf606bc21e846901ca0bf4226863b035a197c14586a70b7e3e047278c8f0d3a313a21ec1af01ca0bf4226863b035a197c14586a71bda08045a9843d09f6323c64b8b5909ca198221ec0e51bda06b431d865f0d4e06bc17e844d051608045a985bd030e183c595849f0fa50bf631d81ad0cbe0a2c3538b0b0b7e392472782fd15fe114c10040e5835a06bc07283f111c22374583871b087a0bf4229867b08d218ec32f856b15fe3ad45858f411d5a383c4f287e70f0e377434d83151305039633d81af087a11a417e863b0cbe0a2c35384a70f8e0394271c7e71d59129e2298c8e81cb1a9c145865f035a06bc21e82fd0a4e114c33d84690c761f1c3e291771db21e543ea853d01ca1a1416c82dd1d4e383c2538b5d142a2d4c35c83db0caa0af45ac84e30f2e18940bd858b0ea214da253c4a1094e19442e18796894f129c58e452788a619ec234863b160e149c58585ab191e3d2c7ee45278c76114c5878aff1d6a292c32885c315e21d8c3de85830afa321a21ec527035e18ec0d6865f051610f475687e70f620fc458385ab0a7623943088aff13061a1c4f247b1893e18ec32f828b0d4e325c3e34799893e325a21ec527035e06b421e83f116162c1c75a8aff0f322af221ec1870a4e127c0d781ad0cbe0a2c35387b1089a))) (q (q (ReplayFast.packedGroup 6 0x16648cc43ab8bc239e458184b315ba03ac1d584c3164110062e3820b1f3e1afa1ffc4931d590eae24f83ab07df2d6c2668adc87572b748d984c916050b7e1c7837485a70a1c321899083f700e4356859d0756457a095c6ad22c21212075c5791626292c54c86d501d62d1425084451e0a265c59885b502563fd40d0874d038323a42be412b8af22c4c0758b4509420eea07dc311077503ae16980eb1d522be2075c0eb090e1b545258a99159a0b4c095831301f627d2095ca4b15321efc52640fb8b6e07ec3b38a4b15320c544cb8609212644fc1e882df167d03ae16983ef14962a640758997062a15e4589812b0bc2293473c8af901f603c469940eb838227d45668901120615e458983ef025604bc75086ad01d6432459f83e307aa1f3c57c8e53204229321f7c5791626240c48083ff038227d41f780eb80720eac1d485990b461644075826b236a3ca41998fe7004907061698299065a07021ffc6d50af22c4c5258a99090610041fc8af90f3a265c52680fb01e20ffc36389f487ff15e458983ff2232182482d849b1a6d1e7636a821507de27d45258a99050e405a1f7c641132e292c54c83150af22c4c48189d715f221a41f789d113ca1e748408a4d01e22f1445349e5932e279443448a78b72292c54c83150cd6229a4e8c9d713a127965988a4b15320c5482d8357093637424ebc57901b62c4a4e8ca4b1532265c18a849b029a053c8078fb919b922d62dc89d68f3b0ffc20085910f3921a62bc847f16251fe61f98f208af3130c56643c18c821eea1dcc3c10af20ee22b7c5030a0215ba387c099047118261aa83571e6e2cc22fecec702f90b4e2db8a4b15320b4c189831513ea265c3438b310c122cfc1698a4b15320c544cb827b03f61d9c24d835701a6181c29e819d1d1e17f2303ceff0c5215da169cb4714522d1c4348609167e2d1c5258a990c0a0b4c3f08e1713a23a52169ca4b153207fc4cb8fdf05a5181664d86050c0e38a2302ce950c0a326a304cb47149a292c54c85cd0cca0c8c7808e948b0b0c548224559864640aa0fdc1fb168a1fac77f41fb94ea2d1c2ac8b3f0ff2161474b860903f5161653a8a3683f707ec2ac8b3f14ea2d1c2e68a4b15321a9c2d689e50b1107ee53a8b47116a1e8c5258a990d4e07ec2c281ff132e09ac2e3823b033a15dc5988eb5036a2c4c4fa83f30c9227443874a758ab22cfc3d18e4f166215d429f8a74916b292c45a8a9894df16ac73e49e587462b32169c9f505a63a0c5984559959a2a0c5258a9914de265c0ff82730d4e16ec1d189e50b122cc427d855916712a0e2ea85d3168e29d67858b3894df176c8708e2b073a081c2e08273156608fa4f2c4f90b660e8c2c448698baa2b320e0c1c10dab292c4348a98838327d45258a99038227945a287b3219a393c3be8b3f166215a459c853f217e37346cb89970586171c7c68d870c2a0a9c36a8d150b363f324f2ca4b153227d41898dce838307045378997040e2792537c9f514962a641888dce9497292c1854a6d83e606e2525ca4b02622c4a52ecd3302ba337a525c4c5168e3a345a2812511bd28de5a38a29864e29324f2c5e11d2527463328a4c91771ab489848b585162932453c28b0d421ba43f08e7c90d30c845264817807200d401982be8fa73b545dc479d87562cba32ac655146d1b4e52e80e5155119560728a828c9f00fc369403991e200e22a5c1311f310ace072831512cd098e09c8342843717047bf403980721f4c32780d38f3a15d201cc0390c6a0a643e982b30c9e098c24985b10d4215342a584f907e60d5c77f88df0fd21f9c47487650eee15dc8b190991f22294c20b914301a602ac03f81090caa03a437e86f1119602541e3821b222519561ab83f3091e16c477f88df0fd21f9c47487650eee458c84c8f9114a6105c06980ab0212303a131c2b3007219541318f63152210760728a4484c7098c32780390566107453b87ff81ca28b23e6c5c120591956327849b05661f4c2d881291fba1f9c31a878706ae1ddc8d890908ca7297c0728aaa8c9f00e432982b314ca03947b18aae88af1f34557441d89361f4c2d88f2b0fd21d948ab87d306ae195424f8dfd071a0d7c1b08e05003a01c41e2809d19dd0e8625b8ac6807318d415986590c9e1f4c1ab849b1dfe1f9c3bb8787083a1fa447485770aea15342a5853d1dd61d943d885b113a2186c25c8129099a132c1d0802d077e0edc055876f007222d43ff88bb114e205c86c441d88ae1a14083841c8c9f21a415984cd0ca6193a1d0c3a11c7521a643489d0874f12d42588a66840b1d9447485b109f20d5c1d183a70aea15dc1df818f14fa153404081a30e2608124e8c4c51ec627442668a6893a30acc0d687df899a28823d8d12f0f3b18a477f4229845a02a4114464f94ea06b4515436388a604a2131c61b093e04c48ce8f5a84c3098c13086e285670d8c25c82b286c7193c47887d313ca16c41598a6f0fd21d9424b836315c917f613d85fd0f3a0f4404883c08a6b08846d042b391e2193c29a82b30f6226a2159c64f11e214d45a382b313a11ec631a864f13ca23c429a8b470f62126c49f893b218e2ab43dd8a628f632ca430bc4c315c914d63278535099a2b32159c187056514d63e989e50a6a1fa424d8f2a85671954327861b0c32185c30a85c104f6446c1a182b305d2) (ReplayFast.packedGroup 6 0xaf430481c50c3218bc15d85070a0224040dc807714da067454c81c50a06186431782bb1cb20af440b86210a02039449e869516a124f60e28a09024e163430c893d1c4e2caa49ec5010a0a0d744fa893d02862af40aa835717912a6628083150c0e267a480c1c50b3e16341358901047d28265ee8bbb05962f7a480c62f102e186448049d78a0639642ca859f0a02141c0308043037209ac12b49a19c362fb2481c5030e662d640e2862f0c32240c61b89d713420af42c189e58c120aa24d0c503134214045a58507037a2eac50449d78a0616542cf858d04d608ec11f892b9cb246da481c5030c5e3c8c3cc8929125607142cf858d0c320c5418989a1141209ac48147338b1a305a154cbc70596306a0e2c1c5193a1ccc0e2858d13ae0aa417686270a4d0aa6317859f0662388c12f86190b1a389c16c850114162a9c4f28b4d1556283c1358313055226924f2c58d038a189a4ebc7330c32163471381c50b2a167c28085070bf6149c59082ef05da2c7c0dd8a0f155608ec18986ed18151cce30c858d1c4e29342ca859f0a02141c4eb82ef05da06ec53a8b1f0e66095411d831f15322792399c6190b1a389c399826b16023172590c73316b92c7e3178f22959b14fc62c4abd957a2fe2293c9d70a02140c1d5852716a92af65f6852b180123864708c9c950716c431f907f1e5529362818507207124f6281850506e524ce214907891c3308c2958c7c8e6714042818abc8ccf3274638850d182518465268c2e838b071458f82ed1eb2140428188e11de2327c2cf858d0c32389c11d86110cce3172376cb4d0e66283a333c5011641184603582cd8b3e18bc56641c591c2327c03781f9109a384c58f82ed1eb2303428085031de224f41ce83770dda1a4433d8507039e0b642cf862f0b1a186419883371c46389c49981c5180e306c1358a82838b18642c68e270c5e167c71185010a0600fc0e28a5714b629944de8a1d0b5218fc1438313181631340e98666838b18642c68e270a02140c3088b4b16a6280c0e285ab0c860b32308c6190b1a389c30886470c7e2852308c5a909ee121c30c858d1c4e18440e282cc8c23140c5ac8a09050a184413589a0859b00fc30c858d1c4e18bc2cf8e23099e2a9c1668c7518ee2fe40869076954f140450a8aaf04d62a9a166c62f0b3e388c166826b16010b3601f8c49059a199a499c6190b1a389c280850316aa24cc5a68a5f141e3d245ae8aab0c8e0c4c2d88c1b189a071433348e1963e1a442c68619165a23841788281165d2386310862d0a060114024892b0886233476588e0965b1bb42ca858d163e17fc1f0859f0c3226e41788b2e8ddb2cb418f85010dda2cd458f853d0b3e1634176833106523d644fc8a9d04762c4c4cd4b2d8b2a167c281850703f2073c12a86ed14a2140459a8b1f0a7a0b64317858d0c320bb413589f91c4e388c4cd82850c8e2d24580853a8ddb2c7c34885030a0e07e40e785950b3e14042c6861905e21bb419883331372095c7138ec301720e7402d8ef08ddb140c28381f9039e16542cf850104aa2cb413986ec965f389c02d4b2d963e0bb47ac86910b3e18bc280858d0c323b0c19b8e271c4608ec62e8b219506304a159c9a9056625c258fc5030a0215a40fc87e30b1a3b02589c56b23ae3fd2581c39f16052c3e0fc87e2960707dc2b749978a02141c4cb421f97de087c5fa4a8396022a0c50a4b019dca0c5c18a89ce95ff16542c685fe95f32dc462583b118a12bde280850506bd2bc67818bb695c72eec5c3815d17b52a662808ae3155e2a0c54c4ae38a02381c18b87e1181638fc0d08ff515492b7631086190d2d2b6e2fb834293c31404283803503de27840dc43758a06141421a837495a70c5c5d54acda12a3aaa55ed0f116a52a9e54189ab15330c446054a8396a606844d54a758a02140c53a4a7f854a1c624fac5070a0a27d253aca030a7e2822333cc5118aa1a8426784f717ea121c057810d0d7641e43f384210ccd29365d284131851292e2c68619028a1afa51bcc13186a08845bf406f8a02140c038806f0ad928a61ed899a93af140c4eb49f58a3a375a4f2c5010a06454a4ebc9d70a8e14fc5ab49d78a02140c6e18b5093a3179c61a499783de06e2399c1a113490aa6143864703fe06843a387330551240e11f89019fce025c75048b98a821762453c5030a0215a431086190686229634b839f0fc921a606e904887d70e6c1f547e3873a15ba3e7c5930b3617ea3dfc12901d51e761b186848ee316dc31b8545203a3ab236cc5650ace01e236ac6150c3614822eec5dd11360174031888707ce0f540248043079b33ac1e68e008d8f18dc3b845dd910e177426688a48bbb221c80684c9111512163398472880b017c031846e8657177433a86d8842310141958485228e0842290c0450092111a012c8bd11720092259c28505ba1022108c21109722b2a242c32b080a084426584cd156d084649a8931042110161958aab099a29c2195c32b0daa0cac53884c9080a29fa195c32b0d8e12cc0988484896712cc25b84c90fc62bda259c52109662ada290c7e311fa23fc29046c78d8e461c53f46d594e212dc54b46c7899229c2304c0d51eb915f6024907489fb03d427e4579895a12e4594421182620842290c13121c50fbe24a852087570eac1f742018c8a12541004485a342)) (q (ReplayFast.packedGroup 6 0x13e2d99004801305644eb8009009e2ef40a2814117a210545ce40c993ae0d54578404f8012013c0ac81411805013e004815913ae013c09b813f173e10545ff404f80120564316862f01c61384308862d0c5e038c02780090b3a051452584830192029437b84eb163605a45f340c989c22e0c4eb84e1028a10545cb404f80120d1c02780c90dde05144eb83691762105464646f782d22f921b4c9d706d2103c5d946ef82b2184612b8bda8193275c0ac813717fa104c5cf404f8a0e002428085f502b2013c028862d0c5e13840718137049a03221a3c159068e150e5fe8369173d0d1e004862d0c5e04dc07184e1068e028c5c183691729138601885070a0a24f21b4c41313ad0d1e4eb81cb86aa1842004c15913ae0d545bf80a910d200245f781cb028618420e5c9d7076a30c2004cb7f013e056427080090e560cdc5de8b8917da0b3c1268bf6801313845bf809f02b2002412483371711002627086ef13ca21a41b982df02b2013c029805113ae150c19b8bfd17da2af45fc834708520da4384875d0012072a2a1c4e102b20cdc5de44e18dde21a40ac85430c42279430c869906e60b7c27084231469150e39585430dee2f5c1658c228def1cac19a86f686e71884316837308851bbe3778b7e90d32dfc0558c891f4a21a2487c5950b1a1b642fd486982b2300a377c0ab19110dce1c7903a82b3029c0508ab10dde2d840ac8b63214e27f20acc0a715620dcc37789e516fa02845b0824916d6281c5bb852b121e010c4348158921f275c2808503006a243c2868b6882b3029c5588b651562029c1b980a116c209340ac8b72956302840418b98940f140c282908a93cb0e744f24367868e0d9a1b9ca0701060dca553cb9302ba2f3254cc37b0dcd29d61bf86e694df14042838ba30bea2e0252dca4d114d281e05680a716d9281608680ff179d27f60aa8b64914f010401f8c1c902f042c61e46f79832205c61c42658a0627f450382650a8e2812064cbf717d609245f6818d01922e7c5de82cf038e2fd437b88a6940f140c50389fc94131bc404a49e58a02140c2fb87e493af2bdc63849d1993a274464448d398f210ac5e844279562234a211c9d70846109c5e549d798ee10ac5e7439182263e3a1bac39106e92686022804908851afe2c686190d7d24ae49580ea927b010c7b7492b8a02140c81f42df8a06141416f490386c61162480c07f01520252460c07d0129229e15380e88fc707e434887e28b0700fc0ec86e08adb001c04a45418c5e186415e8a0a8a4f08947d14373814202b45c642658a8214fc1d542578a4e05540ab8b84838b095c2c1831f0b3e163445381c504d608ea0e2c257063e160c460856d0642229c4e78501120207144b881a106e60992480c3211549230612b831f0b3e18bc71148b98086011c12e48a78b2a167c2818e59141609522c1c257063e07142ca859f0c5e140c30c858304aa396415d458384ae0c7c0e2826b0b0522962f58e9b14dd205e1678bc28b0716542cf862f0c32160c15d899704a909966048c11058e0994603456d914a071412b831f0c4216542cf858d0c32095413286950bf6205a12bc257114e23043108619038a1a5434b839f1106140452b859f0c5e16342818e2706862994090805b117215b202dc5950b1a17fc061805a9183229c280825714ae07142ca859f0c5e163430c8e2714ca205c2fd85ff0fc622e60f9823b0576259c56989bc914f095c452c88111060714310862f0a02141c30c88a50d2a1a5c3ec81f70aca09ec14080790372047415d90471379229630c858d1c4e299428081c50c5e141c62e881704f609fc4b381b9062e0aec4de48178a06296c2808a571172298a3ecc6210a02140c30c88a50d291cae281850703d2073a2a1c9a117e1149e5de8169171113f603f872886e70714310858d0c3214f431386950a4d0b3614582a983fe2642132c5030a0e07b40e742579206095c6248733038a30dc154826506e639141664373838a0dcc61b82a910aa0b321b9c62f186e140c30c82bb057a39644f24265838a18bc30c84fd178e099430482bc84cb0dcc2a18c2704ca028c0548b8f01062dc2132c1c5186e0dcc27e8bc70a86309c0f08a150a02280c2d8863f139e1f6439591ab04c91f660e28c370a86309c0f086091752041c3a080e505cd150e2808a03038a0cd413988a7159a283a27ec373038a30dc31785010a06141c30c803d0596040460d81cf04a2091c72c81d103da2e3c61382bb18b2028c4298a0314ea150c1334373838a30dc15485030a0e0b6c1b98c1b039e09441238e5900e62e3c6138c0b208e1f645e3816917c223045b8822100fa1ca21b9c1c5186e0a64280850705962f1c1b980f500e604440dd8ba086e70a640e28c370a02140c283850501aa2e847ac81bb18b201dc295837318990aa602280470551095e12b85950b3e1634281873309fa3214135892b047513f63178f2307ef2c0455783f71429095e48181c50c5e186415d89d70a0e140430c81c50c5e0aec48081b900e601dc5368997127a140c30c81c50c5e0aec72c82bd102e18842ca862d0b3e14141668fe71d42095c045860906e6282454c815501e22af454281870d2a13f254ccbc117a614ac5e5493d8c32071431782bb1202265c2818e59057a205c2ca859f127a035c750808b04ad24f60e2862f0c32) (ReplayFast.packedGroup 6 0x1fdc3f987491fea20fc2f282c48a53241c42745239046096c40a44b39046213c82291d71c4910262e685ea859b16fc35c42c5894220e2155c323062a0b32130cf570c523892102c037123a168449640279926003e00785350f6a052c013820510b607fc7d587e909f21a8c616885c840b009c00787b50a6a3d8c41681c98342181a013c00f09f21ed40a585350392196435181ad004e0814417830b026220ca102cf630392052c0d6888502961a8c29a81c90cb21ed400784f9004e06b42ea849b1dfe08143f440279c0e0c5c16e82852309003e3da814b0a6a072431b86590d46019c01b806909661f9c3c3802705e6003c438883f05ba0c5c1558684801f009c25987e11c7e1ed40a581c9001e06b48f0882c801f009c25987e11c2e052c0e48035006e003c29285230c3a16f4162826110590b1625987e70f0e052c29a81c90c6e1964204868505ba0b12204c5350f6a0c5c0348067004e0bcc25987e70296072431b86590d4600dc15582c59e46216a155c73105ba0a1420482ab082630ea007c4b30fce1e1c0a58535039218dc32c853d0d02113425987e70f0e14d40e486370296196429e868108921a0c3f48793058a1ed42dc8067001e14a416e885b10e6218410783290aa619e443b85cd1fe614c41fe4529896607240a580270fc2385c162882d108a154c130c849064e1452013c4b30fce1e1c3f487930a6a1ed42dc814b039218dc32c8035006e0a6401c8f630a523f5c29285bd0a7a1a0c3408027113217342f483d51109009e0878027035a1ff443b84550b9a09842f5452990e2039444844b38a6a1ed42dc81c90c6e3c6a162c5350f6a16e40a581c90c6e19643518033006a13ec29487f70fea1fcc3d687870db6381c3598e7d062a1f4425985d10d061a0416c82b9105a0b143dc45298a6a1ed42dc81c90c6e14a478d47d1907e3d8c4484529829614d40e48eaf063e0194034806700d614a472b87b50cb21a8c3f387d10a8a12cc48988710bb609cc0728255041e22423e8c14b099a1f42259c4fb006a00dc29e85450a4614942de803910ee212418b84b28fa31f9c3c387e90f5a052c29a81c91d5e18dc32c86830ba20b1c42e47b58f6a1bdc0a5830b0262131440847b58392052c37b8809035a201a0e4c1c90dee20820e4c5350c82052c3da887b0cca072444e87d11d9223b23e8c14b098222fa3dac535062e0c544258f6311391c2633289e28a6b052c0328033006200d401b806b0f6a1f441ab859d0e12208443d880300723d8c814889d07560ae41918535119e1efc1f683db197608946c54535806200d401b8d7f1b9232d4198853490070d5c0338033006a00dc03482f311e6212a384c59d06ae019c0198035006e01a4384880701ca20247b182f310060b7468488c91ae11c261ab814b00ce00cc01a803700d21c2447182f3105a23ce0d08d711a020a8c6bf48e386ae096c018803700d201ac814857311c621da384c35704b6052c018803700d201ac07287091ec640a444c857311c717342a388f28e1303941ab825b0296019c018803700d201ac17988e3105e0ca4770861d0d8215cc42487090b9a23ce8848cbd0446374a471c035006e0b7447147d18f6a096c0a5806700ca01a403589170fa20ca4770861d119e291c3df84ab11cd238e0d08d709157167440e48a386ae06841888d7e8f6b24dc31d814b0cb21a8c0338033006200dc034887f146a3d8c42782f3127622ac4518cb119462dbc20684130f6922ae033806b08e6469476484a4914724dc51a8f63127601a403382f3006600dc03588a31a1611bc4558dbb091e451c47748ab876a3712451c937146a3d8c49d806900ce0bcc42788a3115623cc0198d0f0826238a479c033006e3424464c2a71b6122ae01b84e51b7a0ec46e048a3926e019c0198035006e01a40358a351ec60bcc49d88a319f635c42098415076235d46bb906d1ae5228e0338031006a01a4179893b19551c2641f854710911bbe36486ef0e111c0e01e8702901731cc405488187b6407242ac4f912d5209e0b68cca8297220472a814b11561674413825b124221540d0825b1242070601a80371339052e45588551102250452588c9124224a447981c1093e228c0c3814a9147068418b81250262228c14381ff18a63a2a0e0c1a10b720c5c3248909092e0702494ca4b034216e418b86490922070635d81c10fd1232642a8a4b0b720c5c3248035006e16843268525126214f42aa89290936172c35d87e90f2616e42f483d51191292e37b88269157324c440c8811d7e22aa51ac87f01ca22823e8c7d101ca27f6448825b11411f46438825b10fd196e32d85450fa122061978880927b16c42dc8814927721fc42782dd126d238e1538db29103220449d8f6310aa0b74034806705e600cc018803700d6238c6858153030e11ca471c30b00d2019c7b182f3065204e419e48ab910224ec07288a2855316e4154475d8eba238c25a88aa91bb191475e48cf894638b2419c833098220e2457c5b30342445a434c855107612ac41c475d895613044574709919e131c4554301850e192424d85b70601175e1ab8e2486030c4c2eb83008def09ac88d46ef898a12fc46e425b8ca2096a308c325050e0c4c588459d840e171c8204599808e010c2d1859904b9138626584cd11510da626284cd11590d1e2f3838904cd))))) (q (q (q (ReplayFast.packedGroup 6 0x10042e38e490af315e43df44758402171c2008e8d1c921efc23a887f0cbe0a1432384f90b8e082c2f48b250d4a0e9424583f3221a1baa2f4c5b30cbe0b742a390c50bd20f6c3ed819d0f2645c4731487f948a297c1f98363091245ba23ac20b23ba09ec7d0813f1c7908062008e8d08ea080443f8b1d03423a342008b1d09462c5c2bb87a30ece0fbc563487f88ea3a3443f84a311073ae459a487f88ea121c3238201034216d425187bf10b30fcc1d283570aee15cc3d184d510571d9c1db457386ae3aec2bb420188ea3a344d482010946266a100ce8d12ce3a344cf865f050a133c2008e8d131e1a941f98363040111d619486c288033a3442c8299026211d42508e2f1d6a2ba4200806300c2017c4158307124624d449f88830ae60bcc0d0854705ba35e242cce8d026211d47cd885890f7443c3fb435d80ea3cfa1a7c399069e0d7243bc0cd14fd1e7e06589fe875b16b43c983ad0f3d14d6189853490e7128479948718a021934319486b8b8a42a21a3c1e3068d21a608e906884b3083c194825890cb19c42aa864d0d2921861c7909a90bb192c3f886970ba20cf2289c4f9054e0a74882851287ff0e941ff84932045021e043809a8c1f1a94307485b830605fc36c48558cde1a5a427c0bf07cd20ce74f86ba85fb00a4017848f074a16b417e8832859b128c166484b8c8a3f8a170c66905c1212606c90f6908b1ddc4c0483f8d220d0a41dc2ed12e920e68018e2490670fcc8a143ed86520c2c1f6907d1ecd20be2db8fde905b02a40ea8b75120113fe27f82a70e2a1bf42d0400f801e243a411c00f2129208600789f48db3003c36c41fb801e07ea2bec00f0af9180e0078602894f003c2534209801e082223ac00f08e9207600790d89037003c89d4815801e43d2409c00f1a61204600789c69017003c5004291801e0a42404c00f13950c36007830c8a3b003c28e4807801e413a401c00f205d1ff60078aba8ff3003c76847ef801e22523e9c00f118909e600782788797003c1e547d1801e206a3dbc00f0f6d1ee600789528f6b003c75047ad801e39a23aec00f1cbd01e60078078844332dc1108d828e93003c1cd87ee82c731140ba81631a491cbe3228a548b3b01042ce471b8d4a1fe2155c5b905550b4e18982d28c9f00b432746f7899e1f4a2bdc57b14f90b8632082e08c3f18fc30f46ef8c8a294a34dc5b30d351ade2d989ea8a5f18dc29746b3806e2a52351c5b3222d168607e85a08d0703344ff436786f20d9a32dc0391e7918e601c90568c5300e47f342c180720b0215ec0390579145e01c85168c3f1a8435b46138d4a3a22302c03921b917be01c8e5a8a77191c29d45eb8c7a3e122f2c6a50bc917a631c8fee8bab16b489f45d1801e0e7c0fb881a8b43032c074459d815e2a6229ac6db0e920a1c7ef857b05fd14a60aa8d3e8a47148c466890d0a6a14a44a245359e0a148c48688cd07a6005c031892306ba14c624a83571bed110e30a861b088514a6021849907a633a40248e0b078a3812291c4b911621efc71789050936241432087bf002e018c1ad852306ae23ec2d088ff006621ba291c049008637dc67183c51be912ce024804507f2428215fc039057d125e11189008923003c7254479801e1c6a182c3f30cca1734191861320161b2c23c830488970e0401780af02161b82206c5cf07b2151432d90130bdd0fb61358f7d04a639dc74742c59afe40046e942bb80720aea130c3630f7e112c540425b8c9614f429f86930ce21e62102c00f00f2272c0fb86948383003c062904f13961a520a5c00f008a187a035c64109223ba487540699fea068471f872e80cf191c7bd40659ada32bc1128da2806f192c7c6403583422672018c3150c09009e01c8e38801f00c40a580350bc6009c007806500d61bbc1f3845d1e0d00d6013814b058a00d4007814b006e31cc2d0893d00ce0fcc24884c1097a202c42e814b0cca00d432086a3055601a41428f570fce215445940698382003c034882f111e3dcc4444069804e052c7b1883280cf00d46398037001e168449e80270c82052c033806500d201ac432881111ce126c1558357111a09847b188388063009c3ae814a804f00d4320814b004e081417c87e1001e324c37b8ec91c7e00c425c883b1026478444740338b9a0c9c79640278062009c007814b006e1bdc01985a10972081401a8813107623dc1ab8260840b126c01a40339d921bdc0188027006a19040a588fd1092207444c849706220a1c2dc81ff064a2642018c0330062061c24f8152838312e40a540358382052c01a84c511dd00d67648034838300d4194806700ca01a4035825b0d86070410284a111cd0816262814a838300d4523800f0c96233c7b1835703820812162c4c511d507060a586c9038206844344205801e192c36086f707da22aa01ac03513fa22840078c93105e167440481a1038100d601a887f006a003c32588cf1c5e12840a5886b0956219201ac00f0dee0b1401a8823204a207201ac2050c8a13e4013814b0cca00cc01a81ff0a46213c18881a113c612cc2068cfc8a47009c0078035006e192c36088a310910816007820504b6192c3608912858b1bdc00782c51046148c1ab8e4d07db178c032803700d6204c1f683db1bf10b16013814b0b9a14a4013814b001e192c716855904b607fc0a583230d46) (q (ReplayFast.packedGroup 6 0x38b2117c22f04b633141d78cbe84b70ec41d98dfc845f37e466083b51c15088666183b11bf507b61e483c319cd01960328cad044106ae1d483df07c21edc248827f068100c60ff8030835307fc18a87fa80a3168437e86f10e2a06ac0d480510ad906be1c581e50cfe41e20cdc02b0dc9066606285f72099064e12583990a323874830822e811f0484235408b83421d1c391857680d306640e74037808e07b403c40359c6601a47278035006e395458e40379c9e01a401a8e4d09722c3201ace4d011601a40c98035011e0e4c81280370c8e06840d7830b033506be0d08ff50e9a23a42bb419b8c96389c2d38e2d090e393c1828a8706ae15dc1ed87a30ee61d9c3bd87bd076e0ee4512857f14f219cc7188ecd1ba9022e03480370c96389c2c58edb131e39344b9898480d301a401a830a80d301a4045864b1c4e162c7168e4f09463b6c44140698336064c1c9864b1c4e169c27c81af050e3fd4034874b0cae1c6a0d7c19b03260684323808b0c96389c2d3858b1c5a121c42c8edb119e2a72045c19b074a1a940c9808f0c96389c2d38e2d090e393c8128037035e098c27c864703420c142e683f306ae15dc2b986b70f36112436f808b04b608746c08fff05890c1624384a30f39098e0cd81af0c96393c25588cf152506be1c981931fea1d343258e4f0956233c47484c10bae2b220cdc4c5006e39543258e2d094617a20c9c08f006e064c4a5819b1caa255a0cdc08f006e13044a441938326023c0cd864b0972233c4f34193811e064c0cdc0350616023c3258e270b4e162c71684871c9e409401b81af094627cc2558edb033506be0478e4f0c9606bc1318305119e27c2182c4f903fe1a94047864b1c4e169c2c58e2d0c8a3b6c25189b513f20a2c1824263811e192c46789c4835f12ac0478e5509522762045c1bf20020bbc23b40358c96233c01a8125011e192c71385a71c5a121c7279025006e022c0d7894d13e627c41a9826313f10d4e27c85cd1a1a0d5c35186130f1a1d942bd41af811612ac01a808f204a098c0d78a0e84c7192c713858b1db506be013808b006a023c3258e270b16393c01b81251db6280c4e78d0d0f1a06bc2f241939caa27ba045c035011e279c3258e270b163b6c25c89ee806b192c716808b1c9e45cc092808f1c4e162c01b83531db6128c1318193098a261401a8b0c84c706fc17781ef04c50d4e25c835280d30c440344353899e04943258e270b163b6c0c9c0270726393c0c98353062207fc7fa874d11d20a1c3a785d716390d4e55288af152108261f783571071066e07c8b43169a1bb442c4193806e393c0c5864b1c4e169c7168487204a11d44c783571a1a0e9434f40f98c8a1924501408b8c96233c3258e2d0272409432583e31c4e162c76d8e4f011e00dc0c982ef037e0bc41c985930b1a38b435480f9041201248c984270fb6357c339843906a60cc409f8441092240dc06386310116066c3fe42098c96389c2c58edb0c96389c2c686a903260bc407c843f084d064e3258e2d0d2e19bc33984a3084d023e176864b1c4e164c2c8858b1c9e38b481284a30c52064c15d8ff105720a3c7af8a270fe204f40768143028e11ac1a1875103ee1f947b682090eba02dc047419385da38cc3258e2d0946393c01b885d057a03b40c987f108ee19bc33986f708d5100e2fe82e68327393c01b864b1c5a0bb442e82bd0286064c011834303de38743148e331c4e16342c590250d5221fc344839f080610bc7b6487f8c9638b471984a31ec23da4213485d8c4a0a3c53687f08db30c9436c47a180ce1e847124843864e255a401c2250a1a062a3d5ca2306462b423ceca9f15163e1c54b896d1392068442c46d9900629421c9c6d905e2192c713831f0d8638b471984a30b16432c2c9858d0d521eac07c839304920cfc0c1879d0921200e1908a9c8def118421344398ce61bda1c9c6c30b16432c21c87f9084e19cc230869307260ff23edc4d909ae38223d5c2f1063e432c12a87f901f21e76213867308c21bde8c486928db3192c713831f0d8638cc71684a30b16432c42e8673084d1b0e2c9858b11711a0625c8918884f3b54213407380ee01cc2354427884e1bdc58b424f849e210c2d2465f8c860c4c4c6465d9afa36bc1528d1088430a3c0dc418b9d7e10844cf41898316062432e86d908ca13ac301465d8316062440186d907be40c21d4c3e107be124423b85f706810dc6176837083f70ea40fd452d8272355a210c4cd12ed080632e87ab0f0e3e0c29684210d01009e7b1802704023a344de419383720ba40c94027804e100619484a30d85009e43f8f9b024a2624727888508023a3409e8027033a197c59486a316a1197e43f89891f3604f432d82d9004e06744428e8d0f7e393c200865f0f3a1f6c47484ad0aee2c723cec63b0f3921fe10084011d1a21fa442c67b04020eec2008e8d10fe0a347cd813d1c6921fe4f78685895a27e2100ce4f040111d651489a485bb0b7432f868484030a642008e8d040200dc3258e2d1c4e164c23a887f131e23d40d083290526388c23681bd0c4a0a54718885d06ae0bc46c2813901ea35440af8d2690bb217419d487f88ea08043258e2d006e3a341858125094622bc2f4c4ad133511d610084011d1a39342f442018402171c7248e8d080211d42f4c883163911d610084751d1a) (ReplayFast.packedGroup 6 0x2dc240bc9d718aa104c5d445439402275c0178edf0a85072e4eb81db0395040e5028102870727ac40b8bfc8077010401d8b908703275c1c08383190128068218c6e93fb275c4facc8307622dea4f9c9d719120ec45bf49ed97d62fd45b38803180127ae087810d17e1040e5fe81031779235e01f803d1781076e0ed81d5180d14ae29588d6938f199c51b818a911316542c688890bf515be03180610add222658785fe8bb3221416485d88e0704040858d248dbb1b744e387028e4736644448d3480eb01d439149e786f20e0c63b49e38f7a1f924eac41d1521272e0ec8438939300ac0178d18938f36dc2ecc2cf1b2109962ec904704c926de450849719511b7608089b684631b7411849c39766104c64649b785921c0a219c4331849269e31e89ec8fff1ffc53b499f820e042c67b490988c6118403c42c5858a33fc1508d0689a72424269499d870e11623ced1af099e1e744ea4991824611aa116c1a10b6a08b231ec9c301ca26ca16ec63d05b926061cf862292ef1ee419d44bd92ee130425e8ab692ef2b042638aea92e704941ff496b945e0394576441d883a2ca24a9cac301ca28821e7c4f9079d195632a8b08929709e445c4949822a3f6a4a2c9bb035a28423ffc7ff15c925061d185ad1d4924fe3b88798927b189434b456b8a8e15aa49dce831cfa16e40c546138a8a184a49bc6430c7e27c249ac6710c9a3fe2498c66b05161f1a496c4910685188e30d86230d2922364468da48d0700ac79c86828fb71f6c6e044979142027c66942318462125a3edccc11b52346c6ed892b1a9908c63ed8230892f1f6c6b34269844609a424b492b8d063e4c24b4037873200da118c4d51ac903a608480e8810f02f411880869253082c3ca468184e63d92268c4d10d0115762de855d0c4d1a063408afd09922b42491c0350f7d23464cd8961064625a236cc6d911a22a72490c92312420c5c773492393ee271418a894c924326641888a9a86c30d841af807720a9194e32983aa923b2474490490991c62422490cf530f91247619387c8923325b418b89c887df043c1f7409b817e026a48bc325064e286a063c099018d115e22b8b5e89bb326464884dd1805244e27c86a7050e441471244d391c62d0a268c4d109a5135e89c82ba89a735a426b8e0e89a313442698d669223263457e490f92561762486c9d706aa304c61190470cce4142484c3d315c1241e4eb83b5075e2de2482c11d231524061cf839b0c0123fe4eb838506f231ea47dc35711f5238647089108f571eac53540b7808602da47ec2c91a1d238e1ed88e291ef23dc47e816b02de333247eccd102ea348a47bcce11a6a05a46a548f58d7e1cbe3978c98915f3b741e6c3cd115d23ce68b8cf502d633ca477c2bf02c2223a2afc55f1ad123b66f88d3f11d705ac6a748e79be234fc0ba8cee8e5f208458d456389261cba23ac0fd08e906960e981a48367158c0d947d58b661f52330c4110cc107061cd81c0868f02c41a346118c8618423b8c5cb0ee1206e01c881a91c70f5456848c99ad2056c6a7488d911a37aa1c6cb1b19310d068c984b906810d3e33988c90d2a158c1a7838c888f105444a438d871a111a464c6730c36364c22348959bfe22546d344099d2e3a6420448c58b16164c12a486b83de23020d9c1b310d50b9601582e48b5f16a42d7818a918310840df48a5914a350c0b68d24914b056c452447188e208ba45fc13b04c522e61768342879b05940b08ccc83db07b41e648b3830e11a2457cd2502ee334a455c3a500d522960b08d22914729746ae444b889635aa057c9d71dbe02bc1bc8c74914302840538ca08caf195c6b2435386a608ba44ec3330d2922666ac8d250596355238fc77d0e3d22562f38df8912303f40838d2e84af095c571488f9a8234b42f38d3a911b179c6f94889859e0b2c6db48859a6a34ac1638d2e910739bc222856d01dd21fe17682ba90df0504117485d99d635340b48d3a840b02f41024839995e331c2f38cc0904f341468f85e71a351ff67058dad0bce3842131c2630ffa33440ae8d228ffb055c0aa8ccc816f02dc10245299ad214a46a742bf9cba355a04dc085013501a672c8069057d108615e84210571038e317862d01c51fee14882bc8fe3018c02f846a80e301c4036846e8fcb048c17947bd80ee3f52120c10b1ce908de2c6859f048108c611882370b491ede2c6859f047d0f6643783d910bd0ce64d3831312dd09d613a83388f6b07ac034479d8bc60f6c8d7472380ee0bca071c0e30f690a5e2828296815f00bc05787228e3f178438f472387023b7a38dc52b136d07a602381e900f11bde71a86251ebd058e0b18ce11abe057469a420d8b26083410390aa8dcb02ac04f8cea87df07941f741338036007c0994649815e192234fccc1118233aa03ec3b1012a01f4672468983de07d415c400d801a026a32bcceb02ba34ea325c043016601e2324c0a119d51106829814c830b0e5422041818302061403c46138b5618dc4524441817e11022fecd4d1aca055469d45f780d23964160456d8032026a23ac0cb01e5112e6a0815d19e11106006909e8873010453a43ef87163ef21e4c6f908950ea608983a18c5203d21c9c5c50c9a38da1a9c12120d10d0625683a0860b08cc88a42c585460a9c6b7426384c605c44134263999e05dc690425b8286))) (q (q (ReplayFast.packedGroup 6 0x25c7dc903914de2e2c10f40978686002428185010ad2275c1aa8bb5012e038c735837514de296c56c838d180504365d68236815f072c15e405b93ae00bc0ac8ede8013016c057805d021a0024275843c815f07142c686b9015e05a448381c513f905a60e2805b0086011400481371bae2c6c0b441c580b618842ca859f0c3209540e2869513ca26e212bc31505510716004814504aa04343f183370b1a016c030859f0a02141c11f81b9038909562c686191c4e04342cf862f001204e4755825700b617740a2814313ae0d5415d82bd0a8232148238851100a0c5457c416997ce2f440b48b9683b70ebc64441c18846235202dc2550012076c310861907a604840e0837300120f4c09081db09d2030c310858d0c32389c34a805b07d50f4e56e83738012076c0618373073612421b9c009023e076c06184791031076e0578373104216340ed437380120434310861904ae174434a82bb866e002212bc009028a095c2ca858d0bfe050c28381450b3e08fc280862f057a06f4823813909ce1e743ed42578b3e163411f869103960712086c6210c32043434b42558b1a1ae4057872e83b3103c648410d80120cdc00485950b3e0ccc5268254815f061c004403b807607940ec8c18807730fc0eb8c20801300ec2808507015e18bc00482bb0bea167c3ec8795132d00260868009002643dc01d8a0b015e0434823883504ae20f401d86210c3202bc34a89e507a6322212bc10d001220d42818847009211747658836821b00ec3108619015e1a54004839f0fb2095c1b9810d11e90dce31782bd057604744f0410d8076282c12b86210c3202bc34a89e50b1a389c00485030a0e14141b98463023a12943cb851d02190dce01d86210c3202bc34a8009073e1ee43ec42578076188430c80af0d2a00241cf87d908ce1ee205bc9d706aa1404281866711c102be17686190b1a389c0578373016e04b439740b780121a440578bad0c32048c01d862108ba119405b900f046e04ec12b4373815e00243488bad028e08de11b81c4815f0bb405742df82960cc40b140af815e00ec1b98812838b275c2808c5d193a2dfc4018c12815f0dcc2c686190012389c01d81f5024602bc1cd80c509ca264400681c4815f0dcc01d8a0b0b1a18640048e270d2229341988b8104ba0b7c05781c50fe21372057c15900121a444eb8355176a00bc2818505099e11743cb8a5b015e0e3407f8f45173909762ca859f1f7209721b9c26b0075099e62e8bb7054e304a10fcc03071a2eda0e2c4a50966137201dc0090c4216542c68619038a136c2fd8695175a099c10f839b1fa200ea10fc4df04ce167c2c681c50c42186426d8695175a08ec713862f0a86375c755837319320f94346821f17d50dce4eb837318ae0ebc6284543975a04ec01d44df838a188430c84db0d2a2eb40a3803a84cf0714310861909b61a5400489d7005e140c28284cf08ba1e5c47f8a5b149a2e8c60181591dbe03fc8078bd6838b099c00484db0b1a16542fd81c50736213c0a9426789b6002431086190d2a07141cd858d0b2a17ec2cf84e51fa2099a26ec5070a0a129428e8148838b07144eb8c99075e10545d74267847e072c01d41c5838a188430c84db13a216542c685ff1c4e18b431785070a0a099c252851d0255071626d89d10c4216542c685ff0012141c22e86cd04ce207425e81c489b720fc00443e589be32221e4cbad00750e364eb802f02b2041476f426793ae14041ab8914847b04140858ba6821b003c4eb8c031912304c5db8be9188607741e4871c8077167c2c6823d13ae0d5428089c6801f00ec12488a680132b74007811b13ce0024133814e8013003c00481470236188430c8693071a043423c80d50172095a1c6c04511ad0e0601a837385da2482086c47901721f4a004c00f0012275c280858d021a0dcc26d86b9027623ec4108b1b13e90dce007813d02190b7e11b89d70a0227b2086c9d704ce288c133800f175a08dc2c686191c4e167c3178eab1d860e0400489d7005e05641768a4d1242306c0868c0b007e074c76f4267801e00242c681471bae076e35c838c801f003c26e80090a85003e0078c0280df018c02e83e4801f140431086190d26140c03788931de2178c4f28159001e04fc50089d7005e167c2c68507047e29b461a82f1149a308c0ed87d7007e0dcc16f810304cd003e03780090292003c4f28818801f02fc2cf82ed11f20bbc178858d04760034031800f07c501be004806f09b6150e4eb850111f620842c686b91636270a037c00900de3b0c176803513ae140409f89eb190a23ec411892080df00242cf862f00de00d41768eab1d86205c13589208397275c1aa858d0a0e07c4855406f940a2bfc1c086210c321a4c76181f9109a01bc7af8a4d0eba23e452d81cb0a8528160ac8bfb01622fba004c00915b9279e176910a8013002431085010a061864349889303f23bc41f08a07211a052c211849111ab275c280835711a9235e02182568207279c4eb40098c42186434b80c9001204f427b40099442032426782ed175a0e0428185071cda0024081903911ae28945088a050662289c0af815517c5289e5df81d3178128964eb802f1dbe288e5fd83b116cd2886064814709ed28465f581d317d928164eb802f1dbe076c5b683b1185504365fa810d18a927ae4eb8c510762) (ReplayFast.packedGroup 6 0x1f3c1ef83e10f5a363408a406b8aca09a42b3818104d2403422e810f00d613da087c26908ba043a134c45d04d10d460228262867f11dc19b84f6863b39640ca8e7322a10c0666b82cb199903860708e8485c301d427842bb9aaa05940dd8cd68537216c44e4269808a1ad211bc673046d099e2d6912a84cb1824131425782d213ba0e5c46108c625da0b1c33702c50716038807508be116c27280c70c0614f42728ec10b4e246c340849f0892121c12b81c5098a190413341c5838a072a12bc63704ae196451942578396130c3ff41f1862a0aca0e2c4c3098a2b92038c075018e01c47a2826483770cf41268342833312f487440c7833205a4063846708ca04ce3fc8f64818f395424f819902d2119c232845d09ca121c06381330376072c0e28257064207c212bc4bf150907c6320828b097e095c4c141c5897e28e20ddc487098a190401984cb145d04ce0cc816909ca1194233849f018e11742438133160e12fc0e54133833205a422e849f0979031e3fc8f75040e124406387f912963dd4345868f05de192c11c823f0b1e171411e81bb026605220ccc07508ce119427287b9107e180a0a5ca43164e0394547407582d201ac1968273067d01ae251806b00ea127c1fa4075898a01ac24f84a3063901ae134819900d6130c516406b84d205a40e281990576185c0358f0707be076432d897501da1ee2035c49f0946121c035827b12520a6c1a1813f010602640f880750296098a035c721098625f44ec85b7074a0fcc18b8f5700d61f9c0ad8bf30bd50aee30b83a50b6e0b8450e812700d60c5415d896685c303941544269893e06640b481c50d0227520ccc19904d10aee2e0827b0bb6081c10d84a70f5208ea134c1c5093e131426682ba84cf2a3452082ab1315072e522898f07822a420e2c169021e13d208ac5970ce60fec133811508ee1e9c1a8800483331a040b4410f821e0f841ef81991259070632685550b8a10b20b4c1c1038a05a4251849f14860cbc54780e51caa2c9a0b4c1c5038205a43e4849f1caa0eac072832f151505a60e281c104d2127c2438e550c823864196832f0cea3dac0e582bb07aa0b841808a4110c6219c0b48a3c860303943dd898a85c324fc54642bb92a629a20e2c1c1038a09a42518e55065e12fc32a41c583820714134c6771e1613d41ac826787fa0e3c84587dd07f507160e0832f1e1612fc26181c48383128c24f826703820c7459541c184ce127c13482d7038109a60e08267093e121c32080330fbd070624f826703822a4420e849f148a13d4190826913de0c4c180815b1ab9070624f81c12111099e26282668553130c53b4267894617c424385b7074a0fcc32083ff04ce3ab2134c2ed0dee22e423b80ed100d099e092815b0fd222946b387650c12198467c41c186163c8c19486250c623bdc19e419983320702132c8af1149001600285f284bb00142194255800a2522043c005010d093e002824e832700140c9423d800a212211bc0051175087e0028eb681c3001407040d9800a0362100c0050b49076e002863283b30ba41758810839725ac53c41c5956a287c1708a6683830cc423b41ab864e40aa0c8c4bf165505a631b82f90fce1e1c3f487930b561a842e585450d8e14bc3b891112282080422781d70321056630e893c8257191c489410f831206aa018c489006104364ca86048207024424b40e3821e267a064c6450fa902de2518882815f191c289403b805220b2018c64510b100be2dc8030801f19142b9400983ba21da002c009000a018c02f800f08e600ea002c0050d7e00bc0028821001e2c6a04bc0a904d1003e0c38097016e275c1da8b7f015e025c004856f0b1a165402e804900c60f9c00785fa816f18b43108521001215bc0248047008a00142818c95183e31e4469852a815f025c4eb8045008600bc1d78aa717f5025e04b80b7007600bc064858d0b2a17ec057839b0f7204742a0872b020503261cd89d7076a213c5bf4097812e02de01781db13ad00ee4eb81d9005f001464c400f808e140428385f5016d00160028049008a0024310862d0a4210140e040058e6618bc30c862d0c42001409e80c8800b163430c8e27000a003c310862d0c5e186409c812a800b038c007803b021a05a408689d7005e300c5db8c9d16fe05640828385046e282c4cb8299042a00142c18a4d184505a62a082368207275c0178c03193a308c4868159047a0e14388858281c700ec00780e30c321b04081412b82561292071c10d0a02141c2fa80e2821b002458189e51d861efa081c62f0c3218b4310813f019304ac00784a48077003c2ca858d0206025c2fd80e300761edc05f83eb0191025e00485010a06025c2b441038b2a16342ff8009121e322426c8c0281c7327400489d706aa18bc28085030cce0b0413389fa815f03141cd8808812f2c3c56d405b820e1a0a01dc62f0a02141c05781bc801f025c071816913ca139427484cf028e04341c1833d048e00ec6018a070206003c02d410d93ca04320b4c09709d20024071816909d2002428085030ad2051c1e4834281c7038c04b416991120d0a071c4e50191025e4f981471e0e16342ca80090c5e140428380970bea2c0c16085f904ca3c1c04b84e706623dac526825c812f3c1c2c6859509ce133c00489d706aa140428185071fb215a45da8343027e)) (q (ReplayFast.packedGroup 6 0x3440d406f801a2042031c00d2145018600680ba80bf00341864049801a201a023c00d1c25011600687f88087003413c4025801a0f2a00bc00d0fa10056006807880271244006c0450086018400640118b6602b2006c06f00be003402480130022005400b804303da0092006c04700c6148c021800d00920114082813911ee217419983d902f605ac0bb82cb025905ee1ed88b0820b010c02283cc80c701140218061830e0f32023c05f00c2011c031885f01e23aa44544063808a0cb469a406180be011c0248043001a0cb40824047863e011c2cc86c3043d011e18f832b0092018403186c30da2185433b866f0ae2389c023892f124e231c46c81951271011e030832b00c60c7c368866f0ae216642f086ab0d86080410386770092010c023825304be05ec0c2889b0f32227c44581958a8a0d920c2c31f0086011c12985990bc21aac3618201040e1b44337867704be0cac0c2832110f906160ca81a70ba606120d3c4fb0d420bdc18a881f05f6203a0cac87502d60b3c0bb41858c260c8443c417b917a22dc4618887101a172c18a861282ef010c0068049008a1cec69c41059bd60f146f3405f8092010c0f6805f1cf623340bb88b1095612c408241779cf6233403584e080bf010c02481ed02f6231c0068045030a017c80688cd032a05dc24d8d3e832b127c1b4405f8092010c0f688c300be005c03188a908de113427a84ed06b638240a28220830b012402181ed1186017c024804500c611cc1b1843f1a7a380c21588a882f7012402181ed001a017c022806302f6230c0c2847306c605dc69e418580be018c25184ed235a1b54237417b9cf60b3446684b9116105ae021800d0092011c6cd83c51b3904b66e083c51b7d041645484b31159040e0a7880102a5040626684c3165503fe3f6907a81e700e414881da81c32aa45068311134503462e0826d18c2065411d40c5928e0c544dd40ad87e60e94788407d9d7e3a04509405d81c210dc7a240518b6e22aa006ccdf001a334c028813701a2336c022833311ed01460068cd3194201440a18cef00ba0ed4672405199920174650800d19a6034466d8051053201f41118337023d01460228ccd008e335c0568cd500a20c1a03ecce5008a333465085a10dfa1bc403e8fa50f9502b611284fe80a333940228ccd001a334c0688cdb002a0184031850900a233540db8415082633bc67682430d220e4a006c01500c205ec056800d19aa06dc18380c5194204b4664815300ba33940688cdb00be018c1d8841319d633b419f84e5072611ca062c045199a03cc0628cc881e701140bd805d19ca098c20a813f19dd017600b806306b500360228ccd01fe0124673804719ae017c030802d03a60034672805d01e6332427f8269042a1bf40c2859d19d503ce0228ccd018b04ec1b9405d808e335c0568045199a328411284ff025a3322006c04719ae074c0168045199a03fc0248ce7056a0de40068ca11142089437084ff076a247c6648cef18da04f4668400d801a0404664400d808e335c0228ccd00be01740308063001902b60238cd7008a333402f805d00c2018c0798cc9018a2284056811f02063354006c4ff042a0032081c0110609031614c8045199a03cc66485a10dfa1bc437c802b01fe05ec0688cdb0092339c0238cd700be017400b806100c60ad44e58cf10206335415781050dc23f1c67280c51eee0cfc675800d07623282062c04719ae075408f80d119b60124673801500c206e42fa8215194201f406290b10d2233b2082c04919ce005c1bc8fc719c9040e14c8045199a03cc66485a10dfa1c5401580ff0092339c0238cd700be018415a81d3031a149c0d3859d0dce32842848ceb06f23bbc67240f38532011466680ff01a2336c0248ce7008e335c00b806305623354079810119420894327837906b63392080c04502f622fa079c17b114204ec1a840d1808e0114666830106b20d540688105199103460228ccd01a2050409d837319a50346650802906b20124673801701a2040c079837f06f233c46728fc71ff6335428482de81e70d5402380450602335c0eb8ccd02020ad437140d186aa0d64023804506023334080813519a2034407987070e8a399c0b5435586ea0d546644375853204b20b5c16b023e0cd4670437382aa33421acc045199a01242158ce686ab0a8c66f42df808e335c0e98045199a040418082df199204b414c90510e221cfc17142df854a04163828474818b074408281d519b6047c1ce80c505bd04161be8cd3020a040c01482b503ae1b84388841319ca3eec66a82a520a214247ff433f882610546768cef02461a4427290b684d30a9c2d04051844a0a9c0284181857a189478c8068823f047c6ab82691a5a06040b68d448303047c6ab8137195e0cfc6d68181076636a20c0c11f1aae06041aa82b71b550d5608f8d57026a341419f84111b590cfe08f852c84fb19cc34b8d930f4d09a608982411a8a03d400c817120ca3362120c1130fad06ee0f284388303061c6ab811f823e0584696411f82ca056c66c8d4502f6037606e8ef303750456229824080fb1b9434f86e500f9043e1f0827c80d71174339806b0c56186c4d08477021e18041ef83e10921043e087845d00d611dc0fa86730c56186c4d082f100ea204419f410f88ba01ac23b833708ba01ac23b811f0c02) (ReplayFast.packedGroup 6 0x20478f84168193191c27c87e90dd61af41428a648103082c068848f06ae16cc1d283f30a7a191c27c86a50ef21dd43bb88e90eca44343c487e70aee3e442c585c11a1a0674048812504723bb471082830c4a1ba41238537010214fc3348a5e81033bfc5ac403f801e034401f8aaf108a03e41f9848f001e034401f8aaf0126343409283570c8e106c20b80c90ec61d943b987e9010215da064c48f06ae16cc1d283b7019213540c38a9c81270d5c323878d0f161e3c47487770fd615dc20d8081854e1af201fc03f0fc21dd43b0800b01ce143407c819f0a1600b4143800f042a191c1d2809307e6123c7c886ef04fe105c1db80ab054e0e2c09586e1123e30cc04a80810e9d04ae0688942819f033c066847a81cf00fc3cd85768127124c18986bc80a30a1c1898e8a807f1e248bc400f80a20fcc00580f90c8e0e942d98357091e039c267803f034207242eb86b7001e1e8c014809308921d9c3bd83b704fe04ac1e88f0882570fdc5578943050e04ac3d08425035d00fe028848f06ae16cc1d2800b01f2191c4128829037e0fdc01f89aa837f01440d1c971034600d44d441a381ca259a073c5e90b6606840d180311245014607c802700a2039c0d1c1a10b6607240188b4881cf26ac2b1899a80a30144261897c80a3061c07c804f8342123c2eb86a30f4604943b3877b019100fe35d80510fd21f9c47487650eee15dc1df909904fe067c03f838901563b8a005c4bf091e03e432383a5009e0f4400585e307e62374224803f03be0d8a01fc6a507e61a6c24788dd0c8e0e9402780ab07b60e1c2ba879b0f1234343d1877b0dde09fc1ab80e700fe0f541e882fd09f211643c2877f0f021d543ad891f012a05cc0b6803f03461ba414481bf06d60d2446586d6837f15d43cd85a9037d068e2ba84590f0a1e6c2d485e30c1a14ec0d1866d037f172c8438217220d068e22482db20f2077c485403f8eb61cdc2d4821d015e0a7415190870cda0dac1688349007e1b5c0e18058831f0534736852880970674101400b87e603e432384f90d4a0e941ab848f0b661a6c2ba88dd009e1e6c3d1838709aa1e243bd8d0d0dde09fc03f80e70096242c0058783097e240a025c0f90aea1e8c3bd869b091e0fcc323827f0ee61f9c46e83a5009e13541e88387089202ac014804b031e3d5c784894309861dba0c7c5750d361e6c3c48d0d091e0fcc32388dd074a013c26a83870156063a025c0f90aea1a6c3cd87891a1a123c1f988dd074a191c02784d5070e02ac025818f98661bd43af829080971a9427c83f3074a0d5c2d9869b01f2191c247804f0aea1e6c3d188dd070e13543bd87891a1a01fc37780e7033e07443b987e707a202ac0148509042a3d5c0df84c307ba1dac02586df0b92068c8a4818e83473ffc57381a315c1012e0e88215037e012c0fe86d722920d141af818f830e3542005c0ab00521d5c37883dd012a0f1c1e186df069207f400540f98a120e9424780f907e61a14267818f0d3615d446e804f01561e6c3d18449070e0f443c4877b1a1a1bbc13f91450dfa1d5c140829189860f72140c5e303bf061c0e9418f8d0a133c1f9850901f216cc2478357074a063c3bc878d0dde105c13f8d0d07164514380875503be0edc3b18773050244bc25f845885031a14507818f0fd23bfc6f68a1483bf1a140c7878d1a1a1de4377850901f209fc8a287010eaa1bf43ab86f906ae0fcc24784170716133c429885703be1b842a4854d07ba12ec4ce41df87ae27620c7c53d0b66123c1ab83a511d21d942bb83b71f22077c0558389050202042bd8fc3031d0a061ab85b30eca3e441d2848f076e02ac1e888e90aee133c28480f910a6215c27c860f0bca17241e38a0f07ba1dbc0d1876d142a247c13f87750eee1e243f390eb0d760894619427f87e6123c1ab86ef0212105a0d1c5bf0bf1063e0c7857b034509e624784f109e611241e8801084eb00d413a84b9004d09d620087be84db0fe48e1800c84c30cb4866423b865a1eca0fdc5e50ef21bba068c53903f6111406885c70f8218747c641fb888a034472781fb1e5e388438b8551027209d20fdc32901a308ec0fd826101a21944439803513a909a63058a0281a308ec0fd826101a2178c2e3826904da133c01a8b2916a2128410184d307c60d84298426d8b8e088a134c5c7044608ec0fd80d104d2182c552426981a207ec11d80e50c16295a130c26103f608ec2e38035044612a457242618b8e392433d824e84af13e41ab882b0b11093e25687be848712e43df423b8b8e12e411140d18b8e0344111c0351c921efa102c7cd073a4382068c2050b8e1aa413d8f8d0d66176c10386271d8208ec28b824f01a108862678260843f12a45704205806a0eac25682051d1a14441008a8a840b00d42568205148e12e43294205964a12d4560420181ca1f2206cc0d901dd070633881c0805f0c940174025830a180427b828104fe00920fdc8f11f1907b614582fe81e703648b4400d801a03ca0edc00d05c10766006829a83a7003412b41c5801a07120e5c00d039504ce0068132837300340ec4075801a01d20b4c00d02d101c60068070818f003406341a7801a24220cac00d0ff506260068204830b00340c4417b801a216a0bbc00d0e9105ae00685d0825b003423c4105801a07ea05dc00d094d02b6006881c80f3)))) (q (q (ReplayFast.packedGroup 6 0x15e068804984d6012402b8f630052001c0c3833700b2001c0c389b5097226f202cc31712c20c2c76481350272257c246804680af001c0c38058809300a4003818704d6012402b8059949e12e45324057862a258425c89668093286425c8a1c804303144d6401d803a0cdc1d4401d84d609040148021003a001c19b833507ee0124192891712b20c5c4d640499cda00266a58db71a2e002406682a30e3240d40eb8d98808f34741518dc4803b0cd400e40218042061c02384a10681002668b8db71b1200246a54047818203441208f3b0ada0542020c269141d008608980d50286262407740178d12005a003c0070c1204d419b83350042092447b40218bb21c8a00bce4f0a721082003c059066e0cd405180170cb600740148db7112234d439182450492018c2368ce11b1204dc65c90df013e001a00ec2410081005e023817f008a09bc051805901820cdc19a80291b6e041c1518021002e01f41d48d35003a1e7c03486ff0aae1d146f981e505cd005e6db8c6b0ac2193400b805d072e15f400e831d0a4900860518337066a00a4137826b008e01240c384210042035c25c892080930cdc19a8e4f006a0082023c17f008a09bc0518337066a011c02b839702ee02aa023c17f0146030419a8049008e02ae6f58de5076232e40a283af1be100864358421004201f2053c66f01862152051c00d01460cdc05383a90155029e13580a300b20cdc05382a71af6018c8598d91003e0b3c79d8d2e81af09ac19b8e5507ee3c8c0ac861d0c4a030e0b58694814f0cdc05380ab9a5e0b3c6c8824902ea336a051c059066e0cd4164826b001a0a8c05380a30cb60a4c185832f216604dc4218d29044a329a051cebf066e016400682a3014e09ac13782c9030e1b6405182bd057210840cb8321015618941378337066a221412581cf10ca05fc78682211a7902ae135800d00b20a8c051826f066e108415c82bd032e029c1648335110a073c0bf804506da155c0c040a784823e741d4830b1d52028e1938321139d016602c80a3066e0b1c68740599a060cd468b8059048233d40b782491991028e19a8d1680c709ac81a4059866a345c679833711f9007600e8d3480af36dc6f7867f1be5010618482951e750086162865c803b0b2c6cc40178ac211da006c00d0052005a006c01d19be00348bf401d80ae133c0208ddd003a0ddc1c3909b1bb5007602b804100b237640518ddb124a01046ee800d1a6610a48328083003a32dc053835b001a34cc0108d13019603f4015803d073237841a38da3066e093412480630dba373a051c041099e008484d8395231d016602b84cf010632dc4308ddb0696029a02bc0411bba028c6ec80211a2610446ef800d1a6600a46ae88a302be373c126811f00b2015c03a8362805301046ee80211a2610440148dde81470104010834b231d01060208d5d001a0584699405983aa03e2020c18700770034699803b02c2357201dc1210042344c0148ddf082a37541cb808f08e60e5c090800d230202d400a8013069d00a60068d33027205b46a44021804200a4006816d1a6500de0a1886e805304d46a44021801a34cc6ae8021001a04f46ef813b196e228c85383b31bb500860aa8d48802f00dc6ae400d801a35748c8815b01ba3522006c609030e003400b8ddb01ee00846a48137027232dc1d98dde804337746898109083e376c1c384d512061e0437c891f228a039c14c8145231e1efc65b827d0ce602ac19b8c3300ca40241b0851b0a3d005e00b800d02863cec0108dcb231d005e006860901cd00360c3811318be03dc21a84370862376402082411a9201641cd80c31016074479d8021003e006406f80d5001a06546898dd513920de406b8db5020e005c19a811f00521c746c1841503ce11cc6ef8d9510e205140de8cb7042a00ea014c11f06f2010437e86e70052028c39640179b9e005c19d40d7848235241998172802f37640fa816b0d1207a400b90331b6a37846ca8e65058e1c6a02cc0f7086a37646ed83c306f609040208431086e107c0898c5f1d0a182401080df1a2600ac0c98335023e02c40ca8dd506ce1d641998db501ae041c02c4195872e43fc438847282e705cc6e741939b9e05cc6a440f7822603dc1c88d49003241940b88cde81af36d40eb81e103ca07740318d951b4637846c180d71ba9039e6898ddd0822377a053c3b11ba9018e6da81dd01ce360a01bc0a701421cb465b40299b6a1c5465b80290186317c08f80a903c206ec3738de106f20df46ea8ddd09d60484031803703e636546c18065034a3e8c28482991cca18e448288690ce608f2095c16909e103e61288d9481cf36d462f81d703c207946ca8da30326378206bc0d701ce0cdc6da40d781aa035c124824711ed039e16c80190042065481a8233196e039c6ed83b5108213a46ef40e7876232da00bc1ef002d03261cd84eb011d02be242846a808f07dc02340938bc605a2040c39b0de5015e07e802b007a0df4499403f8ce600e417681cb0d2d001e01e81dd054a066c2d080570dfa001c504400f994e32840ae8ca88017130c07c8647091e0fcc1ab800b001e00fc04084170836082c06885b3074a1a9404985470cfa02bc06488e9221a15dc2e0829f0c3e2d72049c00f01a22b9c572800f007e03e41f9848f012634340928eed0c4a187432383570016) (q (ReplayFast.packedGroup 6 0x59e0058afa82c7002c5af416180162b3a0afc00b155d05560058b0482a3002c56f413d80162b9a093c00b16b904960058aa8823b002c5914113801626ea084c00b14290406005895481fb002c4cc40fb80162a8a075ca77095e2a1205dc1870bb602ea074c07d01d203944d780e7099226c2074c0e7138213244df40e780fa03a475480e681d303a407584cb138103ae26289a70082090a074c07d035a03a426289a7008212e44da40e98d9201f407381ad136201f40d684c7135d039e4e780e51379037e06f895d1d7e259c263895a81bf3afc4b380e712c2010406f895e81cf12dc4ad40df8982256a06dc143026a120a068c00b094902de4fc84cb13b9011e1f88645008d019e58981a10b6a191c0ff8311050e1d343a588e90e4a1cc471287470452019c156838503c20b92005c00b016e061c25184f2816f128c4c480d1030e13c4081809b017e053408e80b6819f177c57981cd102902360468074819b040456284c515cd027e1d2848111bd010624f80db0082127c06d8187013e276a045c17902ce3492027cd1b1bf2104c70440418482414c0ed4035875625b40728962802339642ad855301be0b0a005c011025212e4005402781fa0d1a00ec1ad01ed002e06680e9019e009c008803501d60074552860b00161efc24e8a90803b0424067802701d203ac0ff801d01f62c7450182870622013a00ec109019e03a407580cd0bc6004400e80e700810076250810903fe1a9c06780e901d603342d68011006a1efc11188cf0b22186c2418125003a280c4ec912f0746173c3cd84f90dbd00760ff82870622022c1818ad70e9a0e8c2e7801c821303440678027034503ae2e18027019e088c75a8035095a2752066c0e9019e009c008863b01d62aac06685c31d6a088c10f8b24819b283c06889a5062207fc14380cd169a1bb425085d70f361e9471f87270e6a0c0c1168a73055903ae06780e9004e00d42df80d11c922ba43df8e4f01d603ec2568b1c81f7002c4f780e7152103ae0c5800b131d03a60678027006a40a432980351cde03a473780cf004e004401a87bf0c161f0a074c7bf1d6a12b401a80cf004e2752067c03501d2093c06780e9894608ea067c151019e00d43df80e90022009c30580e504c22a2a074c0cf002203a481489890942182c51f40e981a2033c013801101d22ba430587c881d3285c4af80e70c79033e01380cf1d8a262407b80110942236a067c23b004e03442508e4f151204244f4408b850e15ac0ff831123b100761888c5b18d1004601a801d01d6004408983aa8023178c01a801d01d60f6c01a83ab003a03ac008815501a204f200ec01109460eec143803502aa393c068801d03162c640ff80fb009f049c3a7401d919e18d4251818702aa034401a801d04f2262a00ec3570022128c1dd8287030e07fc07d808b0a9e1e82008c1551c9e09d40688035151a25bc550801101d6128c0c3804f0775004601a82751c9e2a8432280d112de16ec1ab8155151a123c1d286b1003a0684006807d0636086411290290ea63e441d586fb0ec20f6c0fd87890022033c0744159892a382a0aac4a10d8a1644716861b08f90546250823a827b1a9c72785af006a133c24a813d158625ec56a83a503fe3c4c12b85791572172473c413d806a125472785af027a12a44c5413d8d4e07fc2e78e4f006a0f3c2548b1882272ba401a902900fa03447278113158625ec56a81a10039044e72780d1006a40a403e84a9163208244c5410981ce062a07cc315001903de4728ebf14ad03be22e81da81cf0c4400640df85d60ba400a40dda1de084a06bc1e303aa367a06ac0a308ed0336592800b169903160418252818739cc12c40c189ce031a058c6711cb102ae10881988153046c88540a78936123c0a540a3830a01a41f083df002501be2438273030a0d0c012c18500d60bc4177802500de41ac034402585e201bc012409fa14e0f32046c2cd011a139c063806b093e225a046c4e7018e39ec0358b0b093e0642034c07509ed018e05880a91981016627284e902d1015e189800c809313e432182870d4e0fc43748050808f1a9c49840318d5a09b2008c48f002100a619881628043079c18e401d8b6600c200bc33b000e0cf2004c0210039001e19b80470072001c12d8016800f00240148007030e293c521848b0091002601483370012011c01c80a707523d8c19a877d000e061c12f8de3149e2964530805900c628ac09a82bd0c4a1b3c20686d28053011c7b1826b0052001c0c3805709320122031c00901820cd447b808d216a3862024c059066e011c1d486291ec6002406083350092239c70c8e15011a42d202cc337008e00240a182bd0c4a386202bca19062a2582024cdf111ce34fc3c888ea808f09ac0048029000e061c19b8335008e015c01082931f2e152c8598135026e04e4024848d00b100863588021062e0c4c4ac405792c20c5c4da404993660c5c4af404784d600240148007030e0cdc19a804705263e5c3d7854b216604d409b8139149e290c2458058808f09ac0048029000e0cd420c801d92ca286c18889ba80130cdc02482750012005c0a1898880130124727805715de00740148007030e0cdc19a8923092a00240a1813511d9002602389ad137a0c946f48008808f011c09c88f305460a9c6bd4059808e33146c78225128d) (ReplayFast.packedGroup 6 0xd4093832f024a395401683aa806b132c0aa402d85ea06fa015c071039500660008016801f04240dd8176800b13cc04d8102800309340008005066209ac00781171d0a0e84016400f800a182400780070032059467c4019800e0014304803d001e09cc1358019000207bc19888c1048e00ac0b28d6680570034151860901c60ad401a802b03ae0aea015c2a3005611542288402805700ac08a8ede806b00ac01a85190d39006630480a1014a26dc6b2909f0032204c07a805906b9003e000800503de00f40068331000e334c5cd826b065218244608cc9054600ec676800f136e01cc324403b822e01747a283a10c9a039a016c01f2165003e01582b507de33c428c8532800b001c12683cc800300f40068331000e003c6a982a103ba018467c8001008a34940658719048e2262000c007001e0cc4196803d04d6016c0298055000232a405e804d001a354c150802d180a359c01a838706fa35946b1905900760014738404580b60ddc08b804480c30184003800f06620cb401e826b00b6014c02a8001195204ec126826280c3001c0078331065a00f4135805b00a601540008ca9017a01341bb800d1aa60a84016900f022200540fb8d6b006a0dfc21a8d628003354c0ee800d05420894000873f05c60b9c33d806105ea06b415981ae80b7001c007833100b60ae43a880630c122262031c05b001e001c00683310572354c3a88d55007a0774150806305c618243814063831a071c39e405b807a0034003800f1aa60a84135832d06620c7c12f805b0202255c4a380610cca0bd40ea806304e625442d584090a7a11dc198800704e209bc12381a71e8a226202dc03d000e003c6a9800d054209ac196821900b6093466983290212044c139817701c217340b883e880b7016c0068315000e003c6a9822704d60cb41268cd3014a0ca412f819f001209cc48c85cd10f606aa02dc00d062a001c0078d53044a32a4113803d05420774016826b065a0cc418f825f0652067c00488310cca016c1398919048e102444c853d0c12110401a405b827e051c6a1805b19f1003e135806500ee003c194803d065a0cc418f800704be09cc1238084801f021c19882b900ee019401e800d000e093403d80450c1204ec1bb800e810f0cc48dd400f856a0774016810b0dc200040074085857600340cf810b010a12e40be4085833e0774150870b0e1a1c443a0905105ce3f840ea891901c101ee1268331000e099415c4077849a001c4db826b0c920284039d09f010a056c66840018e22247c150822500020252032c24d02ca3352031c1a300f901860068d5305420c643a987131f461d446aa403d8662001c6ac8165049a336a01dc5a30b36164c04340378a7e065201acd591ace0fbc6b5402791663954001c8b3004e061c0108003028a01cc030862308fe109a001c1870076001c08f88b30cf6009c06c80210192023c1bb839f072e27240018dc11b8e351c65981e30bce025a001c11f00c6078401a82a3020e0b9c39f87430df21b9c00189fe806b047c67a8827012e3292013c139030e04dc06483528043061c15b803501b2001c066833300421df436886250cde3f3c3de89e3072e1c7c2fb8036804300d423482ed00760484003811f006a0364066833305b2008412988c5016a0bbc00a80dd072e272406280270406067c1938008804300d47ce8121000e047c06c80cd0c020ccc16c81eb007a060c00a857d00420e5c7d68065123a009a01ec1eb05260c2c83e80c2804f04d46f58df31a2e00f40134065911a05e44474037818a0b0201ac183006a048401b807705de11ca01bc1a70fc900d60668121000e180419982ed05d23d8c08f8037016a00542be839715e603e406b88c5018a080c7dc809d00ca01ec01a872910710316462820d018a08fc855801b20c903e61cb87b50bee39642f78143045d00de1748121000e03341998253030615f457980370bed03360fc8183019902ee0b180bb01f226a205dc16304d6047c0e7868716a202ec1d58eff0936034c3f485e70eca07320e7c1cf02c5028e34880a2815f00e413989011172048405781d883cb16ac41985d4813f16dc32083f3013d077e0f881ae83ab067c0d68008808f13e4023410f91023ac2008c5c104f6081c2ed8e2b0406086c0878011236d073e02b807c839b0d5c30383b9033a45ea0e2cef5061e3bca09acdb7203e34d208cc273030e3b040dc834281e7061c0e2403781b2005c01b8461002500de482803681b3061c09a846901b21aac337801705da1a3c07940d988d204d408c801705da1a2c3478c1501b1050624a849b02d504d609a8143028221a472a8470826b04d40a18333084e11fc2348981011d02fe05f839b0025057e53b8a8500620d8c02084c3152100c6542867b02be0aa45488eff09361fa43f386c70f261e1c3cc867914ee099c29e8f1906de287401882dd01d103361cf81230029002e00580cc8397002c4a740a78016029a004c00b0011038600580e08297002c0a541c38016245a0dfc00b0da506f600586548377002c4a241af8016115a0d2c00b1241068e0058338833f002c1fb4089801602220cdc00b1635065e0058896832b002c599419380162d3a0c8c00b168106060058b1482ef002c4e6417580162c9a0b9c00b149d05be00589f682db002c59d416b80162d220b4c00b1535))) (q (q (ReplayFast.packedGroup 6 0x5c0148313016d014601385a900863bfc54187e9033a1d941df809104d608e2021cebf002e00ee0b584cb02cd005e75f801700521efc013803b02d62b4402189f913a6000a021cebf028205ac01383570c8a0c4c0f28060807700cc00b802905ea00ec75f80270db2191424d8abf00c100ce75f8b3c802f3afc01482f50db204a4013801700660144021886d136a037c03391e0808700a417a80170066069401386450085014675f802713f2266c0d080131fe9010e75f82f5131a02f2019cebf004e005c2d8802905ea1b6432287bf0ce60fe4353850909f200e400182ed020a08dc3148283017a405c06f8665205600cc3fb87f5090e23a43e38483081604bc28780c30a7a033a01dc4cd02c100a63df809d005200ec0b48027039201844b4403b9d7e286454e802702d218fc24d803280533afc0138169138a000c4e98a6a804f1efc00b8029004e00ea015cebf1d2e00ac26387aa804f3afc04e86d900a2010c04681c10c82009a028c0430b8a023404e8ebf13f22a740a08ebf0626190c2d586bb0fd23d343b2809112822b42021c09d1d7e010c4fc899b011a2a740288ff50d9603fa028cebf0db1010e75f8043011a173404e81a500a2190c36c834c80a325340d489c48087037c04e8ebf011a29442e6802f143100ee0148017126e03dc01d80431d7e2cd400b806103160aac04e8a9280873afc01480f7166a27c4021801680773afc01d8b3513e2005c49b8abf0087197c2438a9300be0222014cebf002e000c3208029166a03dc57a803b9d7e2cd40458323152500ae53d8323146100a675f802b000600a42e6805100460bb431480431e3a24d400084c5102a10bc8e1803a80a306c4147887e80873afc01580030052190436c80268077261451d81a9150d00ae75f80290c820bb400180390d5e022c14680271e3a00ac49a4029804600a2015c25d000100a63208028804f126c01340299d7e027405e40278b5600cc7598a4880470bb40da843b03660ae42b080ed002a010c38740179d7e0584266816a802738fc0284009808e1d2a000c02700320004091906b0012000483580c50002004c091802107360204235806f1191004e00081230042004c00b839b010211ac037905d0abd005e000906b0189004e000812320d6002685780c48003004c00084690042127c75f802a8003048c0098081004241ac345868f00121abc12a8017000223ba004c0130012127c060819700e10026004826b0042048c00980810d161a3c06886ad04aa41ac47740098d1e1a2c09180130102008483580d10d5a095447780130246020475f800105da00341c08009033e0f6c6f583230195007e01d902a8027048c009846f072e42bc010906b045e008c08680830896195c014801e8047048c203801380420bb400980bf0205004e03b82ed05de1a3c345906b0ffa014c0098465010a22548b98db90046023c2c78c8b21520ecc0db80991071023e792809d052d02168358021057e0ed41d78839016633ac645825502ba223a029d06b1322014c1cb823d011d01de176807702460084056826b010901de26783db1c8601dc0ac401388ca004a047c447015d021604e80b880e73ac43f08e3f0fd21e4c3b283db093216ac19087bb03da3d1c2c085870bda043c1de81e309f901c60328ebf096e04f2032cebf02d60194020800a80cb3afc00d81ca80c301840428065011e2aca012c055004900b60398025804a0062001c0ab117200b403880031df1001600284f081970e9c07540b18d3202c426b40b98702003204ec329002f0c2c04e80171dea385401440ad88ca1a3c34581890205022e107831f0116071400b408b815a001c04540ad863e027611a830b02620cbc1a0401f8bce047a00dc1870082127c00f80ad0036027405c84f2803f0f34056801f21da3c9a064c35709360eda01bc03702d9031605580588187264c425818a817b2a7452888b5133502d630488be815f209c02c403f80761562016c03f1ed202bc01640a3814600b2055c27300590296079802c8023004401640a1823200b204dc5e30255015602a802c80df01bc0164025804a00b204bc5e303a5025606a802c807f00fc016408f840a00b2046c55d005901ae035802c810f06e40164085923600b203dc5e3109d01de2f183ea80e70614016407182f600b2032c21b0059018e13b802c80c3176c016405d8b7a00b202dc3e100590166300802c80ab061404640538d5a066a016c05500a608ac0164055897200b2029c0531caa0eaa029c201065e00b425b8a70809b061c00c402d80a63afc0cc8ec900a63afc48e80ab009a1f240c38ebf00aa014c0168739099a2adc145866501e20b5416c8018805b01343e480e5075600d40c3849f1d7e01543328053005a1b6c02d80591ca618240a6405b805a20bc4ef40598516190435083f101e22f543e2405580aa014c0cc40559d92013402a80350ca501565558a0f123a00b41898053160e138c3e4405380a60fcc016804d030e3aa432080ef098a194c02a807500b218244b9814c80b33e9c7914055809a061c0778ea900a61314329845f08b604ca00cc0190685014e02680411d520b5c592404d8f7e39545658b42808b0bb484780db0ded00f60d08048805b00b408e84c302a100b6016803d0082064201ec4b702a100ee02387f4806b20ec0008370805b) (ReplayFast.packedGroup 5 0x1734005802f003900c600a800b0b9a00c40178033813a005400384c500362a32018c09d002a002c4b783251e020082015c6410015008600a8007099a1454262801b1585005604e80150016001c0198187003600ac25f80210062112404940219dfe1f9c3bb87e90eca126c04f4015802a002c17a80210076011434387b10085011617a80450019008600380e50095005604e80e9002a0b6404e80070042002c02b8eff0fce1e1c87c80488043012c019400b800e133c032800700160082020c05100f90086262801b02e900760d680de801702740e185150fea1e1c04e8007002a0b6487c81bd0082002a00bc01d01f500560268007801241c41ed815900120f6c8388007002e17f43048014802f359400b8768802b014c6b2400782fe060c00381450272050c08f8cc11a9a346c006807f1256319c6e081d103c6008400a8e0d0732013a029cd4d0292055c0418cea80a3014401a83ed014e006c028c4950011000e75f8002801f3afc007404b9d7e02ea018cebf0061012675f815e808f3afc05240459d7e077a021cebf0f85002e75f800a807f3afc471403d9d7e067a01dcebf14c500e675f8a2c806f3afc53b40339d7e2ab2015cebf152100a675f89d8804f3afc4be401f9d7e2b5a00bc0091dba429c1184013801212dc00484b91d7e0024321897d145a027453b831300e60182004c0291d7e0024013803300262c5c0c0863f002e26140cd82aa802f018475f80270012004c0c0863f00662c5c191819b157d004e75f898702d613040b040099d7e009c01480170012007c009817314a228c4331803c80273afc0138009003e068400b802900562bf40b380130b0900ae75f80270012007c0d0802903fe00dc17a8299034a191c27c866b07e20124384816a803f3afc01b802905ea002414c81a5004e191c07e899b131a037a004cebf0f7e00dc00b802905ea009c0048003007200ac4cd80df11a2007c4bf40399d7e1efc0048003002e00a4013816b02ce00fc0b9402b9d7e1efc0048003004e191401b801700520bd4284831500722944518893b0cc61f8470b802a80733afc0148315004e191400b8039008e244201cc7e71f55002675f8037002e00a401389b513f227740b7894d0012161201bc04300a2005c00080450b161efc1768039004e142401d853d0162135c6ad819d0c0e00da01dcebf004e034c01d4045808a121c00b802706ae012c75f8027150600ea022cebf002e000402187bf05da18a403c804509a1014675f804300061efa021c0610086009c322849b004e0d5c02885871d7e010c01385a9002e00a402990d300be3194169405f9d7e02da029cebf0086)) (q (ReplayFast.packedGroup 4 0x24003802c801b061c0044005800e02aa000c00700120034002806b00020252002c00700120034055805900b6061c14c81db09ca004c3f280630fde00140048187029e3ee405a400d8012061c009800d00da048c08d80750fde00240038010801b004c0fc8299001a0bca009c04d001100360038009030e028c00c400b80e2005c0c94009801a002425c8009096e002c0098027062a0c5c01b8f630051004e00380608017002425c80708007001c01a8002800f001c00a8070800f02740058015000e00f40064007813a005400380370c82001c0058015007222d40134007800e00d425b80088017001c00980230016002400a801b096e007a00dc00b001225e43f48765002a00fc24d85ab0d4213e41ab81cd01920ee412f85870afe0eb2009c00b00360854009401b802a002c00484b70051002e24d8007030e031c0058007030e0064178803508ba025c0c780a91dea054c04c807b025a0e3c221862a802b12e40048007030e03bc005c1870002026a003c0070066001c00e802b002a002c19280210fe61b6c29a804105f1001e00a800b003a00ac04e85cd000e196400d83250c2200843f986db05f20144074401b9dfe02743f08e1700350076003800b002a0274015801d00361fcc36d849b05f1006e0d584c50036285a00ec031002a) (ReplayFast.packedGroup 2 0x340038009004a000c000809d01d1000e00480070006011c0028007001200344ba808709e5000e0038009000a00340078975010e13cc002800d0012001c0078975010e016403484490a7a3d8c0018487093e052c1f988dd00160174050400f8012001c000809d0022015400740118022000404e800e8023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25981 : (runProg 6 (evenMask 217) (s25981,get4 s25981 0) p25981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h38 h42 h47 h64 h78 h87 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u53 Z1041 53),Z5406,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2128 121),Z6342,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2910 u128 128),(R (R Z7822 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4366 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u96 Z1228 96),Z5556,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2345 u111 111),Z6654,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z554 4),Z4662,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,Z5809,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7087,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3420⟩,⟨⟨(R u78 Z797 78),Z5163,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1831 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2729 53),(R Z7529 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5456 u91 91) u103 103),Z1088,Z1088⟩,⟨Z2191,Z6442,Z2191,Z2191⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z339 4),Z4414,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z5574,Z1299,Z1299⟩,⟨(R u78 Z2384 78),(R (R Z6730 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z590 68),Z4690,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u15 Z1565 15),Z5832,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2608,Z7173,Z2608,Z2608⟩,Z3527⟩,⟨⟨Z882,Z5186,Z882,Z882⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z7644 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4291,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1127 u94 94),(R Z5485 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2238 u111 111),(R (R Z6529 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u68 Z377 68),(R Z4543 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1339 u94 94),(R Z5728 u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 Z2415 47),(R (R Z6873 u64 64) u128 128),(R u47 Z2415 47),(R u47 Z2415 47)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u78 Z689 78),Z4730,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5848,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2668,(R (R Z7292 u64 64) u128 128),Z2668,Z2668⟩,Z3583⟩,⟨⟨Z917,Z5331,Z917,Z917⟩,⟨(R u38 Z1950 38),Z6182,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2783 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4334 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1195,(R Z5506 u91 91),Z1195,Z1195⟩,⟨Z2276,Z6577,Z2276,Z2276⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z428 65),Z4620,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1404,(R Z5749 u103 103),Z1404,Z1404⟩,⟨Z2472,(R (R Z7008 u64 64) u128 128),Z2472,Z2472⟩,Z3351⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5095 u91 91),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5954,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2706,(R (R Z7467 u64 64) u128 128),Z2706,Z2706⟩,Z3671⟩,⟨⟨(R u4 Z987 4),Z5387,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2076,(R Z6254 u94 94),Z2076,Z2076⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4134,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5411,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u42 Z2140 42),Z6358,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2920 57),(R (R Z7836 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4386,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1244 57),Z5560,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2349 42),(R (R Z6670 u64 64) u128 128),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3086⟩,⟨⟨(R u4 Z561 4),Z4670,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u94 94),Z5814,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2560,Z7120,Z2560,Z2560⟩,Z3430⟩,⟨⟨(R u96 Z803 96),Z5168,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1837 4),Z6042,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),(R (R Z7538 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4187,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R (R Z5461 u91 91) u103 103),Z1098,Z1098⟩,⟨Z2198,Z6462,Z2198,Z2198⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z346 4),(R Z4520 u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z5582,Z1310,Z1310⟩,⟨(R u47 Z2403 47),(R (R Z6792 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z631 78),Z4706,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z5836,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2613,(R (R Z7214 u64 64) u128 128),Z2613,Z2613⟩,Z3546⟩,⟨⟨Z889,Z5191,Z889,Z889⟩,⟨(R u117 Z1914 117),(R Z6130 u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2754 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4298,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1161 87),(R Z5489 u91 91),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2242,(R Z6534 u94 94),Z2242,Z2242⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z387,(R Z4550 u103 103),Z387,Z387⟩,⟨Z1347,(R Z5732 u103 103),Z1347,Z1347⟩,⟨(R u47 (R u15 Z2419 15) 47),(R (R Z6900 u64 64) u128 128),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3211⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5077 u103 103),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1680,Z5852,Z1680,Z1680⟩,⟨Z2679,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2679,Z2679⟩,Z3591⟩,⟨⟨(R Z940 u23 23),Z5336,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u47 Z1986 47),Z6202,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2806,(R Z7733 u94 94),Z2806,Z2806⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4340 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1208 u32 32),(R Z5534 u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2289 u106 106),(R (R Z6598 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R Z461 u14 14),Z4628,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1431 96),Z5789,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2495,Z7023,Z2495,Z2495⟩,Z3357⟩,⟨⟨(R u15 Z716 15),Z5108,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1789,Z5974,Z1789,Z1789⟩,⟨Z2713,(R (R Z7485 u64 64) u128 128),Z2713,Z2713⟩,Z3684⟩,⟨⟨(R u68 Z1002 68),Z5391,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2080 u102 102) u103 103),(R (R Z6290 u64 64) u128 128),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2880 u64 64),Z7783,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1067 117),Z5415,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u42 Z2149 42),Z6394,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2928 57),(R (R Z7851 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z228,Z4398,Z228,Z228⟩,⟨(R u121 Z1271 121),Z5565,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2354 42),(R (R Z6686 u64 64) u128 128),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3098⟩,⟨⟨(R u68 Z574 68),Z4676,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,Z5819,Z1505,Z1505⟩,⟨Z2582,(R Z7128 u94 94),Z2582,Z2582⟩,Z3489⟩,⟨⟨(R u1 Z825 1),Z5172,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u68 Z1853 68),Z6074,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4259,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R Z5474 u91 91),Z1105,Z1105⟩,⟨Z2219,Z6478,Z2219,Z2219⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z353 4),(R Z4528 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R Z5717 u103 103),Z1328,Z1328⟩,⟨(R u47 Z2407 47),Z6831,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3158⟩,⟨⟨(R u78 Z635 78),Z4718,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1637 96),Z5840,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2649,(R Z7253 u94 94),Z2649,Z2649⟩,Z3566⟩,⟨⟨Z899,(R Z5318 u91 91),Z899,Z899⟩,⟨(R u38 Z1937 38),Z6150,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u53 Z2758 53),(R Z7689 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4308,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1172 87),(R Z5493 u91 91),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u42 Z2253 42),(R Z6546 u94 94),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u1 Z398 1),Z4596,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1362,(R Z5737 u103 103),Z1362,Z1362⟩,⟨(R u47 Z2455 47),(R (R Z6931 u64 64) u128 128),(R u47 Z2455 47),(R u47 Z2455 47)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5084,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1698 65),Z5861,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2689,Z7403,Z2689,Z2689⟩,Z3598⟩,⟨⟨Z970,(R Z5365 u103 103),Z970,Z970⟩,⟨Z2030,Z6218,Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R Z7744 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3856⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4346 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z5538 u103 103),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2293,(R (R Z6626 u64 64) u128 128),Z2293,Z2293⟩,(R u121 Z3027 121)⟩,⟨⟨(R u15 Z512 15),Z4644,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1439 96),Z5795,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7036 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3376⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z5114,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z1813 u103 103),(R Z5990 u94 94),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2717,Z7514,Z2717,Z2717⟩,Z3692⟩,⟨⟨(R u68 Z1010 68),Z5397,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6306,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2885 u64 64),(R (R Z7793 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4170,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R Z5424 u91 91),Z1081,Z1081⟩,⟨(R u42 Z2159 42),Z6406,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z268 78),Z4406,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1288,Z5569,Z1288,Z1288⟩,⟨(R u38 Z2362 38),(R (R Z6698 u64 64) u128 128),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3102⟩,⟨⟨(R u68 Z583 68),Z4683,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5825,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2602,(R (R Z7151 u64 64) u128 128),Z2602,Z2602⟩,Z3498⟩,⟨⟨(R u65 Z851 65),Z5176,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R (R Z6098 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4282,Z88,Z88⟩,⟨(R Z1123 u94 94),(R Z5480 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2230,Z6498,Z2230,Z2230⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z367 68),(R Z4538 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1335 u94 94),(R Z5722 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R (R Z6855 u64 64) u128 128),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z682 78),Z4724,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5844,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2663,(R (R Z7277 u64 64) u128 128),Z2663,Z2663⟩,Z3574⟩,⟨⟨Z913,(R Z5324 u91 91),Z913,Z913⟩,⟨(R u38 Z1946 38),(R (R Z6168 u64 64) u128 128),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u53 Z2762 53),Z7707,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4312,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 Z1179 87),(R Z5501 u91 91),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2267,(R Z6562 u94 94),Z2267,Z2267⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z421 65),Z4616,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,(R Z5743 u103 103),Z1394,Z1394⟩,⟨(R u47 Z2463 47),(R (R Z6981 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3323⟩,⟨⟨(R u15 Z708 15),(R Z5088 u91 91),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1741,Z5868,Z1741,Z1741⟩,⟨Z2697,(R (R Z7443 u64 64) u128 128),Z2697,Z2697⟩,Z3629⟩,⟨⟨(R u4 Z980 4),(R Z5372 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2038,(R (R Z6232 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u117 Z2834 117),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4356 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1222 96),Z5551,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u47 Z2310 47),Z6638,(R u47 Z2310 47),(R u47 Z2310 47)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4651,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1453,Z5799,Z1453,Z1453⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7081 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3413⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R Z5144 u103 103),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u4 Z1822 4),Z6006,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),Z7520,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3712⟩,⟨⟨(R u68 Z1016 68),Z5402,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2121 121),Z6322,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2906 u128 128),(R (R Z7807 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4126,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1043 53),Z5407,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2131 u106 106),(R (R Z6346 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2911 u128 128),(R (R Z7826 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4368 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,Z5557,Z1235,Z1235⟩,⟨Z2346,Z6658,Z2346,Z2346⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z555 4),Z4664,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z5811,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7106 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3422⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z5164,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1833 4),Z6030,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2731 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4182,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R (R Z5457 u91 91) u103 103),Z1090,Z1090⟩,⟨(R u47 Z2194 47),(R (R Z6446 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z340 4),Z4418,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z5575,Z1300,Z1300⟩,⟨(R u78 Z2390 78),Z6737,(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4692,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,Z5833,Z1566,Z1566⟩,⟨Z2609,(R (R Z7187 u64 64) u128 128),Z2609,Z2609⟩,Z3530⟩,⟨⟨Z885,Z5188,Z885,Z885⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6118,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u117 Z2751 117),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4292,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1128 u94 94),(R Z5486 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2239,(R (R Z6530 u64 64) u128 128),Z2239,Z2239⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z378 68),(R Z4544 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1340 u94 94),(R Z5729 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R (R Z6877 u64 64) u128 128),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u78 Z691 78),Z4731,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5849,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2669,(R (R Z7306 u64 64) u128 128),Z2669,Z2669⟩,Z3585⟩,⟨⟨Z919,Z5332,Z919,Z919⟩,⟨(R u47 Z1982 47),Z6190,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2784 117),Z7723,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4337 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1198,(R Z5507 u91 91),Z1198,Z1198⟩,⟨Z2278,Z6581,Z2278,Z2278⟩,(R u57 Z3011 57)⟩,⟨⟨Z436,Z4622,Z436,Z436⟩,⟨(R Z1415 u32 32),(R Z5750 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2480 u64 64),Z7012,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3352⟩,⟨⟨(R u15 Z713 15),(R Z5098 u91 91),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1765,Z5962,Z1765,Z1765⟩,⟨Z2707,(R (R Z7473 u64 64) u128 128),Z2707,Z2707⟩,Z3674⟩,⟨⟨(R u4 Z989 4),Z5388,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6258,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2859,Z7772,Z2859,Z2859⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4146 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z5412,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u42 Z2141 42),(R Z6362 u94 94),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u57 Z2921 57),(R (R Z7839 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4388,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),Z5562,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u38 Z2350 38),(R (R Z6672 u64 64) u128 128),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3088⟩,⟨⟨(R u4 Z563 4),Z4671,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u94 94),Z5816,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2573,Z7123,Z2573,Z2573⟩,Z3470⟩,⟨⟨(R u96 Z804 96),Z5169,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1838 4),Z6050,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7540,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4188,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1099,(R (R Z5462 u91 91) u103 103),Z1099,Z1099⟩,⟨(R u47 Z2207 47),Z6470,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z347 4),(R Z4522 u103 103),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,Z5583,Z1311,Z1311⟩,⟨(R u47 Z2404 47),Z6795,(R u47 Z2404 47),(R u47 Z2404 47)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z632 78),Z4708,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1583 96),Z5837,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2623,(R (R Z7226 u64 64) u128 128),Z2623,Z2623⟩,Z3547⟩,⟨⟨Z890,Z5192,Z890,Z890⟩,⟨(R u117 Z1917 117),Z6140,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4302,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1162 87),(R Z5490 u91 91),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u42 Z2243 42),(R Z6538 u94 94),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z389 1),(R Z4551 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z5734 u103 103),Z1349,Z1349⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6902,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z700 78),Z5080,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u65 Z1689 65),Z5856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R (R Z7369 u64 64) u128 128),Z2680,Z2680⟩,Z3593⟩,⟨⟨Z941,Z5337,Z941,Z941⟩,⟨(R u47 Z1988 47),Z6206,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u53 Z2807 53),(R Z7737 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4342 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R Z5535 u103 103),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨(R Z2290 u106 106),(R (R Z6600 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z472 78),Z4634,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1432 96),Z5792,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2498,(R (R Z7026 u64 64) u128 128),Z2498,Z2498⟩,Z3359⟩,⟨⟨(R u15 Z717 15),Z5109,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1790,Z5978,Z1790,Z1790⟩,⟨Z2714,(R (R Z7488 u64 64) u128 128),Z2714,Z2714⟩,Z3689⟩,⟨⟨(R u68 Z1004 68),Z5393,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2081 u103 103),Z6294,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2881 u64 64),(R (R Z7786 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1069 117),Z5416,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u42 Z2151 42),(R (R Z6398 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u38 Z244 38),Z4400,(R u38 Z244 38),(R u38 Z244 38)⟩,⟨(R u121 Z1279 121),Z5566,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u38 Z2356 38),(R (R Z6688 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u68 Z577 68),Z4678,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,Z5820,Z1507,Z1507⟩,⟨Z2585,(R (R (R Z7136 u64 64) u94 94) u128 128),Z2585,Z2585⟩,Z3491⟩,⟨⟨Z833,Z5173,Z833,Z833⟩,⟨(R u68 Z1854 68),Z6078,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),(R Z7593 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4270 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R Z5477 u91 91),Z1114,Z1114⟩,⟨Z2223,Z6486,Z2223,Z2223⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z361 68),(R Z4530 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R Z5718 u103 103),Z1329,Z1329⟩,⟨(R u47 (R u15 Z2408 15) 47),(R (R Z6838 u64 64) u128 128),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z651 u79 79),Z4719,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 Z1638 96),Z5841,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2659,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2659,Z2659⟩,Z3568⟩,⟨⟨Z903,(R Z5319 u91 91),Z903,Z903⟩,⟨(R u38 Z1939 38),Z6154,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R Z7692 u94 94),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4309,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1176 87),(R Z5496 u91 91),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u42 Z2254 42),(R Z6549 u94 94),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u1 Z404 1),Z4599,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1363,(R Z5738 u103 103),Z1363,Z1363⟩,⟨(R u47 Z2458 47),(R (R Z6945 u64 64) u128 128),(R u47 Z2458 47),(R u47 Z2458 47)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5085,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,(R (R Z7410 u64 64) u128 128),Z2693,Z2693⟩,Z3601⟩,⟨⟨(R u4 Z973 4),(R Z5366 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z2032 38),Z6226,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u53 Z2818 53),(R Z7746 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4350 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R Z5539 u103 103),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨(R Z2294 u106 106),(R (R Z6628 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z517,Z4646,Z517,Z517⟩,⟨(R Z1444 u91 91),Z5796,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7052 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3378⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5140 u103 103),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R Z1814 u103 103),Z5994,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2718,Z7516,Z2718,Z2718⟩,Z3696⟩,⟨⟨(R u68 Z1012 68),Z5399,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6309 u94 94),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2891,(R (R Z7796 u64 64) u128 128),Z2891,Z2891⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5429 u91 91),Z1082,Z1082⟩,⟨(R u42 Z2161 42),(R Z6410 u94 94),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z277 u102 102),Z4408,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1290,Z5570,Z1290,Z1290⟩,⟨(R u42 (R u38 Z2365 38) 42),(R (R Z6700 u64 64) u128 128),(R u42 (R u38 Z2365 38) 42),(R u42 (R u38 Z2365 38) 42)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z586 68),Z4685,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5826,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2605,(R (R Z7162 u64 64) u128 128),Z2605,Z2605⟩,Z3501⟩,⟨⟨Z859,Z5177,Z859,Z859⟩,⟨(R u68 Z1862 68),(R (R Z6100 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4286,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1124 u94 94),(R Z5481 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2235,Z6501,Z2235,Z2235⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u68 Z371 68),(R Z4539 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1336 u94 94),(R Z5723 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u47 Z2412 47),Z6857,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3183⟩,⟨⟨(R u78 Z683 78),Z4726,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5845,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2665,(R (R Z7282 u64 64) u128 128),Z2665,Z2665⟩,Z3575⟩,⟨⟨Z914,(R Z5325 u91 91),Z914,Z914⟩,⟨(R u38 Z1947 38),Z6170,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z7708,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4314 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u87 Z1180 87),(R Z5502 u91 91),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2273,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2273,Z2273⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z422 65),Z4617,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1396,(R Z5744 u103 103),Z1396,Z1396⟩,⟨Z2465,(R (R Z6991 u64 64) u128 128),Z2465,Z2465⟩,Z3331⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z5091 u91 91) u103 103),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5870,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2698,(R Z7449 u94 94),Z2698,Z2698⟩,Z3642⟩,⟨⟨(R u4 Z982 4),Z5382,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u38 Z2044 38),Z6234,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3862⟩⟩,⟨⟨⟨Z175,(R Z4358 u91 91),Z175,Z175⟩,⟨(R u96 Z1223 96),Z5552,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2320,Z6646,Z2320,Z2320⟩,Z3052⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4652,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1455,Z5800,Z1455,Z1455⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7084,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3415⟩,⟨⟨Z758,(R Z5145 u103 103),Z758,Z758⟩,⟨(R u4 Z1825 4),Z6014,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3713⟩,⟨⟨Z1023,Z5403,Z1023,Z1023⟩,⟨(R u121 Z2123 121),Z6326,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2907 u128 128),(R (R Z7811 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4128,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u23 23),Z5408,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u42 Z2137 42),(R (R Z6348 u64 64) u128 128),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u57 Z2914 57),(R (R Z7829 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4378 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),Z5558,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u111 111),Z6666,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z557 4),Z4668,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z5812,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3424⟩,⟨⟨(R u78 Z799 78),Z5165,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1834 4),Z6034,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z7531,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4185,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,(R (R Z5458 u91 91) u103 103),Z1093,Z1093⟩,⟨(R u47 Z2195 47),(R (R Z6448 u64 64) u128 128),(R u47 Z2195 47),(R u47 Z2195 47)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z5576,Z1302,Z1302⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6747 u64 64) u128 128),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z599,Z4702,Z599,Z599⟩,⟨(R u15 Z1569 15),Z5834,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2610,(R (R Z7201 u64 64) u128 128),Z2610,Z2610⟩,Z3531⟩,⟨⟨Z887,Z5189,Z887,Z887⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6122,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2752 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4294,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1156 87),(R Z5487 u91 91),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2240 u111 111),(R (R Z6532 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u68 Z379 68),(R Z4546 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1343,(R Z5730 u103 103),Z1343,Z1343⟩,⟨(R u47 (R u15 Z2417 15) 47),(R (R Z6880 u64 64) u128 128),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u78 Z693 78),Z4732,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,Z5850,Z1659,Z1659⟩,⟨Z2671,(R (R Z7342 u64 64) u128 128),Z2671,Z2671⟩,Z3586⟩,⟨⟨Z926,Z5333,Z926,Z926⟩,⟨Z1984,(R Z6193 u94 94),Z1984,Z1984⟩,⟨(R u117 Z2786 117),(R (R Z7729 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4338 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5508 u91 91),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2285,Z6585,Z2285,Z2285⟩,(R u57 Z3012 57)⟩,⟨⟨Z440,Z4624,Z440,Z440⟩,⟨(R Z1419 u32 32),(R Z5751 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2491,(R (R Z7015 u64 64) u128 128),Z2491,Z2491⟩,Z3353⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5100 u91 91),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨Z1782,Z5966,Z1782,Z1782⟩,⟨Z2709,(R (R Z7478 u64 64) u128 128),Z2709,Z2709⟩,Z3675⟩,⟨⟨(R u4 Z990 4),Z5389,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6270,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z2865,(R (R Z7775 u64 64) u128 128),Z2865,Z2865⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4148 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5413,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u42 Z2145 42),Z6370,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2922 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4390,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),Z5563,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2351,Z6674,Z2351,Z2351⟩,Z3092⟩,⟨⟨(R u4 Z564 4),Z4672,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u94 94),Z5817,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2576,Z7124,Z2576,Z2576⟩,Z3471⟩,⟨⟨(R u1 Z814 1),Z5170,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),Z6054,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4254 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R (R Z5463 u91 91) u103 103),Z1101,Z1101⟩,⟨Z2213,Z6473,Z2213,Z2213⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z351 4),(R Z4524 u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1313,Z5585,Z1313,Z1313⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z6805 u64 64) u128 128),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z633 78),Z4714,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5838,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2634,(R (R Z7237 u64 64) u128 128),Z2634,Z2634⟩,Z3550⟩,⟨⟨Z895,(R Z5313 u91 91),Z895,Z895⟩,⟨(R u38 Z1928 38),Z6142,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7684 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4303,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u87 Z1163 87),(R Z5491 u91 91),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u42 Z2245 42),(R Z6542 u94 94),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u1 Z392 1),(R Z4552 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R Z5735 u103 103),Z1352,Z1352⟩,⟨(R u47 (R u15 Z2421 15) 47),(R (R Z6916 u64 64) u128 128),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5081,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u65 Z1692 65),Z5859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2681,(R (R Z7387 u64 64) u128 128),Z2681,Z2681⟩,Z3594⟩,⟨⟨(R u87 Z956 87),Z5338,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u47 Z1995 47),Z6210,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2808 53),(R Z7739 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4343 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1212 87),(R Z5536 u103 103),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2291 u106 106),Z6606,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3024⟩,⟨⟨(R u78 Z478 78),Z4638,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1433 96),Z5793,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3373⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z5111,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1799,Z5982,Z1799,Z1799⟩,⟨Z2715,(R (R Z7511 u64 64) u128 128),Z2715,Z2715⟩,Z3690⟩,⟨⟨(R u68 Z1006 68),Z5394,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2082 u102 102),Z6298,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2883 u64 64),Z7789,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5417,Z1076,Z1076⟩,⟨(R u42 Z2154 42),(R (R Z6400 u64 64) u128 128),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z249 u14 14),Z4402,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1280 121),Z5567,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 (R u38 Z2359 38) 42),Z6694,(R u42 (R u38 Z2359 38) 42),(R u42 (R u38 Z2359 38) 42)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z580 68),Z4680,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,Z5821,Z1509,Z1509⟩,⟨Z2600,Z7143,Z2600,Z2600⟩,Z3493⟩,⟨⟨(R u65 Z840 65),Z5174,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z6082,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4272 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1115,(R Z5478 u91 91),Z1115,Z1115⟩,⟨Z2224,(R (R Z6490 u64 64) u128 128),Z2224,Z2224⟩,Z2946⟩,⟨⟨(R u68 Z365 68),(R Z4535 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,(R Z5720 u103 103),Z1330,Z1330⟩,⟨(R u47 Z2409 47),(R Z6840 u94 94),(R u47 Z2409 47),(R u47 Z2409 47)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z679 78),Z4720,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1640 96),Z5842,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2660,(R (R Z7264 u64 64) u128 128),Z2660,Z2660⟩,Z3570⟩,⟨⟨Z908,(R Z5320 u91 91),Z908,Z908⟩,⟨(R u38 Z1942 38),Z6162,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u53 Z2760 53),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4310,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1177 87),(R Z5497 u91 91),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u42 Z2256 42),(R Z6550 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z415 65),Z4600,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,(R Z5740 u103 103),Z1364,Z1364⟩,⟨(R u47 Z2459 47),(R (R Z6958 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u15 Z706 15),Z5086,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1712,Z5865,Z1712,Z1712⟩,⟨Z2694,(R (R Z7422 u64 64) u128 128),Z2694,Z2694⟩,Z3613⟩,⟨⟨(R u4 Z976 4),(R Z5369 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z2033 38),(R (R Z6229 u64 64) u128 128),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u53 Z2820 53),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4352 u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1219 96),(R Z5540 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4648,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,Z5797,Z1447,Z1447⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3380⟩,⟨⟨(R u15 Z722 15),(R Z5141 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1815,Z6000,Z1815,Z1815⟩,⟨(R u53 Z2721 53),Z7517,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3707⟩,⟨⟨(R u68 Z1013 68),Z5400,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z6310 u94 94),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2897,Z7799,Z2897,Z2897⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R Z5430 u91 91),Z1084,Z1084⟩,⟨(R u42 Z2162 42),Z6422,(R u42 Z2162 42),(R u42 Z2162 42)⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4410,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1294,Z5571,Z1294,Z1294⟩,⟨Z2377,(R (R Z6710 u64 64) u128 128),Z2377,Z2377⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z587 68),Z4686,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5827,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2606,(R (R Z7169 u64 64) u128 128),Z2606,Z2606⟩,Z3505⟩,⟨⟨Z864,Z5181,Z864,Z864⟩,⟨(R u68 Z1863 68),Z6102,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4288,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,(R Z5483 u91 91),Z1125,Z1125⟩,⟨(R Z2236 u111 111),Z6514,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z372 68),(R Z4540 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1337 u94 94),(R Z5724 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u47 Z2413 47),Z6861,(R u47 Z2413 47),(R u47 Z2413 47)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u78 Z685 78),Z4727,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5846,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2666,(R (R Z7286 u64 64) u128 128),Z2666,Z2666⟩,Z3581⟩,⟨⟨Z915,(R Z5326 u91 91),Z915,Z915⟩,⟨(R u38 Z1948 38),Z6174,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2780 117),(R (R Z7711 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4326 u91 91) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 Z1181 87),(R Z5504 u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2274,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2274,Z2274⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z424 65),Z4618,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1398,(R Z5747 u103 103),Z1398,Z1398⟩,⟨Z2467,(R Z6997 u94 94),Z2467,Z2467⟩,Z3337⟩,⟨⟨(R u15 Z710 15),(R Z5093 u91 91),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1762 u106 106),Z5871,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2703,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2703,Z2703⟩,Z3649⟩,⟨⟨(R u4 Z984 4),Z5383,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2055,Z6242,Z2055,Z2055⟩,⟨(R u117 Z2843 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4360 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1224,Z5554,Z1224,Z1224⟩,⟨(R Z2342 u111 111),(R (R Z6650 u64 64) u128 128),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3060⟩,⟨⟨(R u4 Z548 4),Z4658,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1461,Z5801,Z1461,Z1461⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7085 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3417⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5147 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1827 4),Z6022,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),(R Z7522 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3719⟩,⟨⟨(R u53 Z1030 53),Z5404,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2125 121),Z6330,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2908,(R (R Z7814 u64 64) u128 128),Z2908,Z2908⟩,(R Z3915 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4130 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5409,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u42 Z2138 42),Z6350,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2918 57),(R (R Z7832 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4380 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),Z5559,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2348,(R (R Z6669 u64 64) u128 128),Z2348,Z2348⟩,Z3076⟩,⟨⟨(R u4 Z560 4),Z4669,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u94 94),Z5813,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7119,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3428⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z5166,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1836 4),Z6038,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7537,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3732⟩⟩,⟨⟨⟨Z35,Z4186,Z35,Z35⟩,⟨Z1094,(R (R Z5460 u91 91) u103 103),Z1094,Z1094⟩,⟨(R u47 Z2196 47),(R Z6454 u94 94),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z345 4),(R Z4519 u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,Z5580,Z1305,Z1305⟩,⟨(R u47 Z2402 47),(R (R Z6763 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z615 15),Z4704,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u15 Z1572 15),Z5835,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2611,Z7207,Z2611,Z2611⟩,Z3534⟩,⟨⟨Z888,Z5190,Z888,Z888⟩,⟨(R u53 Z1885 53),Z6126,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R (R Z7666 u64 64) u128 128),Z2753,Z2753⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4296,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1160 87),(R Z5488 u91 91),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z2241 u111 111),(R Z6533 u94 94),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 Z2955 57)⟩,⟨⟨Z384,(R Z4548 u103 103),Z384,Z384⟩,⟨Z1346,(R Z5731 u103 103),Z1346,Z1346⟩,⟨(R u47 Z2418 47),(R (R Z6883 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z696 78),(R Z5073 u91 91),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),Z5851,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R (R Z7352 u64 64) u128 128),Z2677,Z2677⟩,Z3589⟩,⟨⟨(R Z938 u23 23),Z5334,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u47 Z1985 47),(R Z6194 u94 94),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 Z2788 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4339 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5533 u103 103),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2287,(R (R Z6597 u64 64) u128 128),Z2287,Z2287⟩,(R u57 Z3013 57)⟩,⟨⟨(R u42 Z450 42),Z4626,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1420 u32 32),(R Z5752 u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2493,(R (R Z7021 u64 64) u128 128),Z2493,Z2493⟩,Z3355⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5101 u91 91),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1787,Z5970,Z1787,Z1787⟩,⟨Z2710,(R (R Z7482 u64 64) u128 128),Z2710,Z2710⟩,Z3677⟩,⟨⟨(R u68 Z999 68),Z5390,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6278,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2878,(R (R Z7781 u64 64) u128 128),Z2878,Z2878⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5414,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u42 Z2147 42),Z6372,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2927 57),(R (R Z7845 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z225,Z4394,Z225,Z225⟩,⟨(R u121 Z1270 121),Z5564,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 (R u38 Z2353 38) 42),(R (R Z6685 u64 64) u128 128),(R u42 (R u38 Z2353 38) 42),(R u42 (R u38 Z2353 38) 42)⟩,Z3094⟩,⟨⟨(R u4 Z566 4),Z4674,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1499,Z5818,Z1499,Z1499⟩,⟨Z2581,(R (R Z7127 u64 64) u128 128),Z2581,Z2581⟩,Z3481⟩,⟨⟨(R u1 Z817 1),Z5171,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1851 68),(R Z6062 u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),(R (R Z7563 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4258,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,(R Z5473 u91 91),Z1103,Z1103⟩,⟨Z2217,Z6474,Z2217,Z2217⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z352 4),(R Z4526 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,Z5586,Z1316,Z1316⟩,⟨(R u47 Z2406 47),(R (R Z6828 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z634 78),Z4716,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u87 Z1594 87),Z5839,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2635,(R (R Z7247 u64 64) u128 128),Z2635,Z2635⟩,Z3563⟩,⟨⟨Z897,(R (R Z5316 u91 91) u103 103),Z897,Z897⟩,⟨(R u38 Z1935 38),Z6146,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u53 Z2757 53),(R Z7688 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4306,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1169 87),(R Z5492 u91 91),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2252,(R Z6545 u94 94),Z2252,Z2252⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z396 1),Z4590,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,(R Z5736 u103 103),Z1358,Z1358⟩,⟨Z2454,Z6917,Z2454,Z2454⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5082,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u65 Z1694 65),Z5860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2684,(R (R Z7394 u64 64) u128 128),Z2684,Z2684⟩,Z3596⟩,⟨⟨(R Z967 u91 91),Z5339,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2000,Z6214,Z2000,Z2000⟩,⟨(R u53 Z2809 53),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4344 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z5537 u103 103),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨(R Z2292 u106 106),Z6622,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z490 u106 106),Z4642,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1438 96),Z5794,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2502 u111 111),(R (R Z7033 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3375⟩,⟨⟨(R u15 Z719 15),Z5112,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1805,Z5985,Z1805,Z1805⟩,⟨Z2716,Z7513,Z2716,Z2716⟩,Z3691⟩,⟨⟨(R u68 Z1008 68),Z5396,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R Z2884 u64 64),(R (R Z7790 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4168,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R Z5423 u91 91),Z1079,Z1079⟩,⟨(R u42 Z2157 42),Z6402,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z262 78),Z4404,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1282 u91 91),Z5568,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u42 Z2360 42),(R (R Z6697 u64 64) u128 128),(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z581 68),Z4682,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z5822,Z1518,Z1518⟩,⟨Z2601,(R (R Z7144 u64 64) u128 128),Z2601,Z2601⟩,Z3495⟩,⟨⟨(R u65 Z845 65),Z5175,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1859 68),Z6086,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z7603,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4280,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R Z5479 u91 91),Z1118,Z1118⟩,⟨Z2225,(R Z6494 u94 94),Z2225,Z2225⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z366 68),(R Z4536 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1334,(R Z5721 u103 103),Z1334,Z1334⟩,⟨(R u47 (R u15 Z2410 15) 47),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z680 78),Z4722,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1649 96),Z5843,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2661,Z7268,Z2661,Z2661⟩,Z3572⟩,⟨⟨Z911,(R Z5322 u91 91),Z911,Z911⟩,⟨(R u38 Z1945 38),(R (R Z6166 u64 64) u128 128),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u53 (R u38 Z2761 38) 53),(R (R Z7704 u64 64) u128 128),(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4311,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1178 87),(R Z5498 u91 91),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u42 Z2258 42),(R Z6554 u94 94),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z2999⟩,⟨⟨(R u65 Z418 65),Z4604,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,(R Z5742 u103 103),Z1367,Z1367⟩,⟨(R u47 Z2461 47),(R (R Z6970 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3317⟩,⟨⟨(R u15 Z707 15),Z5087,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u42 (R u38 Z1729 38) 42),Z5867,(R u42 (R u38 Z1729 38) 42),(R u42 (R u38 Z1729 38) 42)⟩,⟨Z2695,(R (R Z7433 u64 64) u128 128),Z2695,Z2695⟩,Z3620⟩,⟨⟨(R u4 Z978 4),(R Z5370 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u38 Z2034 38),(R (R Z6230 u64 64) u128 128),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2833 117),(R Z7750 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4354 u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1221,(R Z5541 u103 103),Z1221,Z1221⟩,⟨Z2302,Z6634,Z2302,Z2302⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z543 u91 91),Z4650,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1448,Z5798,Z1448,Z1448⟩,⟨(R Z2506 u128 128),Z7077,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3412⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5142 u103 103),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z7518,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3710⟩,⟨⟨(R u68 Z1015 68),Z5401,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6314,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2904,Z7804,Z2904,Z2904⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R (R Z5455 u91 91) u103 103),Z1087,Z1087⟩,⟨Z2189,Z6434,Z2189,Z2189⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z335 4),Z4412,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1296,Z5573,Z1296,Z1296⟩,⟨(R u78 Z2378 78),(R (R Z6712 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3105⟩,⟨⟨(R u68 Z589 68),Z4688,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,Z5831,Z1553,Z1553⟩,⟨Z2607,(R (R Z7172 u64 64) u128 128),Z2607,Z2607⟩,Z3521⟩,⟨⟨Z879,Z5182,Z879,Z879⟩,⟨(R u68 Z1864 68),Z6110,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2748 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4290,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1126 u94 94),(R Z5484 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2237 u111 111),Z6526,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z373 68),(R Z4542 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,(R Z5725 u103 103),Z1338,Z1338⟩,⟨(R u47 (R u15 Z2414 15) 47),(R (R Z6862 u64 64) u128 128),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u78 Z687 78),Z4728,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5847,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2667,(R (R Z7289 u64 64) u128 128),Z2667,Z2667⟩,Z3582⟩,⟨⟨Z916,(R Z5329 u103 103),Z916,Z916⟩,⟨(R u38 Z1949 38),Z6178,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u117 Z2781 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4328 u91 91) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1182,(R Z5505 u91 91),Z1182,Z1182⟩,⟨Z2275,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2275,Z2275⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z427 65),Z4619,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1403,(R Z5748 u103 103),Z1403,Z1403⟩,⟨Z2469,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2469,Z2469⟩,Z3341⟩,⟨⟨(R u15 Z711 15),(R Z5094 u91 91),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5872,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2705,(R (R Z7460 u64 64) u128 128),Z2705,Z2705⟩,Z3651⟩,⟨⟨(R u4 Z986 4),Z5386,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2073,Z6250,Z2073,Z2073⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4362 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1226 96),Z5555,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2344 u111 111),(R (R Z6652 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3072⟩,⟨⟨(R u4 Z551 4),Z4660,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,Z5806,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7086,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3418⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5158,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1828 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2728 53),(R Z7523 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3725⟩,⟨⟨(R u53 Z1032 53),Z5405,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2126 121),Z6334,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2909 u128 128),(R (R Z7817 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩,(R Z3931 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25981 ok25981)
