import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s35998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260753) (lf 990899679691046926) (lf 90117)) (node (lf 99517145063587) (lf 1144052852877934716) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466154191170060422) (lf 7527109350565335220276) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 138003205611608) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1138699) (lf 3473791) (lf 6051252714582900473878) (lf 1138699)) (node (lf 26941055082509) (lf 1144026463994478620) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988943) (lf 1008918473160097846) (lf 14966988943) (lf 14966988943)) (node (lf 8523735143) (lf 1022418280818081818) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 1035923578652311557) (lf 6125057710773940551712) (lf 14161191059)) (node (lf 31339638579221) (lf 837764094328520748) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 9298122885732774887482) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783959) (lf 972881979761164350) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236557) (lf 119855827861588) (lf 7969849220534656024624) (lf 18143888236557)) (node (lf 1423205655460020252) (lf 963865983540707374) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 15101321435) (lf 1135032458745249876) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 7969732107153134878732) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3473755) (lf 8191048004439824875540) (lf 1138823)) (node (lf 56628540203047) (lf 918829986595848220) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 963869282075836468) (lf 14564270277) (lf 14564270277)) (node (lf 8120999977) (lf 972854491970469900) (lf 8120999977) (lf 8120999977))) (node (node (lf 42334217805837) (lf 9060384796) (lf 990893083158052886) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 1008926169741606940) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448785) (lf 1026938369496236086) (lf 5436448785) (lf 5436448785)) (node (lf 974899) (lf 1022421579755667488) (lf 974899) (lf 974899))) (node (node (lf 98966046916740) (lf 98964972961844) (lf 990888685782564896) (lf 98966046916740)) (node (lf 1098979476296204436) (lf 981879282807242796) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 103972048106303450790821912) (lf 9371972912422530613306) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1711436586065756268) (lf 1022435876628267088) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966595735) (lf 1035945570965700694) (lf 990910677626060856) (lf 14966595735)) (node (lf 12819308721) (lf 9297996778346138517550) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 1008923972329013334) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 990896381021896716) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1351813) (lf 3457387) (lf 990882087907393556) (lf 1351813)) (node (lf 335911) (lf 1008905279020367900) (lf 335911) (lf 335911)) (node (lf 44535388872717) (lf 8412697181293080428596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 1022435872199081998) (lf 1941731) (lf 1941731))) (node (node (lf 11745222795) (lf 138546786828293) (lf 8191075029336124031002) (lf 11745222795)) (node (lf 131403384938639) (lf 1135033558256893980) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 1035953265466703926) (lf 14430134467) (lf 14430134467)) (node (lf 2056371) (lf 1022425978070679588) (lf 2056371) (lf 2056371))) (node (node (lf 2214797333) (lf 123154362794038) (lf 990906277968871456) (lf 2214797333)) (node (lf 66524279136297) (lf 8486484153190006341676) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844702937114) (lf 981896877006602316) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17047716064) (lf 990869992742436876) (lf 17047716064) (lf 17047716064))) (node (node (lf 999903581619568782) (lf 1026943869403299936) (lf 999920077514719312) (lf 999903581619568782)) (node (lf 13624729795) (lf 8412679163596036030510) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 9371954915616207143002) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178809) (lf 5903633721598635327502) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79791760605869320014184452) (lf 3424633) (lf 7674701299961603538964) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 139646432886812) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 9371981916323250487348) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 1022401787874983958) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 94566053412871) (lf 990893083426488346) (lf 10805715087)) (node (lf 11879686289) (lf 8264952087519248678956) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 918836586618650682) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 1022424879364341808) (lf 16980549861) (lf 16980549861))) (node (node (lf 7969822190145161576596) (lf 1026922978548154426) (lf 8191327236412815376420) (lf 7969822190145161576596)) (node (lf 1126004372998078618) (lf 1135001672419835948) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218701) (lf 117655797940308) (lf 139103322218701) (lf 139103322218701)) (node (lf 3244301) (lf 990874390789013516) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 1135032459483644004) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649892996) (lf 9298185929530488422446) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876195) (lf 9298194964217533874272) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 990879888481452046) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3424597) (lf 8191291195521168441358) (lf 155655)) (node (lf 99517413531813) (lf 837764092583575580) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 8264979113515059462196) (lf 5973286983) (lf 5973286983)) (node (lf 1108012517094375590) (lf 1022401787203895308) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9597722763) (lf 94567060045852) (lf 7674566193072293806102) (lf 9597722763)) (node (lf 97318390292645) (lf 125351037141020) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966907023) (lf 1135019264605519926) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 1022431474957811738) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 1135002772535476270) (lf 7969732118148251156512) (lf 12013756563)) (node (lf 31339638464533) (lf 8412553061706957799468) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 8486484160886587736122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131065) (lf 999903577525436478) (lf 8121131065) (lf 8121131065))) (node (node (lf 1946378253) (lf 125353386082388) (lf 8191291214212866113584) (lf 1946378253)) (node (lf 69823216705583) (lf 1035923578652377134) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843423) (lf 1144040757645852756) (lf 1843423) (lf 1843423)) (node (lf 3195163) (lf 7969741114352389636108) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3211615) (lf 6789122476433113088020) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1008901980485435420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107537483) (lf 1035926877187506228) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 1022439170599796748) (lf 893027) (lf 893027))) (node (node (lf 112711552835723) (lf 123151744991239) (lf 8191210135125922136086) (lf 112711552835723)) (node (lf 34637904994319) (lf 1135026961187029020) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027432137) (lf 1144031961552699446) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395718072385586) (lf 1022431475360464928) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777027746147745798) (lf 1144013270459334708) (lf 7674674284960909033504) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 94566053740588) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159866687688) (lf 1135009369001230394) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089087) (lf 120960775381080) (lf 2089087) (lf 2089087))) (node (node (lf 12819062935) (lf 117656804851798) (lf 990906279982137406) (lf 12819062935)) (node (lf 1564833) (lf 918829989548884014) (lf 1564833) (lf 1564833)) (node (lf 53332287299617) (lf 9298185951520720978006) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 8191237151226128269324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3408241) (lf 8191102047635353419796) (lf 319495)) (node (lf 3825606697) (lf 1135006070465789980) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 9371927873127721943092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 1022401787740766228) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 139646432673797) (lf 7010510430214329516058) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1144052852273938460) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 981902380672499858) (lf 126451891093558) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056518695862450) (lf 1022439172210409508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972959257) (lf 126452763508790) (lf 999920074293493792) (lf 5972959257)) (node (lf 94300641405253634983526424) (lf 8412724198492798189612) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610379350171) (lf 8486529206778466173004) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 6124985642184786214924) (lf 3326211) (lf 3326211))) (node (node (lf 53328528777241) (lf 123153356161031) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 9371909855430677545006) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 9371972930014716657754) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309881) (lf 990874390923231246) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646727) (lf 3187075) (lf 7674728321559367811092) (lf 1646727)) (node (lf 12550774955) (lf 981886979388424220) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 918836583665713206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1022418280549646358) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 810743599364210734) (lf 990896381961420826) (lf 11879456909)) (node (lf 3959857203) (lf 9371756731943835041836) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 981886979388637242) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 124809335144496) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707987) (lf 102263507845178) (lf 8191147093527231856678) (lf 50031738707987)) (node (lf 3959857197) (lf 6862999539014284247086) (lf 3959857197) (lf 3959857197)) (node (lf 138553297944780) (lf 1026940568519524436) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244303) (lf 7231817308207136849932) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 126451891093509) (lf 12013838499) (lf 12013838499)) (node (lf 12027736542807803314182) (lf 1135002771931463726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 9372081019704308629600) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 7305658328797149446158) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548875) (lf 3424599) (lf 7674521155976508391444) (lf 548875)) (node (lf 6641602578041397330052) (lf 1008900880973791260) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 598085) (lf 9371783757939645825076) (lf 598085) (lf 598085)) (node (lf 991335) (lf 1022408384273760268) (lf 991335) (lf 991335))) (node (node (lf 10403045515) (lf 98959536390151) (lf 7305658333195195957270) (lf 10403045515)) (node (lf 130304007577765) (lf 139646433132572) (lf 130304007577765) (lf 130304007577765)) (node (lf 999913480043151502) (lf 123151745450038) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1958063) (lf 1022439171539320858) (lf 1958063) (lf 1958063))) (node (node (lf 46731190509587) (lf 918833288956182580) (lf 7674593220167616217120) (lf 46731190509587)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 8412724206189379584058) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1022435875822960708) (lf 1040507) (lf 1040507))) (node (node (lf 1946329101) (lf 9060679764) (lf 7674701319752812838968) (lf 1946329101)) (node (lf 17114325179) (lf 7527109347266800336942) (lf 17114325179) (lf 17114325179)) (node (lf 14967070935) (lf 8265123247394833252438) (lf 14967070935) (lf 14967070935)) (node (lf 3244321) (lf 990888684440387596) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3375457) (lf 7674566191972782178324) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1135002771930857500) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 8043744285419708792884) (lf 14698520779) (lf 14698520779)) (node (lf 1007727) (lf 1022405085873045518) (lf 1007727) (lf 1007727))) (node (node (lf 918828891447050372) (lf 125351036682247) (lf 990910675344359446) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 123153356161052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206673) (lf 119854821228598) (lf 15101206673) (lf 15101206673)) (node (lf 2007251) (lf 124809335013408) (lf 2007251) (lf 2007251))) (node (node (lf 14429659287) (lf 112159112134710) (lf 7674701306558673305632) (lf 14429659287)) (node (lf 93696104730989123407855654) (lf 8265105209906579554348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1035940071327039564) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544365527102) (lf 124809469722718) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14966841499) (lf 1026940570734198874) (lf 7674737355146901635140) (lf 14966841499)) (node (lf 1450145) (lf 1008901980485746734) (lf 1450145) (lf 1450145)) (node (lf 1585320401054597152) (lf 9371981935014948159574) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178801) (lf 999920072951316492) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3359091) (lf 990888684977258516) (lf 1368199)) (node (lf 11879653543) (lf 5637586972) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849541) (lf 9298167918430513791028) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 1022413882368851988) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 810742499852582956) (lf 7010555466210603302938) (lf 5435957263)) (node (lf 3288719405) (lf 8412499018511429255212) (lf 3288719405) (lf 3288719405)) (node (lf 12544182333624451366932) (lf 139646433427510) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121131093) (lf 1022424878693253158) (lf 8121131093) (lf 8121131093))) (node (node (lf 12416393367) (lf 139646903238710) (lf 7010591500505180471332) (lf 12416393367)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 9298194953222417596492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 1297089471455658008) (lf 1035953265466703877) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 97926681115941660810297348) (lf 9298140893534214635566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272225) (lf 1135026961187274842) (lf 15101272225) (lf 15101272225)) (node (lf 3473723) (lf 7010456380421731205134) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646725) (lf 3416479) (lf 990906277163565076) (lf 1646725)) (node (lf 11745452171) (lf 102262634922012) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 1008908577555300406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 1022431474689376278) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 837765197262700590) (lf 990899680496353306) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 963864884029079596) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 102262635135034) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 1022431476971077688) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1144016568860000314) (lf 7674701309857208188966) (lf 14698111123)) (node (lf 8389091373) (lf 8264952088618760306734) (lf 8389091373) (lf 8389091373)) (node (lf 69825498701915) (lf 1144034160575987796) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 6493974566855176880140) (lf 3178773) (lf 3178773))) (node (node (lf 8338730055520019054755) (lf 1135033558861054054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 963869282075590708) (lf 118210990497987) (lf 118210990497987)) (node (lf 1099008066820260004) (lf 1135032458745413732) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 7969786151448175050766) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 6493947549655459119124) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 1135001672419213340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 8412634130898297126964) (lf 13490512069) (lf 13490512069)) (node (lf 991333) (lf 1022421578413490188) (lf 991333) (lf 991333))) (node (node (lf 7453250302387237781643) (lf 102263641554972) (lf 7231952421693516349462) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 1035945568885194780) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1071978770662473870) (lf 138546787287094) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974965) (lf 1022413883174158368) (lf 974965) (lf 974965))) (node (node (lf 83418980840614172431630340) (lf 1026919680013271092) (lf 6789194540624220913696) (lf 83418980840614172431630340)) (node (lf 1098979476296319140) (lf 8486421102795223040044) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769429) (lf 9371954898024021098554) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089211) (lf 1022435875957178438) (lf 2089211) (lf 2089211))) (node (node (lf 12819112091) (lf 139647037456468) (lf 990899682509619256) (lf 12819112091)) (node (lf 12819325103) (lf 8264979110216524578862) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 9298140915524447191126) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 7969822179145682452492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 303109) (lf 3514795) (lf 6493992585651732906004) (lf 303109)) (node (lf 1384489) (lf 918833285130780700) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 963869284357554228) (lf 1663115) (lf 1663115)) (node (lf 811051) (lf 1022418280012775438) (lf 811051) (lf 811051))) (node (node (lf 9961448974183116652550) (lf 8053293061) (lf 7010483408616565243930) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 125352379449372) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 1035951066443415606) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1022413883442593828) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 117656670355510) (lf 7969876233336327274528) (lf 1677910037)) (node (lf 1515577) (lf 9298122878036193493036) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 8486466156383682871372) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114833121) (lf 6493893502061884063756) (lf 17114833121) (lf 17114833121))) (node (node (lf 14966841487) (lf 119854821228551) (lf 990906280519008326) (lf 14966841487)) (node (lf 5033730115) (lf 1135002771931168814) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 8412724223781565628506) (lf 15101321433) (lf 15101321433)) (node (lf 3391797) (lf 7010429358823966933006) (lf 3391797) (lf 3391797)))) (node (node (node (lf 335889) (lf 3539315) (lf 7674674278363839266836) (lf 335889)) (node (lf 12416589993) (lf 125351036895260) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 9298185932829023305780) (lf 114912724033677) (lf 114912724033677)) (node (lf 893029) (lf 1022431474555158548) (lf 893029) (lf 893029))) (node (node (lf 3288604689) (lf 1026915281966759980) (lf 8191147086930162090010) (lf 3288604689)) (node (lf 11879702701) (lf 6862999537914772619308) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486509076) (lf 8043699252721969889338) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566517) (lf 124809335062566) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877013) (lf 963872583899070522) (lf 7969849213937586257956) (lf 14563877013)) (node (lf 3959775259) (lf 9371972904725949218860) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956382669815962) (lf 981902372551442516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 5903633720499123699724) (lf 3260681) (lf 3260681))) (node (node (lf 1319065) (lf 125353252028516) (lf 1319065) (lf 1319065)) (node (lf 918844288368394372) (lf 1008901982096457774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 827491) (lf 1026943868396666976) (lf 827491) (lf 827491)) (node (lf 3244349) (lf 6125039686479826386958) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384601) (lf 3359103) (lf 999920073488187412) (lf 1384601)) (node (lf 1417261) (lf 963882476215304220) (lf 1417261) (lf 1417261)) (node (lf 14966988999) (lf 1135009369000722486) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 1022405086678351898) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 981880385338818606) (lf 8191291202118238208026) (lf 1812127763)) (node (lf 12550824083) (lf 94566053494828) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 8265105217603160948794) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 1022439173552586808) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 1135019265209892940) (lf 8191291208715307974694) (lf 120409073868947)) (node (lf 8389042205) (lf 9297969756748374245422) (lf 8389042205) (lf 8389042205)) (node (lf 1576329145255452758) (lf 1135030259721961556) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3293461) (lf 7969714092754625363980) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 138547525812344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14430036163) (lf 1035926877187260468) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 1144040757646000230) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 7969822180245194080270) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 7969885230639977381902) (lf 155653)) (node (lf 99517413499043) (lf 783720896249823260) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 837768492375031860) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 1022395190134030348) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1006739467) (lf 3506559) (lf 6125039690877872898070) (lf 1006739467)) (node (lf 3288702989) (lf 117653516222492) (lf 3288702989) (lf 3288702989)) (node (lf 16040730767) (lf 1026932871938015286) (lf 16040730767) (lf 16040730767)) (node (lf 7449927727) (lf 1022421579353014298) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 6789140497428692369440) (lf 10403111059)) (node (lf 3825639461) (lf 7896044227642150830124) (lf 3825639461) (lf 3825639461)) (node (lf 135804116066455) (lf 9371909862027747311674) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 1022435875420307518) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830107) (lf 123154228576340) (lf 990896383437815856) (lf 2214830107)) (node (lf 1564735) (lf 981880382318624814) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1144039658134208596) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 8191093036038052151308) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3490139) (lf 6051252713483388846100) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 95663149137948) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 981883680853753908) (lf 14564335817) (lf 14564335817)) (node (lf 991305) (lf 1022435872064864268) (lf 991305) (lf 991305))) (node (node (lf 80999653353768227677749252) (lf 117656804573212) (lf 7674701301061115166742) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1026940568519524380) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 1035945568885194806) (lf 6510223433) (lf 6510223433)) (node (lf 811091) (lf 1022424878290599968) (lf 811091) (lf 811091))) (node (node (lf 98966248267908) (lf 1135006071070359604) (lf 8191147090228696973344) (lf 98966248267908)) (node (lf 34638441930803) (lf 1008900880974118956) (lf 34638441930803) (lf 34638441930803)) (node (lf 103972048137830297584074776) (lf 1035930176930496570) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980549853) (lf 120960238510160) (lf 16980549853) (lf 16980549853))) (node (node (lf 12819112079) (lf 1035945571099918422) (lf 8191327247407931654200) (lf 12819112079)) (node (lf 12819308705) (lf 9371783754641110941742) (lf 12819308705) (lf 12819308705)) (node (lf 53332690018385) (lf 9371954913417183887446) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 8191210129628363997196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3506539) (lf 7010510426915794632724) (lf 1613957)) (node (lf 3288670245) (lf 1026919677798285340) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386436) (lf 8486484157588052852788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941707) (lf 124809334865934) (lf 1941707) (lf 1941707))) (node (node (lf 1171595) (lf 138547391594524) (lf 7674584209669826576410) (lf 1171595)) (node (lf 7010555477762724118670) (lf 1144040757645852700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 125352379449398) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1022431475628900388) (lf 1859795) (lf 1859795))) (node (node (lf 3825410069) (lf 125353251864630) (lf 8191291205416773091360) (lf 3825410069)) (node (lf 66524279136281) (lf 981879284820557868) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388194831515674) (lf 1008918474770874444) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162371) (lf 5682263784414951669772) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619536014) (lf 1035951066443415557) (lf 999920078051590232) (lf 999903581619536014)) (node (lf 14161600707) (lf 8486466139891008454702) (lf 14161600707) (lf 14161600707)) (node (lf 15101305049) (lf 8486529214475047567450) (lf 15101305049) (lf 15101305049)) (node (lf 3211577) (lf 6124994650483552600078) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1187975) (lf 3449251) (lf 7969849205141493235732) (lf 1187975)) (node (lf 3959808043) (lf 918836583665713180) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 1135006070466347060) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1022405086409916438) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 1135001673023848492) (lf 8191183115727181119514) (lf 11879456911)) (node (lf 797232803100295312) (lf 8412526040109193527340) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232641470487) (lf 9298077849736501100602) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980549813) (lf 1022425978875985968) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 999920074561929252) (lf 1269787)) (node (lf 1126004372998013082) (lf 1144008871808794668) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160135155916) (lf 1135024762163740756) (lf 123160135155916) (lf 123160135155916)) (node (lf 3260685) (lf 5903651734897633214476) (lf 3260685) (lf 3260685))) (node (node (lf 2885984291) (lf 1144039658604183652) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 9371972905825460846638) (lf 1630279) (lf 1630279)) (node (lf 1892579) (lf 9371981940512506298464) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 8191075022739054264334) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548871) (lf 3473749) (lf 990910674807488526) (lf 548871)) (node (lf 125905692598437) (lf 94563637493788) (lf 125905692598437) (lf 125905692598437)) (node (lf 598087) (lf 8486340042399976734772) (lf 598087) (lf 598087)) (node (lf 9076870067985174806694) (lf 720652912837263372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 95666437472284) (lf 7969714098252183502870) (lf 10403029131)) (node (lf 97318390292621) (lf 126450682986524) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040648847) (lf 1144026463994478646) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 1022435873004388378) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1135002772669693998) (lf 990882088712699936) (lf 14161240211)) (node (lf 3557072917) (lf 8486340038001930223660) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 981886981401952314) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8120901689) (lf 1022425980218163268) (lf 8120901689) (lf 8120901689))) (node (node (lf 18143888187405) (lf 126450682986501) (lf 990910677089189936) (lf 18143888187405)) (node (lf 69823216672815) (lf 95665565122606) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114603743) (lf 138546787582036) (lf 17114603743) (lf 17114603743)) (node (lf 3391773) (lf 6789194529629104635916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3244383) (lf 7010483405318030360596) (lf 1597579)) (node (lf 96218610196643) (lf 1026916379263352860) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107521091) (lf 98964100251700) (lf 6107521091) (lf 6107521091)) (node (lf 893003) (lf 1022398488803180558) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 123154362794012) (lf 990900779739562006) (lf 774698310208405636)) (node (lf 34637770711055) (lf 1144034160575987740) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206733) (lf 1008926169741606966) (lf 15101206733) (lf 15101206733)) (node (lf 2023669) (lf 972865487086747680) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 102263507337270) (lf 7969822190140798730272) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1135001672419541036) (lf 34638441930775) (lf 34638441930775)) (node (lf 1008925627905540248) (lf 1144016568390189114) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902529118) (lf 124809335472216) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14966546583) (lf 1135024762902249558) (lf 990910678028714046) (lf 14966546583)) (node (lf 12416589985) (lf 9371864819434403758126) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401457315920) (lf 9371972927815693402198) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 990906276626694156) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3441009) (lf 6789194534027151147028) (lf 581639)) (node (lf 401449) (lf 1144013269854748700) (lf 401449) (lf 401449)) (node (lf 12249124497688531337228) (lf 8412724202890844700724) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1958091) (lf 1022405086275698708) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 139646903238684) (lf 7674593216869081333786) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 783720896786710572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 1135033558256894006) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 1022413883576811558) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 8926462006) (lf 6789194542823244169252) (lf 5973155865)) (node (lf 11511308765289750265880) (lf 8486511174787770613804) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 121510733439131) (lf 1026932873280389196) (lf 121510733439131) (lf 121510733439131)) (node (lf 3416479) (lf 6493920523659648335884) (lf 3416479) (lf 3416479))) (node (node (lf 53328528777233) (lf 123154362990688) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 8265123225404600696878) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304993) (lf 1035947769116541018) (lf 15101304993) (lf 15101304993)) (node (lf 3359035) (lf 6125012664882062114830) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1187973) (lf 3219847) (lf 7969876226739257507860) (lf 1187973)) (node (lf 11611234443) (lf 1008908577555300380) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 102260219002934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1022421579084578838) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940557) (lf 95661135872005) (lf 8191210137324945391642) (lf 14026940557)) (node (lf 3959873587) (lf 837764092583657516) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1008908577555513402) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 1022421581366280248) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738707979) (lf 102263642062906) (lf 7010591501604692099110) (lf 50031738707979)) (node (lf 3959857181) (lf 7527082325669036064814) (lf 3959857181) (lf 3959857181)) (node (lf 138553499295948) (lf 1035947767908483156) (lf 138553499295948) (lf 138553499295948)) (node (lf 3260687) (lf 7674539165976971395084) (lf 3260687) (lf 3260687))) (node (node (lf 11476983971) (lf 126452763656294) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1144009971320422446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 1035953266674679908) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 990883187016384526) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 7969669061156398088212) (lf 286739)) (node (lf 8412490009117514285188) (lf 1026915279751708700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 918833285667848244) (lf 5973352521) (lf 5973352521)) (node (lf 843849) (lf 1022413881831981068) (lf 843849) (lf 843849))) (node (node (lf 13624270987) (lf 98965106622492) (lf 7674593214670058078230) (lf 13624270987)) (node (lf 130304007577741) (lf 981902372551442460) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071971074081079438) (lf 125351037141046) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 909393) (lf 1022407286104293408) (lf 909393) (lf 909393))) (node (node (lf 46732801187861) (lf 98964972666932) (lf 7969741125347505913888) (lf 46732801187861)) (node (lf 101716973625493) (lf 918828887621337132) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 8486511182484352008250) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 124809335308356) (lf 1007707) (lf 1007707))) (node (node (lf 10477894764999764770828) (lf 138547391594580) (lf 7969849224932702535736) (lf 10477894764999764770828)) (node (lf 1564847) (lf 837765193840148526) (lf 1564847) (lf 1564847)) (node (lf 17114587355) (lf 8412697199984778100822) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 8191147079233580695564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7969714097152671875092) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 1144009971319816220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980235) (lf 8265105214304626065460) (lf 13758980235) (lf 13758980235)) (node (lf 909387) (lf 1022407284896333838) (lf 909387) (lf 909387))) (node (node (lf 918828891648401540) (lf 125353386082332) (lf 999920073622405142) (lf 918828891648401540)) (node (lf 91277957943850287122137102) (lf 1135030259721961500) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 123709085556937) (lf 1135026961187029046) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007219) (lf 138003474546720) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 112155286749191) (lf 7969849211738563002400) (lf 14429642899)) (node (lf 93696104730989123407855638) (lf 8412679162496524402732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866572952) (lf 112158239785036) (lf 123159866572952) (lf 123159866572952)) (node (lf 115457101795695841518534718) (lf 138003609256030) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12819030159) (lf 1026940570868416602) (lf 7969930296323065118788) (lf 12819030159)) (node (lf 104465954111648) (lf 1026916379263664174) (lf 104465954111648) (lf 104465954111648)) (node (lf 15101321437) (lf 1135024762164019286) (lf 15101321437) (lf 15101321437)) (node (lf 3244337) (lf 6051198666989325418510) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3391859) (lf 8191147083631627206676) (lf 1630343)) (node (lf 12416524455) (lf 117653515976732) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 9371954894725486215220) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 1022418280415428628) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 94566925910060) (lf 7674638252865355120666) (lf 2214731789)) (node (lf 3288719401) (lf 783720901215895596) (lf 3288719401) (lf 3288719401)) (node (lf 12544308436063486623764) (lf 1144052852273938486) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131061) (lf 1022425978204897318) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877015) (lf 139647037456438) (lf 7674674287159932289060) (lf 14563877015)) (node (lf 101716906541208) (lf 8486529189186280128556) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029675162) (lf 1135019264605880396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 7674512144379207122956) (lf 3178761) (lf 3178761))) (node (node (lf 1297089471455658000) (lf 1035953267547095140) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 112713432342723) (lf 9371927869829187059758) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101206689) (lf 1144034160576233562) (lf 15101206689) (lf 15101206689)) (node (lf 3506491) (lf 7674539167076483022862) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1253521) (lf 3441021) (lf 8191291198819703324692) (lf 1253521)) (node (lf 12550758563) (lf 1135009369000722460) (lf 12550758563) (lf 12550758563)) (node (lf 14027415751) (lf 1026922976333217846) (lf 14027415751) (lf 14027415751)) (node (lf 16980484269) (lf 1022435872735952918) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 918829990421299246) (lf 990900780007997466) (lf 1204243)) (node (lf 12148170915) (lf 1008900880973873196) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 1135009369000935482) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 972878681226281016) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 1144016568994218042) (lf 7969849215037097885734) (lf 12550627467)) (node (lf 8389091357) (lf 8412526041208705155118) (lf 8389091357) (lf 8389091357)) (node (lf 69825498701911) (lf 1026943867054456916) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 6789122472035066576908) (lf 3195157) (lf 3195157))) (node (node (lf 1351717) (lf 1144040757645852677) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 981883680853508148) (lf 14430052551) (lf 14430052551)) (node (lf 1062975421309026468) (lf 1144039658134372452) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342663) (lf 990888684574605326) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7010456383720266088468) (lf 1138821)) (node (lf 1368103) (lf 1144008871808172060) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 918833288083767348) (lf 14027399367) (lf 14027399367)) (node (lf 827465) (lf 1022424876948422668) (lf 827465) (lf 827465))) (node (node (lf 1155085) (lf 5637373957) (lf 7305739397988488773654) (lf 1155085)) (node (lf 8707655931444491223180) (lf 117655797940252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 139646433132598) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 828750299010629664) (lf 958547) (lf 958547))) (node (node (lf 810731505810817156) (lf 1026919677798285319) (lf 7010555469509138186272) (lf 810731505810817156)) (node (lf 1098979476296319124) (lf 918828890037256236) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332377) (lf 8486529196882861523002) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056411) (lf 124809335324742) (lf 2056411) (lf 2056411))) (node (node (lf 14966595739) (lf 1008923970718318597) (lf 7969930289725995352120) (lf 14966595739)) (node (lf 140200551866543) (lf 8412553062806469427246) (lf 140200551866543) (lf 140200551866543)) (node (lf 1827031) (lf 9371927891819419615318) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 990893082486964236) (lf 3227941) (lf 3227941)))) (node (node (node (lf 565253) (lf 3457381) (lf 7010501419716539875348) (lf 565253)) (node (lf 2751782949) (lf 98961684070428) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 9298122882434240004148) (lf 14698504387) (lf 14698504387)) (node (lf 614443) (lf 1022424877082640398) (lf 614443) (lf 614443))) (node (node (lf 1215997189231337478) (lf 8926461980) (lf 7674566195271317061658) (lf 1215997189231337478)) (node (lf 97318524477583) (lf 1135032458745249820) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107603027) (lf 123153356161078) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 1022418281489170468) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 119855693643830) (lf 8191237162221244547104) (lf 2214797335)) (node (lf 31339772813353) (lf 9371909854331165917228) (lf 31339772813353) (lf 31339772813353)) (node (lf 50033349713947) (lf 963882478497087564) (lf 50033349713947) (lf 50033349713947)) (node (lf 2089213) (lf 7010402336126691033100) (lf 2089213) (lf 2089213))) (node (node (lf 855771900466610318) (lf 119855828107354) (lf 990910678565584966) (lf 855771900466610318)) (node (lf 5570617411) (lf 1144009971320127534) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 8486511200076538052698) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 7231790287708884205582) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598033) (lf 3252619) (lf 7969822183543728963604) (lf 598033)) (node (lf 828759099802173604) (lf 126450682740764) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 130306960662733) (lf 9371972909123995729972) (lf 130306960662733) (lf 130306960662733)) (node (lf 1024109) (lf 972858890016981012) (lf 1024109) (lf 1024109))) (node (node (lf 5436088337) (lf 1026915282100977708) (lf 7010591495007622332442) (lf 5436088337)) (node (lf 11879702697) (lf 810742496564248620) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 8265060181606887161914) (lf 1761367) (lf 1761367)) (node (lf 7852564565) (lf 1022439172344627238) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416458905) (lf 981886982408585274) (lf 8191210142822503530532) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 1035922480349102124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709890977997) (lf 1008923970718318676) (lf 123709890977997) (lf 123709890977997)) (node (lf 3293449) (lf 6789077436038792790028) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 1135032458745249797) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 9371954891426951331886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 9298185957018279116896) (lf 843875) (lf 843875)) (node (lf 3277117) (lf 6493974567954688507918) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1646745) (lf 3383707) (lf 6789095455934860443670) (lf 1646745)) (node (lf 26941055131661) (lf 1026932871938015260) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730823) (lf 1144016568389681206) (lf 16040730823) (lf 16040730823)) (node (lf 909415) (lf 1022407285701640218) (lf 909415) (lf 909415))) (node (node (lf 10134659219) (lf 1008901983103090734) (lf 990910675612794906) (lf 10134659219)) (node (lf 837768498751226002) (lf 1135001672419295276) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441649815) (lf 8412679170193105797178) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1022424880303865918) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868939) (lf 117656670355540) (lf 990910676418101286) (lf 120409073868939)) (node (lf 8388976669) (lf 9371756733043346669614) (lf 8388976669) (lf 8388976669)) (node (lf 1576329145188302934) (lf 1144037459110920276) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3326229) (lf 990879888347234316) (lf 3326229) (lf 3326229))) (node (node (lf 88255274414891845003001860) (lf 139646903238776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777987) (lf 98964100005940) (lf 15503777987) (lf 15503777987)) (node (lf 6912794663) (lf 9372081023002843512934) (lf 6912794663) (lf 6912794663)) (node (lf 3490125) (lf 7674701296663068655630) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 990900779202691086) (lf 286725)) (node (lf 125905692565667) (lf 810742494416699420) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 7896044232040197341236) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720846502) (lf 1022398488668962828) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1812045835) (lf 3539327) (lf 6789122477532624715798) (lf 1812045835)) (node (lf 3020201997) (lf 119852807913500) (lf 3020201997) (lf 3020201997)) (node (lf 13624729743) (lf 1035940071326974006) (lf 13624729743) (lf 13624729743)) (node (lf 8523735087) (lf 1022424877887946778) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 95666438078510) (lf 7231862355198526914592) (lf 12013723795)) (node (lf 3825639445) (lf 8043618180232095678508) (lf 3825639445) (lf 3825639445)) (node (lf 9076798002144061571270) (lf 8265123232001670463546) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139654554501334) (lf 120959030550590) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 15944730714125) (lf 123154362794068) (lf 8191210149419573297200) (lf 15944730714125)) (node (lf 34638576148527) (lf 1008901980485500974) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321431) (lf 126451891093588) (lf 15101321431) (lf 15101321431)) (node (lf 3293463) (lf 6789149493632830849036) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3539291) (lf 6125039689778361270292) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 963865983540641820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211819716) (lf 1008905279020630068) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 991273) (lf 120955675107340) (lf 991273) (lf 991273))) (node (node (lf 81000833945388945089052676) (lf 119855827861532) (lf 7969849206241004863510) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 1035947767908483100) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223377) (lf 117655797940278) (lf 6510223377) (lf 6510223377)) (node (lf 811059) (lf 891800693793931296) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1135006071204577332) (lf 7010591498306157215776) (lf 1237015)) (node (lf 31339772796967) (lf 1026915279752036396) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509769) (lf 9298194943326812946490) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980484317) (lf 124809335406672) (lf 16980484317) (lf 16980484317))) (node (node (lf 14966595727) (lf 117655797940229) (lf 999920075904106552) (lf 14966595727)) (node (lf 1564857) (lf 918829987132964910) (lf 1564857) (lf 1564857)) (node (lf 53332690018337) (lf 8486529212276024311894) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227943) (lf 7969876222341210996748) (lf 3227943) (lf 3227943)))) (node (node (node (lf 122887) (lf 3285391) (lf 7674593213570546450452) (lf 122887)) (node (lf 3825541157) (lf 1035926877187244060) (lf 3825541157) (lf 3825541157)) (node (lf 12248998395249496195084) (lf 981883682867068980) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1941675) (lf 1022439170734014478) (lf 1941675) (lf 1941675))) (node (node (lf 11745222795) (lf 138546786828295) (lf 8191093043734633545754) (lf 11745222795)) (node (lf 8781505959783715651750) (lf 138546787581980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 1135032458745249846) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 972867686110003236) (lf 1859763) (lf 1859763))) (node (node (lf 5972893717) (lf 125353386082358) (lf 990910676015448096) (lf 5972893717)) (node (lf 66524279119897) (lf 9298140892434703007788) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825607806998102042) (lf 9298167931624653324364) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195139) (lf 5903624713299868942348) (lf 3195139) (lf 3195139))) (node (node (lf 999903581216882830) (lf 123153356161029) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 8338874188302428700867) (lf 963865985822670894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961569) (lf 1026940569861783642) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227961) (lf 7674521152677973508110) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1253511) (lf 3473785) (lf 990896381558767636) (lf 1253511)) (node (lf 11745468587) (lf 102260219002908) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 1144013269855305780) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 1022408384944848918) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 1144008872278605868) (lf 7674701303260138422298) (lf 14026940559)) (node (lf 1466419) (lf 810742498980167724) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 9371864826031473524794) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547829) (lf 1022431476434206768) (lf 16443547829) (lf 16443547829))) (node (node (lf 50029725442067) (lf 1035930177802911802) (lf 6789194543922755797030) (lf 50029725442067)) (node (lf 1126002723126591642) (lf 9372080991117006307372) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553499295962) (lf 1144031961552699476) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162383) (lf 6493947545257412608012) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 1144039658134208519) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 1035923579860729902) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859779) (lf 1135030259722158176) (lf 1859779) (lf 1859779)) (node (lf 3227973) (lf 7674584203072756809742) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3490133) (lf 5903633724897170210836) (lf 155659)) (node (lf 125906229469349) (lf 963864884028997660) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436416069) (lf 837768494790950964) (lf 5436416069) (lf 5436416069)) (node (lf 843877) (lf 1022405085738827788) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 95666571690012) (lf 990879889018322966) (lf 11476770955)) (node (lf 95119232770189) (lf 8053751836) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 117653516222518) (lf 16040845455) (lf 16040845455)) (node (lf 2089199) (lf 124809334964250) (lf 2089199) (lf 2089199))) (node (node (lf 7748434236364146507923) (lf 98964972421172) (lf 6789149504627947126816) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 837764096744439852) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798002144061472918) (lf 9298140900131284402234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466033208) (lf 1022431477776384068) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214830101) (lf 126452763508820) (lf 8191327243009885143088) (lf 2214830101)) (node (lf 12819325103) (lf 1135002771930923054) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 139646433427540) (lf 14967070935) (lf 14967070935)) (node (lf 3178785) (lf 7010555458514021908492) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3277151) (lf 7231844334202947633172) (lf 1335443)) (node (lf 127005338427555) (lf 1035923578652311580) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679563) (lf 1135006070466052148) (lf 1679563) (lf 1679563)) (node (lf 892971) (lf 1022399588314824718) (lf 892971) (lf 892971))) (node (node (lf 918813498284261508) (lf 125351036682245) (lf 990906277297782806) (lf 918813498284261508)) (node (lf 91277957943850287122169894) (lf 1026943867054456860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027432081) (lf 1026940568519524406) (lf 14027432081) (lf 14027432081)) (node (lf 2056437) (lf 1022435873407041568) (lf 2056437) (lf 2056437))) (node (node (lf 10256777044238889312262) (lf 102263641554998) (lf 990893083829141536) (lf 10256777044238889312262)) (node (lf 31339772698647) (lf 1144008871808499756) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687640) (lf 9372080998813587701818) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902529086) (lf 999917871176597592) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819062927) (lf 1144031962022789206) (lf 8191327250706466537534) (lf 12819062927)) (node (lf 1515697) (lf 963865983540953134) (lf 1515697) (lf 1515697)) (node (lf 1585320401457315872) (lf 1035945570093285462) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457327) (lf 990910674673270796) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3457393) (lf 7010555462912068419604) (lf 1171591)) (node (lf 466985) (lf 102258474139676) (lf 466985) (lf 466985)) (node (lf 121510062301387) (lf 8486511179185817124916) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 1022407285298987028) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 139646432673799) (lf 990883187821690906) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 6862972516317008347180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1144040757645852726) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389599349) (lf 1022418281623388198) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 138547391594550) (lf 7969786163542802956324) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1008900882584829996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733373595) (lf 9371972922318135263308) (lf 121510733373595) (lf 121510733373595)) (node (lf 3514795) (lf 6789068428839538032652) (lf 3514795) (lf 3514795))) (node (node (lf 1297054836503805968) (lf 1144037459580928096) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 97926090784102505085681668) (lf 8412697177994545545262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101272273) (lf 9298194960918998990938) (lf 15101272273) (lf 15101272273)) (node (lf 3391803) (lf 6493947546356924235790) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253509) (lf 3375485) (lf 8191246162823429537812) (lf 1253509)) (node (lf 11745452195) (lf 1026922976333217820) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 963872580610506806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 1022424877619511318) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 95666437537838) (lf 7674728324857902694426) (lf 14027071633)) (node (lf 3691405347) (lf 918828887084285996) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 1026922976333430842) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 1022424879901212728) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404224881745549475850) (lf 1135009369605242938) (lf 7674674288259443916838) (lf 10404224881745549475850)) (node (lf 8389091381) (lf 810743596075876398) (lf 8389091381) (lf 8389091381)) (node (lf 1826911) (lf 119854821228628) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 7969687071156861091852) (lf 3293455) (lf 3293455))) (node (node (lf 12013854883) (lf 126451891093511) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504451858438) (lf 9372080992216517935150) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 107598678076771388835266596) (lf 9298194966416557129828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211591) (lf 8191102044336818536462) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 990874391325884436) (lf 548883)) (node (lf 8412526037914533249156) (lf 1035922479140667420) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 663625) (lf 7896125296833490157620) (lf 663625) (lf 663625)) (node (lf 843817) (lf 828739303894351884) (lf 843817) (lf 843817))) (node (node (lf 11476885643) (lf 8925921308) (lf 990883187553255446) (lf 11476885643)) (node (lf 130303739076749) (lf 1008923970718318620) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159822) (lf 126450682986550) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 663601) (lf 1022408385615937568) (lf 663601) (lf 663601))) (node (node (lf 83417800140907063963435012) (lf 981883683739484212) (lf 990883188224344096) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 7896125292435443646508) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426882133) (lf 1008908579166224442) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 1022439174357893188) (lf 1007675) (lf 1007675))) (node (node (lf 10805797015) (lf 138547525812308) (lf 990896383974686776) (lf 10805797015)) (node (lf 17114325167) (lf 7896044228741662457902) (lf 17114325167) (lf 17114325167)) (node (lf 1827035) (lf 8486484176279750525014) (lf 1827035) (lf 1827035)) (node (lf 3326241) (lf 7010591487311040937996) (lf 3326241) (lf 3326241)))) (node (node (node (lf 106501) (lf 3440993) (lf 990879888884105236) (lf 106501)) (node (lf 1035923583082487942) (lf 98959670804508) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663171) (lf 8412679166894570913844) (lf 1663171) (lf 1663171)) (node (lf 909355) (lf 1022408384407977998) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 126450682527749) (lf 6493974574551758274586) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 1144037459110920220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008921229187940496) (lf 1144034160575987766) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056439) (lf 1022439171941974048) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 8926167094) (lf 990896382364074016) (lf 963853893275631750)) (node (lf 93696104703966975552176150) (lf 8486466138791496826924) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794139) (lf 1135019264605585484) (lf 1794139) (lf 1794139)) (node (lf 17114718431) (lf 5903597691702104670220) (lf 17114718431) (lf 17114718431))) (node (node (lf 14966513807) (lf 1035947767908483077) (lf 8191327254005001420868) (lf 14966513807)) (node (lf 1597507) (lf 1035923578652622894) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1144031961552978006) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260721) (lf 6124985643284297842702) (lf 3260721) (lf 3260721)))) (node (node (node (lf 139271) (lf 3424627) (lf 7010591491709087449108) (lf 139271)) (node (lf 11879653541) (lf 119852807667740) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 8486529193584326639668) (lf 121509793849485) (lf 121509793849485)) (node (lf 1663147) (lf 1022424877485293588) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 7969786158045244817434) (lf 3288473613)) (node (lf 3288719377) (lf 9371729710346070769708) (lf 3288719377) (lf 3288719377)) (node (lf 102762974708232082422267924) (lf 918836584202731578) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 1022431475763118118) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780629) (lf 102263507550266) (lf 990893084097576996) (lf 10805780629)) (node (lf 1531963) (lf 1026915281094344748) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1144026463994839116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 990873291277369356) (lf 3211529) (lf 3211529))) (node (node (lf 1297089471455625232) (lf 1035953267681312868) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125907840311491) (lf 8412724199592309817390) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 9372081016405773746266) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522875) (lf 990876589946519566) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1384593) (lf 3473789) (lf 990910675210141716) (lf 1384593)) (node (lf 12550758539) (lf 1144016568389681180) (lf 12550758539) (lf 12550758539)) (node (lf 14966989003) (lf 1035930175722176566) (lf 14966989003) (lf 14966989003)) (node (lf 15906480301) (lf 124809334931478) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 95666437783598) (lf 7969930273233320935450) (lf 1543675923)) (node (lf 12148170899) (lf 1026915279751790636) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1144016568389894202) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 1022435875017654328) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 1026932874152804428) (lf 990896382766727206) (lf 14698111115)) (node (lf 3557138461) (lf 8486313017503677579310) (lf 3557138461) (lf 3557138461)) (node (lf 69825364451415) (lf 1035951066443415636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 7010483400919983849484) (lf 3227925) (lf 3227925))) (node (node (lf 55528357437477) (lf 1144040758250029158) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503794375) (lf 1008905279020384308) (lf 15503794375) (lf 15503794375)) (node (lf 1099004218327990436) (lf 9372081021903331885156) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375437) (lf 8191147080333092323342) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7674539170375017906196) (lf 1204357)) (node (lf 30239724216359) (lf 95661135872028) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270279) (lf 9298077846437966217268) (lf 14564270279) (lf 14564270279)) (node (lf 827433) (lf 1022425976460066828) (lf 827433) (lf 827433))) (node (node (lf 24740957921293) (lf 8926167068) (lf 7674674279463350894614) (lf 24740957921293)) (node (lf 1062946280693907596) (lf 1135024762163740700) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436448841) (lf 981902372551442486) (lf 5436448841) (lf 5436448841)) (node (lf 974947) (lf 1022418281220735008) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 1035926877187244037) (lf 7674638256163890004000) (lf 83572884127876)) (node (lf 9002839869819446395028) (lf 9371864818334892130348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 1026922977675739194) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056379) (lf 1022439174492110918) (lf 2056379) (lf 2056379))) (node (node (lf 10805764239) (lf 1026938371845161046) (lf 990906279579484216) (lf 10805764239)) (node (lf 17114325179) (lf 8486340039101441851438) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 8412724221582542372950) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 7674701295563557027852) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1155205) (lf 3457383) (lf 7231862348601457147924) (lf 1155205)) (node (lf 3288670247) (lf 963869282075574300) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 9371909858729212428340) (lf 14698504331) (lf 14698504331)) (node (lf 109412288176133264657432618) (lf 1022425976594284558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11745239183) (lf 8053293063) (lf 7969714100451206758426) (lf 11745239183)) (node (lf 105015240155279) (lf 1144039658134208540) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 1135030259721961526) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 1022421580024102948) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 119855827861558) (lf 990900780410650656) (lf 3825410071)) (node (lf 31339772813337) (lf 8265123224305089069100) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696389844703002698) (lf 9298122895628379537484) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089185) (lf 7674485122781442850828) (lf 2089185) (lf 2089185))) (node (node (lf 999887088542466190) (lf 1135026961925505114) (lf 990910679236673616) (lf 999887088542466190)) (node (lf 13356277955) (lf 8043744282121173909550) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 1008926171352268890) (lf 15101321425) (lf 15101321425)) (node (lf 3424567) (lf 7674512145478718750734) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335897) (lf 3375481) (lf 990893083023835156) (lf 335897)) (node (lf 1400875) (lf 8053506076) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1035926878395613236) (lf 121510062301325) (lf 121510062301325)) (node (lf 893005) (lf 1022435872601735188) (lf 893005) (lf 893005))) (node (node (lf 5436219409) (lf 1035922479140667397) (lf 7674674281662374150170) (lf 5436219409)) (node (lf 11879702673) (lf 7896017206044386557996) (lf 11879702673) (lf 11879702673)) (node (lf 52232775721031) (lf 8412634134196832010298) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564533) (lf 1022418282294476848) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563942553) (lf 1008908580038639674) (lf 990906278237306916) (lf 14563942553)) (node (lf 105015911276699) (lf 9298194935630231552044) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103322218715) (lf 1026938369496236116) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326217) (lf 7010438364923710062604) (lf 3326217) (lf 3326217))) (node (node (lf 1843361) (lf 1135032459349426276) (lf 1843361) (lf 1843361)) (node (lf 1026930679425286276) (lf 8486529190285791756334) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811075) (lf 9371972933313251541088) (lf 811075) (lf 811075)) (node (lf 3309885) (lf 7674566188674247294990) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1646761) (lf 3408255) (lf 7010456384819777716246) (lf 1646761)) (node (lf 24741897609229) (lf 1035940071326973980) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027382927) (lf 112155823800374) (lf 14027382927) (lf 14027382927)) (node (lf 1040495) (lf 1022408385213284378) (lf 1040495) (lf 1040495))) (node (node (lf 10403094675) (lf 1026916381478387758) (lf 8191327230915257237530) (lf 10403094675)) (node (lf 1482805) (lf 1144008871808253996) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 8486466146488078221370) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 891817186468347966) (lf 7986667575) (lf 7986667575))) (node (node (lf 981886983751221386) (lf 117656804573268) (lf 999920074696146982) (lf 981886983751221386)) (node (lf 1423169371576303644) (lf 837765192095285294) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 123710025195735) (lf 1035953265466703956) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 8191075021639542636556) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044227608580) (lf 139647037456504) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127008023044291) (lf 1135006070465806388) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 1144052852273938552) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539277) (lf 990896381156114446) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 990906276760911886) (lf 90119)) (node (lf 125906229436579) (lf 94561624227868) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 8043618184630142189620) (lf 5436416071) (lf 5436416071)) (node (lf 1071983720075411622) (lf 1022399588180606988) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812062219) (lf 94566925828124) (lf 7010483406417541988374) (lf 1812062219)) (node (lf 90673421184014633310388236) (lf 123151745450012) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966939791) (lf 112158239719478) (lf 14966939791) (lf 14966939791)) (node (lf 17114718439) (lf 1022425977399590938) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 95666572296238) (lf 7674584212968361459744) (lf 14161207443)) (node (lf 7852204085) (lf 8264979109117012951084) (lf 7852204085) (lf 7852204085)) (node (lf 8191327264458147414166) (lf 8412697184591615311930) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131097) (lf 138003474792510) (lf 8121131097) (lf 8121131097))) (node (node (lf 1946378261) (lf 125353251864660) (lf 990906279042613296) (lf 1946378261)) (node (lf 69823216705591) (lf 1026916379263418414) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 1135033558256894036) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 7010510422517748121612) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3162463) (lf 6493974571253223391252) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 981880382318559260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1026919677798547508) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 124809334849548) (lf 909421) (lf 909421))) (node (node (lf 81000834017453136398098436) (lf 123151744991237) (lf 990896381692985366) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 119854821228572) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 1135024762163740726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 1022425977802244128) (lf 679987) (lf 679987))) (node (node (lf 10256632912558071889926) (lf 1144013270325116980) (lf 7231952427191074488352) (lf 10256632912558071889926)) (node (lf 31339772796951) (lf 1035922479140995116) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509721) (lf 9371981919621785370682) (lf 123709622509721) (lf 123709622509721)) (node (lf 1139548161054703836) (lf 1022439175163199568) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10403111055) (lf 117656670634070) (lf 7674728344649111994430) (lf 10403111055)) (node (lf 1564849) (lf 8412634127599762243630) (lf 1564849) (lf 1564849)) (node (lf 53332689952801) (lf 1026938370838528086) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 990899679556829196) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 3375473) (lf 990883187419037716) (lf 188423)) (node (lf 335909) (lf 98964099989532) (lf 335909) (lf 335909)) (node (lf 12249124497688531386380) (lf 9298140896832749518900) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958115) (lf 1022399588717477908) (lf 1958115) (lf 1958115))) (node (node (lf 1433743) (lf 138547525812252) (lf 6494001596149522546714) (lf 1433743)) (node (lf 8781442908838841073806) (lf 139646433427484) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569875) (lf 1144039658134208566) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 1022435873675477028) (lf 1728691) (lf 1728691))) (node (node (lf 3825475609) (lf 126450682740741) (lf 8191327234213792120864) (lf 3825475609)) (node (lf 11511025036863824265240) (lf 9371927868729675431980) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350227) (lf 9371954907919625748556) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 123154228772960) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9298122879135705120814) (lf 1613893) (lf 1613893)) (node (lf 15101305041) (lf 9298185953719744233562) (lf 15101305041) (lf 15101305041)) (node (lf 3277113) (lf 7969669057857863204878) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384583) (lf 3506553) (lf 8191210134026410508308) (lf 1384583)) (node (lf 11611234467) (lf 963872580610506780) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 9372080995515052818484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 1022413882503069718) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 1144008872412823596) (lf 7969849208440028119066) (lf 10805715085)) (node (lf 3691421747) (lf 9297969755648862617644) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 963872580610719802) (lf 52232641372183) (lf 52232641372183)) (node (lf 138554908639412) (lf 1022435874480783408) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 50031738724379) (lf 1035930177937129530) (lf 990888686185218086) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 810743594062610478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520908) (lf 1008926169741606996) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211535) (lf 6789095450437302304780) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 1144039658738401380) (lf 11476967587) (lf 11476967587)) (node (lf 12027664485213765386246) (lf 9298194936729743179822) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859747) (lf 1144037459111116896) (lf 1859747) (lf 1859747)) (node (lf 3293509) (lf 7231871352502177021966) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 286731) (lf 3408215) (lf 6789077440436839301140) (lf 286731)) (node (lf 125906229502117) (lf 981879282806915100) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 9297996781644673400884) (lf 5973286981) (lf 5973286981)) (node (lf 8121016421) (lf 1022407284762116108) (lf 8121016421) (lf 8121016421))) (node (node (lf 13624254603) (lf 98964972404764) (lf 8191075027137100775446) (lf 13624254603)) (node (lf 97318390243469) (lf 138546787287068) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159878) (lf 119852807913526) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 138003474497562) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 837768495663366196) (lf 7010510433512864399392) (lf 1220629)) (node (lf 101716973740197) (lf 9297996777246626889772) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 9371927876426256826426) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 972885278296047684) (lf 1024123) (lf 1024123))) (node (node (lf 2214830093) (lf 8926462036) (lf 999920075367235632) (lf 2214830093)) (node (lf 1564859) (lf 1144009971319881774) (lf 1564859) (lf 1564859)) (node (lf 140202699612375) (lf 1144052852273938516) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211553) (lf 7969786150348663422988) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7305631310497920057364) (lf 1597587)) (node (lf 783718705347707014) (lf 95665565057052) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980291) (lf 1144013269855010868) (lf 13758980291) (lf 13758980291)) (node (lf 909411) (lf 1022401787338113038) (lf 909411) (lf 909411))) (node (node (lf 7527046280383705464964) (lf 125353251864604) (lf 8191291199919214952470) (lf 7527046280383705464964)) (node (lf 91277957880799342247591950) (lf 1035951066443415580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15101206729) (lf 1035947767908483126) (lf 15101206729) (lf 15101206729)) (node (lf 2007267) (lf 120957017284640) (lf 2007267) (lf 2007267))) (node (node (lf 118207768879251) (lf 112155286749189) (lf 8191183119025716002848) (lf 118207768879251)) (node (lf 34638307581975) (lf 8043744281021662281772) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311374549144) (lf 1026932871938080844) (lf 119311374549144) (lf 119311374549144)) (node (lf 14093884496544902398014) (lf 1022439175700070488) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966546575) (lf 1008926172358901850) (lf 999920076306759742) (lf 14966546575)) (node (lf 1515681) (lf 981880382318870574) (lf 1515681) (lf 1515681)) (node (lf 1585320401457250336) (lf 9298194958719975735382) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522863) (lf 8191327223218675843084) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7674638249566820237332) (lf 1237127)) (node (lf 11342766245) (lf 112155286749212) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 1008905280631341108) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 1022408384810631188) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 139647037456412) (lf 8191102050933888303130) (lf 3288473615)) (node (lf 1450033) (lf 8264925065921484406828) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 138546787582006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121131109) (lf 1022421580158320678) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805780631) (lf 138547525812278) (lf 8191147092427720228900) (lf 10805780631)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 1035940072535146572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164750401552) (lf 1144037459715145824) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926681079912863791333380) (lf 981880384332185646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 9371981937213971415130) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440955) (lf 6789095451536813932558) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384581) (lf 3391869) (lf 7969930269934786052116) (lf 1384581)) (node (lf 12550791339) (lf 1035930175722176540) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 981886979388424246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1022425977131155478) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 837765197128482862) (lf 7969876230037792391194) (lf 14027202705)) (node (lf 3959840787) (lf 94563637575724) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215052822) (lf 1035930175722389562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 1022425979412856888) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1135009369739460666) (lf 990893084231794726) (lf 12550627475)) (node (lf 3959791645) (lf 7896017207143898185774) (lf 3959791645) (lf 3959791645)) (node (lf 53332690034775) (lf 1135026961187029076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 990876589812301836) (lf 3326223) (lf 3326223))) (node (node (lf 12013887651) (lf 1135033558256893957) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 837768490630168628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008066820260036) (lf 9371981942711529554020) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 7674638246268285353998) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 5903651739295679725588) (lf 548899)) (node (lf 8412526040113556504708) (lf 94566053412892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 729161) (lf 8043699249423435006004) (lf 729161) (lf 729161)) (node (lf 8121016393) (lf 1022418279878557708) (lf 8121016393) (lf 8121016393))) (node (node (lf 13624369291) (lf 9060139036) (lf 7674638250666331865110) (lf 13624369291)) (node (lf 792728653582860428) (lf 1026938369496236060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978771065127054) (lf 8053751862) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385143260282928) (lf 792721501991600160) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980732527781374738436) (lf 1008905281637974068) (lf 8191102054232423186464) (lf 83418980732527781374738436)) (node (lf 828761849185206420) (lf 8412634126500250615852) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769431) (lf 9298167921729048674362) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072827) (lf 1022431477910601798) (lf 2072827) (lf 2072827))) (node (node (lf 10805797007) (lf 139646903238740) (lf 8191210153817619808312) (lf 10805797007)) (node (lf 2089151) (lf 8043618181331607306286) (lf 2089151) (lf 2089151)) (node (lf 17114587355) (lf 981902374564741206) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 7231952416195958210572) (lf 3178789) (lf 3178789)))) (node (node (node (lf 172037) (lf 3490145) (lf 8191075026037589147668) (lf 172037)) (node (lf 1035923583015338118) (lf 837768490630152220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1794251) (lf 8486466143189543338036) (lf 1794251) (lf 1794251)) (node (lf 811083) (lf 1022413881966198798) (lf 811083) (lf 811083))) (node (node (lf 1215980696489771014) (lf 126452897726492) (lf 6789122479731647971354) (lf 1215980696489771014)) (node (lf 97318524510351) (lf 1035953265466703900) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728595) (lf 1026943867054456886) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 1022408385884373028) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 9060384822) (lf 7674728328156437577760) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 963864886311043116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909905947) (lf 1144026463994544204) (lf 52232909905947) (lf 52232909905947)) (node (lf 9408965512754617893054) (lf 6051171644292049518604) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841495) (lf 119854821228549) (lf 999920076709412932) (lf 14966841495)) (node (lf 4765294659) (lf 95665565368366) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 9372081014206750490710) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 6789068429939049660430) (lf 3309873) (lf 3309873)))) (node (node (node (lf 204817) (lf 3506547) (lf 7231952420594004721684) (lf 204817)) (node (lf 12416524453) (lf 123151745204252) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301381) (lf 1026919679140855860) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 1022425976996937748) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 1008900883591462956) (lf 990888685379911706) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 810742494550982700) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308434414017740820) (lf 7896125300132025040954) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 1022435873809694758) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 102263641767994) (lf 7674701308757696561188) (lf 12416393365)) (node (lf 4228341787) (lf 9298185928430976794668) (lf 4228341787) (lf 4228341787)) (node (lf 9224362949183415074970) (lf 9372081008709192351820) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 8191020978444014092300) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164750401552) (lf 125352379449349) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 125907840344261) (lf 8486511175887282241582) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859683) (lf 8486529217773582450784) (lf 1859683) (lf 1859683)) (node (lf 3195197) (lf 8191048001141289992206) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1646737) (lf 3506557) (lf 8191327227616722354196) (lf 1646737)) (node (lf 6862972516324592599178) (lf 112155823800348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027415695) (lf 102262634922038) (lf 14027415695) (lf 14027415695)) (node (lf 1135037413527748780) (lf 1022439171270885398) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1812111379) (lf 963865986695086126) (lf 990906277566218266) (lf 1812111379)) (node (lf 12550824099) (lf 1035922479140749356) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 8043744288718243676218) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 124809335210040) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 1035940071326973957) (lf 8191210143922015158310) (lf 14698373275)) (node (lf 8389042221) (lf 810743598491795502) (lf 8389042221) (lf 8389042221)) (node (lf 1576312652513886294) (lf 123153356161108) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3277077) (lf 7674566187574735667212) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 138547391594616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1026919677798301748) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074083391570215076) (lf 1135033558257041510) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440973) (lf 7674674275065304383502) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 990876590349172756) (lf 1335429)) (node (lf 30239724199971) (lf 837765192095219740) (lf 30239724199971) (lf 30239724199971)) (node (lf 14027399365) (lf 9371864822732938641460) (lf 14027399365) (lf 14027399365)) (node (lf 8121000009) (lf 1022431474018287628) (lf 8121000009) (lf 8121000009))) (node (node (lf 42333143965709) (lf 5637373959) (lf 7969822184643240591382) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 1144031961552699420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 1008923970718318646) (lf 6510223437) (lf 6510223437)) (node (lf 974931) (lf 855771896774901792) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 1035926879268028468) (lf 7969786161343779700768) (lf 810731505810817156)) (node (lf 1098977826827436180) (lf 963864884029325356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 103971162662587912732344344) (lf 9298185936127558189114) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 972891875365814352) (lf 2072701) (lf 2072701))) (node (node (lf 12819112087) (lf 1035945568885194757) (lf 8191291218610912624696) (lf 12819112087)) (node (lf 17114325167) (lf 837765196256067630) (lf 17114325167) (lf 17114325167)) (node (lf 2089183) (lf 8486511197877514797142) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 7969849200743446724620) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1220741) (lf 3391851) (lf 7674584206371291693076) (lf 1220741)) (node (lf 3825541159) (lf 981883680853491740) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 8265123228703135580212) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 1022431474152505358) (lf 1958125) (lf 1958125))) (node (node (lf 1187983) (lf 9060679708) (lf 990879889286758426) (lf 1187983)) (node (lf 131403519221903) (lf 126451891093532) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 1144037459110920246) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 1022424878559035428) (lf 2056403) (lf 2056403))) (node (node (lf 5972893719) (lf 123154228576310) (lf 7969930276531855818784) (lf 5972893719)) (node (lf 66524279136309) (lf 8412697176895033917484) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844703002650) (lf 9371909871923351961676) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2072801) (lf 7969633027961332547596) (lf 2072801) (lf 2072801))) (node (node (lf 999903581619568790) (lf 1144034161180262490) (lf 8191327260602071187536) (lf 999903581619568790)) (node (lf 14161584323) (lf 8265105211006091182126) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 9298167939321234718810) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 990873291411587086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598041) (lf 3408249) (lf 8191183112428646236180) (lf 598041)) (node (lf 3154485291) (lf 138546787041308) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 9298194940028278063156) (lf 130306155323533) (lf 130306155323533)) (node (lf 892973) (lf 124809334915092) (lf 892973) (lf 892973))) (node (node (lf 9731956877) (lf 94566926450732) (lf 7969822186842263846938) (lf 9731956877)) (node (lf 11879686313) (lf 8043591158634331406380) (lf 11879686313) (lf 11879686313)) (node (lf 52232775720983) (lf 8486421110491804434490) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852433461) (lf 1022421580829409328) (lf 7852433461) (lf 7852433461))) (node (node (lf 14564139161) (lf 1008908580172857402) (lf 990910676283883556) (lf 14564139161)) (node (lf 1126004372998078634) (lf 9371981911925203976236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053766861) (lf 1035945568885194836) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195149) (lf 7969669056758351577100) (lf 3195149) (lf 3195149))) (node (node (lf 15100813457) (lf 1135032458745249799) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878448541828) (lf 1026916380605972526) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811043) (lf 1035951067651424352) (lf 811043) (lf 811043)) (node (lf 3350935) (lf 7969714093854136991758) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 990876590483390486) (lf 7379454317793767374980)) (node (lf 3288703013) (lf 112158239719452) (lf 3288703013) (lf 3288703013)) (node (lf 16040845521) (lf 963882476215304246) (lf 16040845521) (lf 16040845521)) (node (lf 909359) (lf 1022413882771505178) (lf 909359) (lf 909359))) (node (node (lf 12013707411) (lf 1026916381612605486) (lf 999920073890840602) (lf 12013707411)) (node (lf 3825639475) (lf 7527109346167288709164) (lf 3825639475) (lf 3825639475)) (node (lf 118211661586583) (lf 963872582892437562) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 1022431477373730878) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236565) (lf 119855693643860) (lf 7674701315354766327856) (lf 18143888236565)) (node (lf 1423205655862738988) (lf 95663149203502) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 15101321435) (lf 125352379449428) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 7674584201973245181964) (lf 3211543) (lf 3211543))) (node (node (lf 95119098552483) (lf 1144052852743716988) (lf 95119098552483) (lf 95119098552483)) (node (lf 15503909063) (lf 1144013269854765108) (lf 15503909063) (lf 15503909063)) (node (lf 131407143297191) (lf 124805308178464) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244369) (lf 8191210130727875624974) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p35998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48a2f8c5e10be117d62f085f48c13178c30446078bc6181a302c5e30c09180e2f186028423010410842198082086210ac0410429085e020821687b7010c1ed43d980860f621efc04307bd0f7602183dc87c3010c1f0435f8e3a0d7a1b0c71d06c10d8e38e83628be717842f945f78bc217da393c7170e4d4bd638792f4a5e71c3c97952a78e364a9a93dc05124f51d0e3a180188127024c32b43c3880217941e186c8a5f7194413a82730d924be626084c300654bde328864f013249aa97ac7130e2a3432979c7130e223752978c0530a0d4bbe2ec85db1bd94bb637986f51b5d4bae342868117cd4ba67d09065031644d2973c43901860262972c41d08420f123d4c84f0f514b8e0c28e78a5c342d481381851ee14b7e25e85750a7d4b762ba872a89e313c436452d380c24b4c05352db8226230a41dc84f107502de02280b68eaf216c3ab8060a5b3200c0e787df0f294aee03092bb03ed0ae615c8230a5af13cc27d81c2a58f07549638522a5ab204c3bec8690ef9214e43888530d511dce4358772a5a71d7c3aa52d18f22075a967c7b7105e1db2966c0f502514b2e1c58ba0a58331e49608cd28f7b218c3de52c98dba215643188550d511ee643887b8902b216c40a476590d21d92963c81510b61e42962c38519a51d7e435875ea5870e1c960c38917194afe1b8836d11a126ce076807e936326cc4d8807ea57b201426952bb8f321d5295cc04d05991e6e42d879aa56f278c4f3807ea56b039403f52b382be01fa390d1cf0dae18ac39052b185f20bdc93951fb8e2a0e1c41b481ba3f6206a408c86310214abe3f087d4907b213c41e523ba4763032956c8330b594aae25e856f0a794aa637986810e554a9e32786c30aad4a9621b8656a3d720748f552a38d22195a950d065031a44d294fc42d08cd472e11082b486cb1c748e4836523960bdc17c9276a53b1e4c3acc75900c1472638e865504e609d48e447c590b61f123e4c82f0f914a6e25e84eaa53319f43954841908218f293ac71d0d8e0bdc17c92750ab121be36b8c2a8e971d2c437529781423ec294ac71d04de0e341b15289818e125234cc713103a1a648f55245a51220423a8c71d04de0e6c347835f0d761cda34cc81b0e561d4434c9244a4db21ec40d51eb8e26150429f863324d91cc6388873082f71c7413a817b06c921e638e91ea906f1bdc397481d8e1e21e443e87510e9621b440e92948e9b1d3441b523580c248d41a652958a8214fc315869b0e414a4e33e86f70e554a4639487408a5b0b3c1d945298a5201ec29652698e3a49a2947c71d07221cda946c71d02ee499a286c22b0599141e28686b90a0d1cb634287110dee0e2c396528b844245d2944c86310fd4a1e21c843500654a1638887210f5e4a0e38886f30d021cb22fec5db0bf94a062f1868907fe1c0c305527f885a498293ec24f0be149ee2f185e70461208e3a68822a4f321c440e5277887a49d621d8032a4e710cc2178032a4e31cac8fcd1f9103949be3398298a4db1a7c395526b8bca179c0195269871e0d9a933c4bf0b2215623fcc84f0ff1499643788711091498e8e68846a4c319d4910525f8cfa4976388872ca4b71784370866b0be149660f68236a4af031c13783990591495613782c8a4a702d424952518bc219bc910523b870e2fea3d7d23b10f11d3e3a787aea49f097c16882ac8c931934324835e907f20fc31e524d8c7a20844278840a497098c175835aa493196c923c70f0e41490e323863f24851cae388872aa48b21b439052438dc217c291fc53d088e48fc40d524190f248fe43d87f4a47b206c91dc87b10d91eb642787aca47308bc3458232a46f0144117868b242148d63e38759908a1d62190c041049e079410a4317862e1acc1904101897e154a07fc10101fe1b22919c2f106bd48c635d86c70a0948be20b8415227d48b601f815700fd48ae0f2821304221b9418d522983ca084a913c251049e0a62912c4190836119a911c24b048e44641479102a4431c741348656a43f1a242168656a20309041239100a43b0144129807e823703f408d521b84920d1a90cc0fd02ae046a90bc71b015602b4280c2650cea10c432b44fd8a0213f4364521581fa0c4c08d5213815602b433a8298a2370e941d6911a815700f4055479990d61e62906c05124194846127805103ca08ca907c0e901d64472906c233003e01fa905c05104a208d2003c011000e000403083e70ea61fae43487eaa41305dc903c38f23e5481607d8120a3c31c6c2bf91e0a4071a4424c520182e205d401947cb90f61f2a8ffc71105d61bdc1ad91dd0e5947f68f385aaa3f721ec41851f98e9621f28fbc71b0b2a15528e3d1c70ab147d61fc8032a3e71c7413483628f9b1c443e687d30e961d3443e88230e5618cc2a051f18ce60a728f7c2f1063d47b604d81f3053d17be2f085eea3d70d841b186b30c8a1c9a8eac71b23a947a638b867108621c9c3588556a3cf473441851e587aa00ca8f1c71b097e16348f0c4370aa1477e38d84bf0b1a10dc2ac51dd90fa476e43887cca3b30a641d08318a3af1c4440d881d0ea21d2c436887d0e42189c39551d5886e12fc2ac51d38e221a1412f872d0c7a21f441fc871107d474617b8232a39f1c4c25d853ca39b21ec43c51cb8aae1b1c1b251c98aae471e26284c700654716131826115a5) (ReplayFast.packedGroup 6 0x8529d7d287275d4fb612b8212a7d712fc28453e98aea4ce29f3c6db0dba1b3c61553e58dde145c2b784e8a7c715cc2ba8db88c4f189c92e53e18de21bbc65353df819e033488e53dd810e02da9edc0db01a23f6a9ecc781024d3eee01b803b1f754f5e78c85fb1dad4f563cf8754a7a744848c585a9230d4f469e88c650dbe36329e8c6d10da630ba9e7d2f90a114f3635d86c70a114f2e0868032a793098c158511b8832446a9e3c2670cad4f16404887ea78707840fb53c1851e084a9dfc7230dc20f7423353bd8e624eee8f385aea773056409153b785f249a29dac513022612e426953b381ce02ca9d8c7730efd4ebe3448656a75b037c05953958e9a16b2331c66327294eae21484488a431d6440b8520a7531a7c319853ca74f07cc1e385f6a74b043c19c831aa7471a249d0c70307fe180a9cfc2e710a94c9625d86eb26494e763768854a7370994164539984ca195a9cbc4bb0a7d4e561e585eca727083c18f539185e24bec919538fa3f21502981c6e526054e3692387af0e5d4e2e14f84610bed4e26269880110f94e1e38186c8a70b12ac996c42d0d124cb29c1c66d27031b942f7537f8c6e14f29bec68d0e6d4dee0448032a6f31a3c9a453778cce491a9bac38d26c94dce3669246a3b3083c8ec835ea6e31454267536f8c9a48ca9b6c20f0be14dae38186048df7176c37d8854a6d30bc41b0536784ea0d8a9b2c26f24654d8e3ec877502294d863ad886ca53b4a740e6535f8eae1da29aec07d26b701e429944ef87c613ba9acc6cd247d4d5e32a829ca6ab039c235535384a608d29a8c3fb00654d3e03984b4a69b0bc418d534b874e1cda9a4c3950e6d4c4625c9310a68f083c33785f6a68b01cc29953438dae48fc91e887aa68318ac923533f8dea144c39791e70b594cf6134835ea6770bc436443018fd2202442a84d306021c3299cc6eb0d9a4c7a99bc6610daa491a99ac26924654cce04680aaa663080c14c532f89764c9290bc431242d4cb61ff848ea6570e34982531fa3ae14f43158633263d4c9636b930123ae14f443e9324a653189c3955327a39a14f4992c6330e554c8e1f18602a643208c29f531f8e564c7643e874b248d4c5e30186090c7e1a2c93e9317045d4c6e3458602a63307a410846778cee195a98bc1e50be14c5693c853ca6271b5c91f53118a2a13a21ebc66d07ae17ba987c26f05994c36411875ca59b19ac96652ada6024ab2985c2c9059609b411953098f6e1d52983c157023d4c16137835ea607083c18c5301a4f21d2c39052ff8796144c25c86db099d4b7e09592d38efa1d22966c6e10bdd4aae255842d091d0b7616e82db00fd493e214884ca4970ba41ad481b903616b291fc665248d48ae21b855d0aa1488e214853ca42f156c2a8521585c20b7c03f52138afa12fc2a851ff84c60d6a8e7c5e10bde17cc35686e504aa195c1448210a38f204427444918c96124288dc3bd080121ee21491ce90e300d4969486b8e2648fa390c70f0e4121a638d91c690c701049154861807a485a42dc03d24252166126922290af0e1c8ff4851808e4b3215cc0510571213e38892de909b1c4c95548458cfe493a286c26d0a19210e1c2924a906f1c4441b4839875e446a403c1572429045601b811483f300e40fc41fb807207ea0fbc03903ed0f3e01d83ce879b00ec1e643d180760f42051c0350145029601a80a4814f00d4053412b808e04aa094c047025104b6023812c824f011c0934119806e046205cc045017102ee02280ba844b012411242278092089a111c049044507f601c81fc845301241144117806e045a1f4c04b07d10fae02583ea87cf012c1f343ef80960fba1f6c04b07d91cbe388872e8f1721c43c5480190e2201a3adc87b0eb51d1e42287468f3b21143ce4763908a1d8a3dac8450f691dae422876a8fdf211440047e5908a1fba3f0c85b0fc91e9642d87a48f03216c3c0477590b61dd23dfc7e10f7d1eae3f087aa901b20e440647fb90721fea420c84f108120be427884c9013218c43047bb90c61eea3f4c86310111f7e3ef87e890331f7c40c48038fbe200a3f9c7df0fe51f7641787dc8f6f20bc3db47a7905e1e9a3cfc82f0f3d1d1643587448fc721ac3f147d790d61f5a3c4c86b0f111d0e4348742904f21a441347a390d21e8a354c8590d511d7642b86a88eb72144354463d908618f2030c75d00c11d563ad80608ea71d5403047498ea6018200cc74900311d1e3a380188e8b1d1400c52fd8796198c36d844901360a7c0f985ec8fab1f543f088850e650d6e38a835a8e671c4439945418e2615022a2c7130a8914f6389853c8a7f1c4c29f45438e26150a2f6c5d90bd94b962f292e4a4b3014492c5237849e48da91cc051247149f62f0927ca4df09a493752578d22495a933c71b24cd040638d8100a4671c749195229849e48a290cc03f2431046e01f811aa41f039c907422f80a208ba118c051046108ce0288232846f014411b440180a6100239bc7190e6d08d602882348427010410951d180a247422aac71b0aa9154e38d855286cf1c741b345598e3615622a8c71b0aa1155e38d8556a3d3157c8f440b1807a02c2056c03d015907c62f381f0878b17941e24121807e048208ec03f0239182e2f1860aa40b00fc9024135809e04d2057c03d015d02ce01e80b2823f00fc08f4123807e)) (q (ReplayFast.packedGroup 6 0x544e12582411d9513ce20e84f2aa23541472c4f279e4e3ab475a85a31d513c9ea888f210b4a3c9aa88c5a90b4e3cbaa87ce5d0b523962a84d5092a1b3964a85c6951ca15426a8295079d521a5474c5505831a531aa81cea302fe3a12723ce5709c2391aa80c5e10bc6369430c8daca98f17842f194c6a9ff2a346b6816719e153f60aa8122a9f717842f18d859afe18346c254f99a6634c43078d2ea9ef04a496a851ea9eb03f409054c7a98e53ce3088619156d53c662e860d18ad53be2f58c56a9db50b43c654eb8bc2179ca5954e99dee1c2c79554e78c2218646eb54e5804e02b2a71c5eb1d45538609d8128a9bf012c0238e6ea9bb17842f18d5f0c1e3572a6dc6b70d86142c23c8508a9b302fc24a54d78bc6179c11954d59d62534e79285a91e55534631d8542a99f3a8c2668eaca99b15bc25e853e912717842f283dc89e7178c2f284f30801223e447889300fd532e22b841f07b553261968e62a95b00fca5654c78bc2178ca62cab90c1a2afaa61c157024553062f085e3297f29143068a42a97b107c0758459096952ee713818b1cbd508e0759422a92f1d5ca4b54b9a6120b5aa5bc17502e249aaa5ac6470c9e01340298498a967095c10a54b19d3a3a4c1848e4aa95f3c7479784e11ced52b607e808b24d552ae3708726a95319f4375925ca6db1b949b654a78aea15c467c54a599ee15cc68254a38eaa1f2490d54a18c7e1914164549f86425244a4ec66f0bdd526e1de83dca93310dc24a44ff89fe140c36454978f220752a4ac2530465524e07d814d026952460f28210a91f03a405553e5897a4f92a46c3210c09522e17b827306bd52260aa811ea90f4a3409a54858cda0f542fb54838cea0a7a08dc15902354d560769354a903146437591e7a3ce16b2a3fc04f009a0712a3dc17728c749d4a3154758862156c2aa546382ee4bec1b352758d8e49d297dc65504e609d443452ad8dee49728e4c2570431289e3819390944300b410a488b8a324ab22c3c85d0e19153e1c793688a8f161c97d8a270d721b1c5108a33111622341c8937d0a8e153c8e48366a5f74bec2b685870d722884a3f8a32a89748f42a152fba8964bec51754618d1a167c94752fb944228cca3d8a290b0e1ae436384b70d62288451994611116223438e865b248e21b4936853f02c61a34a318a2525f60e441b35463a8c2196ca414587945e288451985870dfe28b63088a2c8b0f28845199475144e1a34a318a31145e5204512865b097a51842c38a292907491c439881127ca0f8c30886031459161e3468587251d52065108a330b322884519870128ff4df45108391146551f6016822ea8eb51f4a3a54639442518aa3eca210b2628caa3dc73b146151d621b9474a8b71bfc1c89426a8972884a2d52758ab210f493a4a21944228a4a258a270afe10dca3d86c728e951ee21b857f02f6222c4469475098a131c0198177287951d60bb8558a8972884514873f1462196ca3092470cfa21b48e692dd289551b61ff87030a094b7637a92dca5a31d5c96854518cde0a72a25ca25274628b43088a2e94474a340bb865506cd2886a258a2f0cfa51d4395887d0e965144518873f14521cec51986eb0cfa51d439588830e9a186451586e128da288424f8a230b5551d62b99475144951b6338946d0e4d51e60458362a8ef05dc1b054758ae2289ca38c4bf28e1487e2f1921ea8e715f4080547182ee4fc2a37c57d242d288e28c8a22a8db1bac39f8a2928c21c8c2af8a23144e146425d8571253221fc3f484cf078e18642f78a2aa8d7042c26454698e06180a9e2d3c524b9519e173875aa8cb0f1c22154638e7628caa30d4611445280e1308a02a8c31b44517545f841e517614c829f05c202b2a2dc73d14655166255929ea3b3196c8ec54578d760c62a2ac2f123de0c640ab811ca8a7083c3378298a8a3196ca2891d986e6491c1bd86cb0d9a1b54a298ad3173e2f7c17882690cde4762a29c6cd0db22ddaa28c65b248e1b34517544fa39a4972a26c2a1053a080c1358032a8971bdc50e51e7a3ce1caaa24d2630e55511e32d86d9248d4db6337936ca88b2e4c5bfc38716fd4e4638e9390a8871b5c923412f805a009c09793cea83b03fca1c4105826a041c08286c88edf10b4348941c802b005400680b707ce1fcc3b75441a85a1d2208cc4cd01ea0462238c4710c8611a2232c46508aa195a96cc0db25b2129aa1fc015079d50f617b827324d150ee08a83470f921de2a1cc155023950de3cf87e6844b17ec1125435840a19bc2f854338ffe129aa18c15104a60d4aa17c32f0bf6089aa16c77d024d045e0c58116a8570c4c08f54298dca17da3c3c7f30f0d125e0878309099a0c7461344918922125aa13c6870e6d509607784b4a847117425a5421824e004c111541fa83e146428b8b1ea83f2ca42898b36a83b19d49cc541b8c1a36b2a0cc40b0ead505e3218655053150561a783b2a82719cca08c6e30e4d117e227845f0cad503e0a280f509c204aaa06d409016d502e2e684b4a8131dd43b4540782121b22a02c0f5022d500e0f48214a803093c11753ff822a003405153fd81fa0472416c76b10594fee04580aca7f30cb40f08226a7ef020c05b80a50ebe1d9a9d8c115276204a29fac08301714fce04680eb01594fc621b85950ab147d697c93cf0a0a04cc8fa53ef84aa) (q (ReplayFast.packedGroup 6 0x246c42c8b7d1d96531a913c78f03993b2e33986af0e4e060c73f86952a723a225bec91b16f9216648d81112a1219cc35787270ca20a7442c94c692371944339891b1d960a7c12a829c9d9719cc328891b244e08e403c807500ce17942f086af0e4e39ac1ee8111038e4feca56843f0ac21174a9285331d960954a889505245e545406d80492a1605049b1c75728653b2e03c80670ca24d6c90a8298923719cc35787272a121944362891b0042008c0318ecb27f6157c0be835f036252d2765c065004619cc35786510d8a17842f3829f1dd6085248dc5e10ce61abca8486510d8a179c765891b00e603a49ea491b8ce6542476585e50bc21abc3938e6b07ba0444328935b0e3e01fca5893fb08ba246ca98936292374fec22e94ad031a246c20a8e58a96304dc33995090bca17843578e6b07ba0444328935b0d8a179c14f821505fa0c6c07e815924d60244a6394371e07063c70d8e231c06105c1268f02a86f063c70b535b808200f414f4e6b8222542433986af0e4e194436285e10bce1c7c034807100ee01ec03e84031cd63b2c9ad936327ab0a7c10a93fd06354d8e36286af04f20a3c04594ad063249ac079891b26c63aec18594c0a6c70504a9e936307014d6e765818d12364ff4a8b4f0380761c2c02280cd2469246e36285e10d5e09e414793fb295a0c64726846108ba54947298e591caa091418185eb028e036c48d93d49d97194436285e10bce1abc14e8299295a533a735c07b00ee044433986af0e4e1944a63952f16fa0a740c18e7f1cd639a40564e6b88ba1a547444e69804e04726ffc7590e161f1c1a64b7d8222531ca8486730d5e1c9c42cc8592a5e1b142f085e50d5e063c0c18e09051e548c18c8e7b1d0a4ee418185eb1d161c2c62b485983063a021dcc08501450446a8486730d5e39a439385c326b619443628b7d1dbe0c6ca17829f01d20ec474e8e4b028652c474985e50bc23b3c7518dff0bc609e442c8f0329de3b2c20881630e1217ac21f855f298207f462a8c27188239ac29485330f2e044426583b909b6054c3be85431cc604ac40f83270df550be2f085e727dd4d6e2f086730d5e1c9c73485c316fa3b7c3629509063619442f3829926b60852781c6c50d5e0c6c74e8e791c96061c18294c09dbf05642994b7d8bca178433986af1cd23b3ca8486510d8a179c03b807b00fa2df476f829d053202b410a80271dd7047418d4edf88461074201807d00f601dc2f085e704f20ec474e8ea31d523a9c126804b1d964f04a958e0d01ae1104aa1811d1cc603f409e8e79031221c2765ce9d0ca21b14357829f06323a4c9fd93b9060639e4725818729812df67348423083a100c03e85e50bc219cc3578ecf2a12193c32886c50bce10fc2358b7d0636085414c83b11d463a9ca588e93076e39ae13c88590bd607f4a1b83ce96fb01a403885e50bc219cc35787271cd23b3c327842308d602a493580f30b8614a420e840300fa01eca8486c50bce4ee4aa193fd06324f0473586b70d86143c26d85e30bce3bac11995130ca2191c16286c524d20ecc0d28f031dbe38dc7658e7f06520aac5be4f03a9be53eca86813d02523c0c3c2803b000a1e9c7858efb285e3b42a86c6951ce153ee06e80cf1c7d3c0e3ac86950f0604a47384eeb8752541a767c42107b939a62f285e10ce61abc3938e6907ba01f4a848ecf0bc6179c1198eeb07623a72775c6730d5e1c9ca848e691d9e194436285e10bce3bac14f8f0304aa533e18d82149e07550c1d895410e163ab2775c6730d5e1c9c7348edd8bc21794a914ecf8ca217842f29523053939a6a6783b107521b14328867305320a742f095090d5e1c9c2f38e6906360854190807d047254e47678e6b060a5432767d5251d9e3bd47908e5d1dae3b9c781841501ba050c024832929453b3ea788e6b9dba1a547784e698ce6194414e80e7007a0a64a8486af0e4e178c2f382790e3e54ecaa1815527fa53f4a1c82fd0046009c079823300fe02b4201845d1cd63b3c734870b1ce53b3e3288647058a544c362835f1d9e1c2c76e8ecd1dd63a04152832f16fb0d5c5be4ecf808e3bd47908f111dae3b9c09e80dd00760cb4a514e6baa263b3c7358f210d2a3b9a767c6510c8e0b1476e8ecd1dd639a4152832f171539ae0a5834d0f821f0c3be87d71cd6049c195832d1d9d39ae7308e6b06ae0dfaa0dc5e10bc6506c6d354cf8bc654242f38e9d1d5a3a8c38594ef29f6533c725953b2a8608ccaa05543829a03ec08e55419d2a178c2f08e9d1cc60cb4661953f8c1a3322a78c5e10bc61c2ca784c5d8c1a3172a9ec30506063932a77ce9d0d8a17843578e9306320c0ca77553b80f2082409155398b8e508aa9bc45d015954d612382411d6d4f569ea81fcaa6700ec01c8ebeaa6310542088f0ca577078495d552f831a060c7245509875e5422a96c0d301b6387a9ffc77327fd54ae2f085e31c1a392c7548ea30322110453f952994fa183c53d55098ce61944a8483ad0531548e23083dea9bb53746b055098ce61abc39386c32a12171ca91845d01d64feca93d3f10ac5549601b803b1ca9548e32883ad053954261d69508aa2f0634a8b5509a9d60c4ca8455218042018c056551f8c8e193c247551d862653aaa8dc1671b715416a828e4eaa33489c1195517831e3812a8ad5052a1d48be91784152a21) (ReplayFast.packedGroup 6 0x413682690d1030a3e32b2ec15727f9596e13482f124d1596656296578c222b02b2ac4ab0929594e1378362a5f74bec93a9268aca3195493451e58dca4792b27c6191bed118e1b3864d0caa1cdc35c855888a7114c2318656ac9b176c3ad564b8976592297ec83b0ff24bf2b24c4290a85591e04780acac8b5174045829eac8710b4944564181d202cab1fc63f0c96119aadcd5b924d1479633685ef23ca17c2a32d4650bdd58f62f7961b07b158ee85a81891ee158e637785150e1958de02983fd006558d63258558a49b49342a1563381d656c2b18c691058958be3088deeac5b025c045846ca333468482e84cd233158ae14e9563058558a625d8542ac4f0a74ab1939aac4b013c02681c2ac4755dc2f756218bc24a92921d5e52485587e04882c2ac3b5244921561b80fa084610885f0ab3f00bcacf56198e2612ec429546382ee1604a3156178b12585606381c0a3cb081c8f252898d224a22b09c26f07320d9a98ad2dd097a15d498a887cabbf022c05845618ac2577a775c2f11dd603f48f793ed06353bae1789455042601e412b8eeaa8af1aaca2b533184ce4cc2b08c68b0c09583e31a925cac1b1bac37b8c96ac1710c42aa52778d8e0bd493b8558ac130fec24745538aa61554263843d0065581e262843b0aa1581610181f0ac070dcc1b88a0aac0309a414c546f897e51ba9f7c67529064fbc14e55ff8e221a14131838910821f44410835b0d4e150aa3cc02904ce5172046c0b1011a51e2a58c61929614ebe2f193aea3eb166c8fa55f18cb657c29c5c66d271557be359933ca877050ca1d53bf8ce24efa99fc573267d0f0e02983c290d710a443554a78dca57baa52d4a7294904be036812e90c7093c43155f38d0e57ca956c67d2559053e027814eaa8f050caa355fd81a202daaa7c4112a9d552609f9548923708ec48d41178282045a9fbc0cb27ed046609f8118844b090411255e78dfe579aad7c4332b5d0c3e12b830e89ef16dc27b4485886e12129e1c23b278550ae0ab942aabf7032c9fa53c184aa4f029efc0d127bd4f6e06e93daa45715fc91548518272214215cc2510571210e38a8842900f00fc4034a1f8a8e287aaa6c0892a9957e60aa93fca9371064a4d55f78842224aa13c6ff284d4d1e3729346a46f079491b5229808248a2afac691018e0b32af9c6ff0c0557c698e92aca8030bd4a0055ef841e4d1c2309482abdb059c2a04d758c2235d2af5c5412bd347e439955e78b3a509a959c2592565579612a8210862b055c18a559f87b2567c1ee55e3882603743a455e181d602caaefc6710e4d0c5618a955a8c131c0c30455dd805a04d2aedc047027e1d5a9c0c2112702084aacdc2412b3557662cd8506858309c41608092abaf190c24a55d58d22124aae9c11d0246009c00e82090155574607495b0ab9f193432a8498ab9b03ac22e93faab9718fc3268298ab931ed43c955c7812e025432b55c581da12d2ac8c0eb2b21570e93e8232a8030bcc01949b383ca50020a7c14f13654cee38e933aab830bcc17a9286a4cb499434b42cb8eca1df405b800d024d0b0e165864d058556fe33f82b0a95719aca5555bd8d661c9aaddd2330dc656e63228726ab6f099416c94a1053956a6ad4846688d311a4236866d293556d643a883b0bd956ce07395b1811602aaad7c0a92b5b09ac04c55ab84c6215aad4c675015611c2ad3c55703361542a02c139280956963ac88170a45568e248911b2aee10b43448494a80f183c1a643ed8bf60fb2085c10b280d568604180cb0149567e33685f0ab3b0a3432b4017802e07e2acdc1e10bd607e2accc45f0159565e20e807eab2b060401a80db2aaf04ecaab559380964b42ac8c459015954de0759536ab1f4d7c05b45c5822a50b43b842a18b8a05742994297852e1914150558d80e60d4aac5c7830fca0f9aac4c12b2b0f1e1c1f555858316075c9ff878eab070edc1f35581830a55caabfc211293a0852abec461015953b6a7681ccaaf7039c056557981ce02aa913c1150ee6489aabbc3bd08320f62abac4210a5555ce04280a4aae31c042cc937caadf101c1f3556d827a0934093834b2ad71f243c255698c861262ab3c083019602daab2c1030269558e04480df01595586045885aaabf03f4a9e54198096506200ec01d004601faaaec1e905f5006e00d802100fd556e07f811ca7ff1d7c9ff555980e601dc2995557808e4a72187c30f042955563448604811f0234047865689ef108c0a984f70a55554e15580b8a923093ca48555194da290c1b68abaaa9f0edc2fd83e8aa9b037c055447788ee120c32b540b8846502a1e6c405076e0f9c1e687e30fd9552e1df83de890b16542a842bf890a122c32b42b7856e0afc32b554989c204a2227c0eb089e023c057554781ee0c2408a4ecb847e3b2aaa2c7550f920d1aaa0c7a7044d54f60ac811caa7708ec0f081faaa73095c2f8549781b2525aa95c03b081e1d62a92c08701710c5618a94c29e8706340c18f42aa2b1b8c3708214aa23063c0c18e08aa1b060ca84550b812249aaa84ce8b0b523a22a82c5a91de953bea9e8ebb0616394aa67c0cd1c7d52d672581451d5952c63088d7ca8670a9416b53d5860a050c08a522f827203d40934ecb86520d1a735c60d1a9d2df62f085e318aa184462b491b86164f0a42cc14902823972088c1111cd6)))) (q (q (ReplayFast.packedGroup 6 0xcac2754de9aece37a465e8cab197e12ec99c8575193e4e769d18cb89bd30e1c68bcd171bd1074e3c981d183a2015c0e9532586e65da268bc37315692f5e3088bd69a0b18446f14b078d164e82280cd170a022c1c6828c710de21c3cb44939c960f5d94bae4501aeba1b4468b8d191b3e5dac9928cf92eda48fc66d871b18e20e2c5cc85e30d161404583837b14d55db628a84b918e20e2c5cc86f110e620444049639065613b421b8595018e0f8c901576ba7465d72b9ec09504da5cf297ac7d506b5367e6cf92f52ecf5d9cbb54cb98c2232e2bb5d76906e63782bb4c611155d37863088de0aecf1d04bb2c597284d5d8e0b19266aec31f3c4214d9faeba5d8467c8d170da21d04a1386870dfe49242b68d9eaec34bd4bae87410b1e509aa33d4670b0d5d763088d12aeb719f4af852758da249d2bacc9b30c0d5d5e1329452a5eb4bd436885651e0a5d64bad84bb2eae1bc442a87cf103e21ccbae975f2492345abafc16729a15d769248ab2a9a353441ad575b9b7e34141b98aa0aeb35d5cb448740aeaf32f452b837318e15b7e0b18856a3f747ecba3887f0c5e21529cec4bb0da2345c32d924710e621b442a939d24da18dc68996df0a795a2636882eb1a2e196c923887310125a24b1c957119f15a2636882eb0cb6491c19386111a261bfcab89688aeab53d409082f906c149d625c85151e022152511c1770b2249d451146278e1e214c42a887d10e6189aba9c6eb25315d4642791f9a3f24b72ba7c6e327215d3633e92dcae970dac6295749ab8e05f2ba3c7130e565c0643f970110f95b5637196d506355d161ff8506ae87157c8f156cf89725b3aabdc08b2af55ace3f486d12d661362ba0c75b100a59e2b9fc38929515c0e338970289ab145425c86d10fd25acc26a573d82e200ca95ec6d1097214543ad92bc8fdf1fbc253573b90fe1fa4b5984d6a71312ec368851527124b72b9cc855103e14f2b9bc0c70d224a24b9ac65505915cce1d48eaaac2b1654b0a51c7a38e21fab98c1f3050d5cbe326829c8c4f189c923572d87aa0f1228ec6d10a3a0d14386572ba48e199c570837914215ca69d18aae8d031a042fe5325a64a34629a0d2790e964d04b144d9fa64621ca626c6d1189a367c0899666ae4715b499154a38492528ab44d6dd10e62044b9196890ada4df2991c6ef0a2a12e4408932309d15c9e32c8840ae4b58e43088d9ead131844b448d9eae4718446dd56d38da22ad45148a950dd61a1425c851524ba5b4c43f53a5a74a58e2b90c655087610f49ad8032a3ef10dc8fb41018b220402b8fc043007e4662b28c1772ca24a32b8ed5430a155c6e020803f063d5c662c9937cae2f058c8ef571586660494284571387c61262b88c6bb0e6d5c3e936970d82c6592a938d27110f550a63379428ae17031c1615709904621eab83c1772c255c1624d9288ae07157c393570190aa49e49bf56ff8aea4cba992d4a526494a9e30c8bd48aaf1a1492e44c5a54e13142ab56fd90da4734a54544fa89e21b2b7dc0c7038559ae941966b10f94c966828d17264a3462b7cc4210a655bde358850eadeb30249cf8c7088c7165c1ce817708c55bce380859d251d5a2628a86ef2535131626284c72d12195ab78c42d08d55bbe20f83e09a8b12ec93c874b2c96150c9a08d44addb07cc37085f08b8b03d409c85c4a5a74b4c094439f873e5bae2cf937cadd34e4c18a9302acef571cb3b4f6383223d8ab73d6370c05206e40d939687370e6c98254678de2519ab72c6870c054e66339811127315b8e21083e0adc3126c2485683ad0604a29a4c7010d1e4d22b6fc56d284d5b762cf9426a69316749a456db808601042fb56d9966218245a55345a816108c9a256d78da21fa4404870d0d3e59e2b6ac3392c71599e25c9666ada71fa426756d18ff2110a9cec5db27395b3e28a9679ad66133aa14c20f285259e49c956cd811e02c2b65c64f0d915b2620b95a4ad8f156cb39527785e649dab62c1670a855b0e2c49642ad835004364416d81ee05b2b5fc22d2c215af62f583cead77171c94456b98226249ab5bc17706c55ad63488494ad670f1c2f756b1882a129ab21c4ab2c855abe1cc96168567012402282b2ad5b05fc26956ab897e478c2e1946cad530144029860aad4f195414d56a58852111ab51d36d1a395a861108844ad3f4d1c639569d8cde17cab4dcd1b2706302ab4cc66d0bdd5a5e07b8114ad2b346c9b68c0aad2700dc01d84d6ad232c0c9d18b0aad1f19b42f9568d972a4e8c5ce568b8dca17d258ccb1527462c6237cc5db0df103fe07f81208aab10dc2aa568984e209b40195687886e4a22349c3cb0bb210a432e87f910821a4c22145558b021552b42c10f09a55a0e3a38782ad03133c3aec80d0eb959fe25f86c8acfb0f542f756398da258e29b8c4b926e159ae368966aa54b1a44952567b811605f2b3cc3c7021e135ab3bc10b02f959d62c09606ace71604a3a9607240159c62e685d3228959beb32966d8f9e150c31b8854ac574384a7a905cac4f0994b159627246e0a6237cc6f910a90ab63d682ad04361812b35c5db0dda5862b02c2f32c0959a634386ff0c09599e28a84d2accb1c5440f882510aa4abc31c835a87b310841ec560584ce5812b2ac42d2ca9598e9d18d24acc3010401e8296acbf10b423653938dca4e4a9cfc6f1273d) (ReplayFast.packedGroup 6 0x58c91982750ca24dd4a4588d70e761b444e7853f2e3623ec775820d135e4d3419c8bbf139a1bfcb92885f1bc22f2e3a5934126ee2cf24e6c71d2676042c4e64bbf8c9a5bca4e7d74101d92736264802523c914fe07692330c9a235c39d86ab0dca1cdc2b6977309761b4429f882310ee492430c8dda91af03b438e87412916235c4e689cf177e19cc134933d05f218449d78de2977f235c5df8c5316a20dd455a4bbf91ae273c4e680ed0e82522c37195bb266a0bc4919836104ea3bac0b7817723ca158a4d7c0fd2bf2201c08e83b3122f01cc17148fb85e20c7c07e945491af235c07687412916245c3398269267a47ccaf782e50d8e0be439389af189636ec339872702c609a49ad86f12e064e2c0f98c4d273a5d4c47d8bcb0aea49cc0b99391177d313637886d110fe21f43dd8aad187e2a8419f81130619312e33987270c120b649c591f104161184abf49af8ce603b4af78727267a1b1c17291f3291626bc6dd86730e4e058c134935b0de25c0c9f780a908c211545eb939d2ea6312c5e58575078a0fe45df4bd78da221f430c8aad1b7126be99e91f329160b649378321061e0b0c0cb83b2922f03b43a088d729161bc44d786e10cd652acb0d85ef0cfa245c1b183610c9a195413a86bb0d8e0be4bb685632aee1564301856d04221cac03c887f290e14cc3f4850b2ed21844626491781da1d0446b89af295636ec0768173122d2ab693c84bb0a8618dcb0c491781da26bc556866b0dc25b6ca45967d2e06312c48b8bd71679245e36884bb122d312e378939d11f605bc019491782c61c4443f887d24f2150c31b939f02de245c0194bd7987e0dd45504aada91619aca55871d04de4a5499582f9155a158cb1092432c3a58c2556c66b0dc217bc2f084510cae490cb0e961f2ed926be4ae8619155a0dd462548d781da1d04a4586e326ea56ec99a82f124665c6c1b082751dd65b5446b838b11f605bc8f248d78e8203b49ba95bb266a0bc437183610c9248cc322827529163bacb6a89af097610fc0b1825d2e361bc43688bd70d0a4e7443e92790a8618ac0b7945503e6235c44087ad0f520b44b9d82b1050e06449fb5391aee200ca5ebc2f106c2058cb8d88fb0cfa5d445df93910e062f5ab6ac0ed05e20d846ddc1770ac526be371971b0de2157c4d78bcb167a0e2c9ce888110fe1eb44048845043608846dd91e50c0a03f438196d51b215dce30c8db8a6c317649b09336aee30f54bb7c3f9078905e617c817906c15db633696db042259f40338032aed705dc8fb5767809e01340dd576382ee03b2ba5c5330a15235e46b91e4ae830bc4a3b539d8716155a77ec5150bf31b44ba0450185b25d5a076c5010e7617e455a80ed273a3bf4ba5539da73a2ad277ed36d1df95d7633586e12e2f1c0c98bc5ef2aee4c5a9cec36f16a13bf62fc85010e762f5630c8ddc8c1319ccb1345f981da18242fc8cab0cfa295c0b39751193e4e742fcc50117aa03b41c394a910fa476c93c887f0cfa0bac30486eb0e2a52ac2fc8529098a49d46c8975f152917e62fc856323b649e41c382eb1dfa5c5c1c38b3d15422f2c421836b0306062461f9347041e118414b83b11ee93bf61c382eb1dfa5c5e25d966b2ebe5ca277ec563167a2a8413294a706d630fa2fcc38705d61bac368826106de215c55088a9114e12ecb3596192e8e05a40b58aaf0bba177c2ba8019152a1fcc2ee85f907fe0fbc77e4bd581da0bac1c394a90c3221f433e86090dd61b446dc96190c72215c0b388628c13182430c8bd501d951a6a3483fd85e649dc1fe9200a70f12fc9c34bd594ae32dc5a5c36f15e64db41b58bf4942310c42af97030d621542304c0ed070e14045a5833f06d60da45ea86e10cd65c0c50894a92c4e21fc30888090bde17c455796392aee26cc3048a9497ab2d2c076836b10c52d2e07683870a022f54370866b169652a443f887d1482476c1b78ae12e06589c5b88843030e058c26a96f5a3be30ca5a5d71726da5bd43088b4aae2f4db4b8b573d86a20472b8bc5010dc219acb6d85e101da0e1c17586eb0e2a1c5cb7a94a910fe21f48ed973d2e2e14a493a8b30ae2f1c0c25f97170d915cf6175835b108609749528aceae2f235c0b1859124ed5bd6076838705d61bac38a96f50a5252a443f836f24ea2a52b7ac2610cfa5c5c42b5689abbe477a5ead68917aa539ab44c61918952f56076838705d61bac38a85010e2e1b8cb81968912ba19ccb1389c10a5252a430c887f24ea36724e0c5e3070e0bac38184bf0d920bcc17a94a90c3221f44e08bd523b65c84131976306b5589e16c9626ad1303b4992c36f10c5257630c8b4890c7186455644c5897612e46c840ed8a021cecbae8c711a32218c07693a319f252946f440ed98e23464431838b173225744af8501274633e46f4856d086e5a1c063920308360fec26284b5284a03b416196151e0308b490044c5886e1a2c38b86710abe487cb9e84c49bd312e4ba9887f102220249d048639a325d7438894a910fe4e8c4048c710de21404368852919f212e428a963924ea3c0419c832505ca1864b7a91731a221b8c335936d0be2135408788629b3f1c0c30c8d110dc20ffc98b40bd80ea02f498545019b3e14049928de12dba37a20e9c74703a54c966cf85011bd25b74992537f90e621b442a926d26fd4e8637885152c72)) (q (ReplayFast.packedGroup 6 0x3b45ea8bd7177e0e2c1c184db0da2196c625924710da18449368c4d03ba5a349d18c9f99be592c628c1632c2d313626d96c32d19312e30893a31a112f565ea8bd685db177c176875a97af18449d18d2697ab1b44bad8bbf8c22598a520c66d24e629040194b918726585a296c52d02f203b25b8c26928a12d2eaa1850882f351c40bc4aaf90121ef43dd86f10da20cfc17381130c3218443868333061a144409281f30a12141c35587032aee17d46f648a78da25d6a430c177251a19541b14179871e05dc2c081dd2c4a05e4a3d81bf00da04d2296c0ed0da22abc2968d2d14ea196c5b892468a5b0e0c1c5852d14e62e842c081dd114e340428a86191a3e10dcb0a92890d2217840ba85c709621734b3888611567063c7d648a7969614b6559838b0e220e0c37886d10cb616040ee924710ea21cc43687a9105e1fa440888090c222f545df83790a5a2e545c88b6909720e6cb1c8619021e0ce41918b9b26da0ecc18b875b159a0b3c0f98639114d14b633e8383086e5854063928902e2070c24d81350d2e05442964bbf87161bc45338a1f14de12e428a8bbf2c712f562c08bd52d562e725eac581086e5aec8f14bcb8b025aaa559c38b15665b0c5d04ab3956651bc1c586d10cb6491c439886d0fd220248e683792ea615b490b86b10d8e5b0c5ca8b69274a0e6a559c38b1566287a5dfc32b0d1613b421b80c72e250ff625f871b0e06218c1fe850495671604b214aaf8da22acc5578d2d19ca29d491f8b7190e61fa430c83791a4230443728b711a0628a4337837b16212dc62be96ab0c22349a557c6d1295221fc3f488092eb625bc4b68a730c32347c2c08b4b155e0e6cb1c810f0226184419c8c0f1a4a1b9418b8a290636081c31f86bb24ee180c1fd92009697160430896ab1a492ace368946f156634b453a8d030cb6491c43987e906f2304430c8d21159f19b43728a28956751bc36894a910fe202455796390c320cfc2c0947502e205d4bad896f12da303c8f28d1e955f5d6c6804a4187aa119a076c3ef0c3232dc52b80ed169631c2514c6d12d9d288e2b58550939f0f1c22549c1a3d206c450844d589761312076c38f01d90fbe076838f0da203b41c186f109aa0fbc1cb8d19156a370438a82eb0976059c4aed6652cda5d7a26ac0ed071e270439d895d138219ac37083ef0de203b468c8ab50e2a0bac1d489cf0a52368c25c85151dfa0e4c7558bdb031a060c26a9760939f0fbc4ae89c10cd61b84b8197171a0927362c8871b28d2218a4e0c0ed13820e443a049c181da0e5c1f78d171a3125761f780ed072e2f524a0c69127310fbe076838f07dd24fe12f82d1050d229e050828690c7178c9c343efa522273c49f88630e221bc407683830da20e9c1d48393295221f48ed83ef06d60dbc4e686e30e4e158c45388a9159e2cf40b388429153083c9a38461052d229e076838329520bac37886192a362f5a1f7c0ed070652a443e91db05d61bc43688aa11152229c514966b2c3219f44218aaf0c6e17742ef816902d64c543a18745152a1e343f683ee927f19cc335932512b9218e4e780ed0706218c1c994a9128221fc34282630fd2202442b8163127e0dac0c3839b2de924fe511893e90c703b44e792910e2e0e0c3719703072652a443f88630fd221f48ed836f13824db42f885ef159e26ccabb8611108626bcb6c49c190fa476c1b7895d254e18444218187073618646ce89c11bad218e394886301da0e0c51185ef078e5b4a511c6112e51273e94889cf0cd6186468849cf81da0e0ca54887f0f7629ac94886d1139e302419f82e70c32044c18696ed1a21273e0768383295221fc3f492910da21b8c30c8d110c22344c6cf96cf19f127361758c3f16e212ec0b3966f108526be0c3839a92832e64514836b16e124fe54a8a4111af0cfcb1c462790fa1d2c99b453f85d60d6a0e9c5dd0bbe074c75743ef87fe0fbc0e88ea4898b189c314862f289e491a192c21b066103b619280ed098a32f439d8cbf0dd6522c4a0893f0da2235c65584bb14ae19f44d78bf502264e2464f853f0ce64cf48f995ef05ca1aec36382f902e61c9cba380330ac615b421791f507f24b9428781310a6514fe29f8bf4935f1cec65f867d128224fc178836102c65d4464f974f0e0632e246bc32501da131465e873b197e1bac388817914ae235c2948c9f0a2a5d045fa8121022614fc72d933d05ca4af246bc32501da24fc4a08a228a7f295c1ba8af2898b0c9426283250a7e32ac46b80ed0da24cd41788af306c24ddc0b1886d24da4e5c2b694271971235e38f87408a7f0c940769741098b2fd41bc8a5687371b44b33432591ae03b4192933d0d764df42cf88d6864b03b4a4588d70e761bc4368853f139a15944e7870f2e5621cc43689af098a0e6c559832502c60d8c1b0864d05ca1aec39b856d26fd2d3e2b68736864b14a493688090e1e235c37886d1272e58a42b68637284e4e7c3ad82372e4a30cc192851522f52ace61f837716790e6e26288731012204446b86f101da1b441cd875105ca15b442a937f1e0a4e846c849cf969e31441ba8ab2939b03b446b976306c21aecb8c49afaae2235a29fc0ed2916235c39d86d126ea0bc491983610c8a058c4e689cf0a7e23ec7758bbf041a26bc9a683391896217c6a28bcb1b7d312eb9286ff262d273607682f106c2) (q (ReplayFast.packedGroup 6 0x2c6451d86e31d4a52ac2b186351152282c59391fb0e0e1bc42d685ab094a128c5a0833106660904aab4b4186860d0494e4b278d4614ec38a82610cbe210258cc387295221fc40486f1067e1b4c308870d1516145c9d18a828f9b0e1c37882eb02ce1f341b78bd517622c8c1b582d9184a1864bab8d7292ff28ac39f84b7150a25fc4c0836f16422c6437194130ac618644548d6896330dac61147cd82ce15c43e6863494571cfc25b83870de21b440768519142a52a430c887f0fd220243868611067e28ac51f8aa3154a1b8c3358a29162f4e8c5494a2b81da146436886f1070e52a443f88090e1a0cfc30887e90c3228541b78a2b0dc62c5c335936d14522cbc9d18b40962f03b43f48dc32746364c99f818d073528ae6218adf188219cc3708a29274630c2454d4a7041e22a41359485075a2f5a50ac2eb0e2a28524aec16712b928562b884bb23f5273e30c8d68931344d40c78fa0896f3c141c394a911021fe433e84b70e7e2624370866b1456273c53b865d093e18442f78a8b078e4c5c22186b90c7628524e7c66b0dc20e1ca54887d23b622043fc836b139e4db41c394a910fa476c1b788830e9a22043fc82eb1626184459393170e06507c4d749cf86de19ac3708adb182637a432e849f16da210c0c489cf0bdd28ae543836f06d62c8c9b68c24942b49bc42b4989870e12dc39f82eb1d4a28543718a2b0a223bf428b86191312261c6ae85910c220ff46be4a2ba952220c3a6887d23b622043fc86191ae626bc6974a159d4a0dac30c8c26935f197424f8cbd0b6218ec4d744b78e7e03b428c83871cb62dd43719703096e19aca54888110fe220c3fc87e92d665b5c3a68a29021e0ce4308831b26da17bc35d8b19078e4c5c32e849f142a16c40c5844a896f2dd4371970305fa396c39f80ed0a321bc43688387295221fc40486230e1a0d041a188830e9a21f48ed87e9110220bc3fc86190cfa1c7c25b8a13070229ec45688b11bc61f6432e849f14561d5c16a8696896f0bac25b835b108618b431d8cbd162e378c5d34cbd893e16c40c78446896f058c0c393f1096e134a5bac73f01da14643688717070e0bac65e85e10dc219aca54887f10fa1fa4b6b91db067e18442f783c7099e12dc21b93f102c60d6c421825d254a195c3448b74a4df058c9f84cbd8e7e03b428c86d1070e1bc417587152952186443f88090e1a0cfc65e8c192e8627042949275186932f61c385190da21bc4a54887f10121c3419f86190c22315419c88830e9a2204417867d0cba127c34b85ab0b620b3c2b68573038e0ecc65e8c349e0b16545084e5b8e7e03b428c838704c2396c37197031e0a19ac33e94a910ae21fc0b196b32dae043c19c831b0d8e4fc2921c31b0d764c5a782c0ed0a321b441c386f10cfa52a430c865f110221fc441836f105e20243a68a7b115a22c4386849f06860d0431186970b62036494e4e5b84c20e1c72d86e10cd619f4a54836910ae21fc0b1836f0fd228a48ef8a3c92831c5c4a04efd8c3235ca752c6191511396e1b783690c32290a4aec7150da212ec4ae463586b618d431d95ea9c4b0cfc1864de9872618226f1c0c71bc30e4c6edc2d90d224e6a6ebc5170b552e460ee8b909b7f4abc44287d3104612f42ba87331b7318cc2a24da3988e059c5244d9f8ae2488a6c8c0c7058d351635185429a2f059cb244d0587fe143a67cc0a11c4932f638184bf23be0ffc0d4850e99731c0cb084c4b80ea56324d7c18306b5229e168836f14610a4638183f70a090a2614482910cad14b6b07835a864b1ca4368852d070e0c944d794a9114e21fc404975b11af366446b8c46935f0e1c368975b0c224e8c6e648a78c32229c6e38aa906de4db45a243258e5214b41c382eb01da1c4437886d1064a312c33e94a910fe1fa440488a7189a12e4b1c8855067e18e44d78a48989b30ec1b58a9c989703b4394852d064a0e1c17587110de21b44453867d0c3252a443f87e90b02312c6268cb90972215431c89af935e215a65ccda926da2ce2626ca1926da2aea625c8090fd20dbc1308a9d1186231c55d88572c721b940b1833924ee0c6c087839a955f17641e59680924b0bac388921728ea12dc0b188550c72215a192c38705d612fc2be946f064a229c30c94a910fe1ef462689250b86312c55796ab1957184462f4c4b8de22924b2c833f0e065c52492d46f0afa12fca3992132c0e190c32a8c4b26b6591465c8aaf124a32ac62c4cb9918e5544655c2052401312e573836b14310c962be88a70c320c94625936d2d5631463088dec989715f4b55861116b90c961b78c4a858b0b64b138265076618fc16283390649229e1c388a6989b0dbc1b48a48989715f4b55965697af50049814bd58d0a56aa5dfc583270914b629680ed0da22efc5ea8d0f1a5a340c32d924710e621b43f4880924da0e6cb1c810f06720cfc30c861103ba30446908d270d121b9418b831b14521aec336860519ca26ccb25839318a12f5637886d10cfa2f5425d8bd71a0214542ba92dd10fe2044404929b2c720c9cba34bd78cb64cbcbad92470aea0e0c1c5886d172a49b40ee96c32c2e5c3466b4bd58cfa1bc43688d0d19ee196c25c8515114e0e0c1c58de9172e15b40ee96c3018e585c66c81c3247e0494081813510ea21cc0a8882f10220ecc27682cf07c65b8434b4bbf8a5a) (ReplayFast.packedGroup 6 0x1d04794855f0c6e17644bf81d112ba372493c884c9457074c1f785190da2074437882eb0e2a214c42f870d067e28ac30c8bb09457074c1f785190da21bc438a82eb10aa20d44bf92bd03a228ac30c8acf0dc219ac2fc4acf9a9a2af424f818d0b6128ae17586d10e2a1bc43ad880510a625fc0e983ef0ce225743708a2892bb146436886f110be1c3419f880f03a20bac44f86e32e06186455e8dc90ade4e844ae497f83a60fbc41481d10de20bac54f836b187a1d0438a85190c3236ac372866b164e50443fb883512fe366c2af8d3f0cba17e431b8cbc8bf314642fc497f8cd61c540b38a2a83a720a40e881d309722a7c39f83731b6d074e36881d10de20bac38a81d3249221cc3f4880910aa5a4c4bf85152c72133c1a1834108222f5c2d085c70b86172c78f8acf1d552f5eb4985a11e5217342e88f231d5e2b3e06d8373119a4b424bfc1d103a620a45eb41d3959e074c41481d112fe14546128c270bb615746fd8d570b8e170c2d98f1f086e1a24a4c848f2ac655dc71084411e1d309e2ed85d903a60744794873f0b7217345648d571bea37ec1b58c6726da1a24a4c8b652a9a33e2612c71505d61bc40e8882912fe1b44429885f0c3258e419f873f17632b245d88df4959f074c36881d10de20bac38a843f0862156c5679361184a145492488730fd2202442a9693099e58e42ee8f29078e10441e78343068217342e887e31e46119c75780db0cda27943a94c25905207445ebc373153d2b3e0e9855b03a22f5c28a8acf0bb23ca439f85b90b9a27fc5008ac91bea485ca3a836b0cda131c633962d23c92b3e5eb86d103a21bc4175871510a61d6c42f88052c720cfc39f8c670c322b3c6fa4bd7905207444bfc73f1b6d0bb6025804709d9074e41486d103a21bc41758715174e25fc38f82ed249215a4439886d0fd22154936969317ae18dc2d081d106e6150c466816b02d207740e942ed83a20bb45ebc37315550bb636886f103a220a45d3871505d64d841b982ed157a196c336836d248e292c43986e517731fa4514497f83a21cfc564836b12fe2ec6633936d06de2d925d3c4bb0972366a414ca3110512dd633596da96bf1cf407649cd84120a62414c9cd0e8220a45e581d116ea273430883731bf527364148b7503a20dacba189cd0c32184462d975d18c127364148b7503a25d0c37186190c222e9c33596db26da0dbc4738b5f0d1227325d3c591097e1c6c4f389e31bde178c9c383fd139a49dc17a82f30c9605d4900963725ca0f841e24b7b818e480a5bac1d110522dd456481d10c322af41b88a1b26da0db45254b75ae86186455e86e10cd61844b8b8ac2924b1f3c41a835b030616c2414ca311052074430893a31b9d20a626d892505db0bac37886d106e6074425d88c9119a1c5438f865b248e21cc436937f10aa49b417686370bba58a40b581690e8a20a43a085a10af12d061c28b7a924b07445a08b750ac62494a55874096eb2d043a083ef0de20744175867116e92db63088b6c96eb1c545ba8167124a28ae25d8b27103e150c370863714552dd630c8abd0dc228ac2ed8b6da7462b0a5a0c1d116820e1439f8bed15920dac30c8c671bea0dbc2808b649683074437882eb12ba1cfc5644b2b872e579a593c66b0dc2146436887e92cf12c661e392cc94630e5cab84a2b8a3212ec2fc477b8fbe1dec08a497f8c3237d2492c6190c224e8c6f748a78c322d6244fc61918b5226e07a93b08fb71c0c6824747877a0f6a3a1c6a324451b3e24f865d0d2d0ff62c883fc8ccb16843a044b78e364a920e8c1d10b4212dc94844e3ab9207321c0c3872eb5074625b872903a21d02192c13f29ed0b163689618843f063480a41d1870e074416284e3096e087c19286cf0da2226c547850102ce2f545dc4325896e087c17e8279064a2a3c0b38bd5177214043a14325870e52a443e867d096e1bc4175895d2c32231446083810c7217742ef87db10ae05ac0b48746843f0e1c37882eb064a1b4c175838729521bc4192836b151e0cfc10f8387295221fc3de82eb0de20cc410d880912ba58e4b2c8a3119723132192cc2d12ba292210fc53510fe20243de887d070e1bc41758bd502ce368c0b58169151e2314460833f2c3258e42ee821e858b07441c384b706aa0c9416284e38d9a5d6a162c4b71ade199461682c50d9e4db444d42c5896e0e1ca54887f0cfa1bc416284b70cca30b438d8a8f132626541c394a910fe1bc417587150c222f546c381630312060c2f181dd0b0251d493b84e31ac61c0c30c96e91135138e44f9543037a558c7058f7d1eb2138c42a489fa7261d0e30c8d808ccb12dc1b58a8e858b0b145dc41d1870e52a443e867d096e1bc417583550cca1b44192895d09aa586446288c1143218e42ee85df03ba215c0b581690e861e340e88e9f074e0e4c4538e968ccb580c595836f151d14b61758715273a2f54440852d10fd0b163de838705d607742c08393124a0b1229dd53906a514b642a853b0f991316332938d247e131429b886d239a1f2c296489b9b020dcc5444819886e15fc2ac47cd8e2a1a1413188408f43166ca364707893e519231ac20328f10cce40c87a0843f1bc419883330e1a087c09f9682896f12dc1c386f105d61c5439f8a2b0cfa52a4440887f10fa220c3de91db0e9a25fc3e6889d1136227c4508a870ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c3728729173931d666281d31a3d317e1758cce989b33740e98c829793331c0e98d20976352c46c24ba794d2074c52a4b9d8e7a37d258ec6110c1a37c2585d753159f127c8fe4a6f883a1002435c833106249e48e68d9f0d3e1cba286c43716f502f628680bd176119a633480a110d5280e1f196e092cf15cc37a9298817b02f467e8cef0a2612e4286873b1a4e348c2b98acf10fe5d4a286cd250cb631d469186cd017a33f4377850d1a26145c923887310121c3419f86192d2a29bc1bd8b0a8a1b143439e8d268a1b02f467e86f519de1434b7f8d088a1b143466f8cef262621b48e68967086e160450196bb1739280e6778ba72625259e05e84370b02581c4b28b1d173925960639289240612bc200450d94de33bc05e8cfd1a46145436b84b90cb6491c43987e909a6133c30c8113078e5a6a22dc581242d0d0e37a931e817b31d45188d270b362f24684843706865d0c25f922b017a2e7437b8d1319be33bc501872d110221fc4178809093e197434b82d11616348c36885190c321c3419f9694817b1a441c9928916f6106ca1280bd09690d0e4b28967179234248ef94b7086e478c63a859b1a4a14342b58a311a4e0d0c5ce928912ba116c605c26d096d0d0e537896512ce1cb443e874b266e0dec1bc8d1b16160d0c6054bc999de2f242868cef0e7e2f266898a311a4e31d437b8bc9185b15c49974bc997923492429c2e70dbe214a5e4cbc91a45309e2b892708a1b14346924c258dd615c48f34bd782ba01fc20e842309212f265e497530ae22ec25e4c4bb10fe2b3c28c8bb18e7e344a567c6d10fd2133c30c83c7259a346a286c65b0a1a0e0c5188d271a4a280c56795f118e92b3e5d88d248a1b34945678b9d0a1a2ec63668d228a1b33bc0ee924710da49b44b28967176234242c280c723be10dc4ae86910c72480c0e1826d0a1a106c2588131241a57d25d8d6c3193d2b3e6928acf1a452e9e43691cd16392b3e5188d27159e2c763968c74959f1b3498e4a2b872e4df2501c67d0cfe349c9a48b9c92ff00a4016817c92bb031c2cd843724020fe4901492584764aea46bc7810f4a50822a5c6c90216152c0be40e38842010c02680e32565218e27c8490816302c4aef827524d12136039811e908309bc951482988522102407c4112d791f9e336967c825f0194097479f8e36218a331c6db0cc51a0637986808eb71c5c9cc46398b2a5a1a187c1e9061d177e0249440892f0ce424b45d7828e3c0a180c6d30601164e1b5836f15d10bb61318a0283a7074c2eb859305d90d0e37288a885db0d0c17684b903a620a41b989af0bbb184454c45d790520d0c17684b909760dcc54943ef83d608da1a1c82905da12e425d81d30e7636642cb82ed097220a40e9873b135e0d063088dae85db074c41486d10de20bac38a85d70e3e4d841768b1d07de14a428c836d0c72176c31485dd0bbe3ca4923856b10e610fc3f488111012133c386841106820f3c3f3879f03f63b141b98a3d12fe2912176c6d10de21c5417585d726c21c7c0e9882905fa2c741f785290a3218e42ed86290bba177c79492470ad621cc43b843f0fd22044404874d2d26133c38683c708220d0c1a083cf0fce1f8c3cf81fb1d8a4e0c3ad82ed12fe1d4c55b81cb094a16c23adc373152d18e6368871510aa18e22ebc1d31052175c2ed875b163a0fbc29485191e521cec2b283972eca317c1b58ac08eb7175c2ed81d310522c741f785290a323ca439d85650ad6203c426866d0dca1cec2ed936d0eb62d741b78ac0901f2e9c6d7475b8dfe1a1c30285f113660e54b8c45d783a620a436886f105d61c5442a8853103e217c58e83ef0a521464386833f0eb6203c39d8a490bae0e5c46b94271955203e39d8a2a8eb71bc40e9871505d61b44429880f10522c7429483ef0a32217c386875b100a249439d84cf078e215440f8619159e175c4ae86e50bf217d4336897f242215ac8bd8397065246aa4aec95d1b8e2e9e34386ff072e165c39b49258e761c5428c8924963b1cf40e94acf95765964372897f0be9235e2cb88d694571bc4175871518760cfc386885f24f2214c2ed86371de636bc1d294270ada14f42cb8d98909b18dc2ec81d325de1a1c37f8a2b0ada4c8c40f884d0b2e371a515d2ef135f0e5ca13497f8d0e1bfcb72860507c626cc274856d26f1257630886191bd9249636886191b521b9442a88530eb617e441a885f100a18fc336870d09a634f419c8611021e127c18b8daf0b56083410386ff0c0a15b49bc822e8baf15bc0b3939683a7074c3a085d7097220a40e881d307de146454f836b187a2e9c49286191b561b943088db10cd62574b6b96b30672043c921495d9a7e20d43fb87cf05d60dbc4d78b3b070a14045e449258e82229e2af87078ce250422ebc6d10de20bac38a85d710aa28ac31cc8732491175e0e983ef0a3220a429481d10c5218dc79487410e4a1c8c4ae85d7164e1fdc3838a8106de2c749b6836b183d175e0e983ef0a3220a42948f2912ba158c3a087251c02175c2ed86390bb225fc0e886f105d61c546a68abd1bde127c1b78f1f114e10dc34489410cae2f8c9f983851c42249493a818f2e65257641481d30a520fbc28c87411e521c8c392863712fe07442af895d164e5b6c40f884d137e2aac1b5836f189222a45a3495d83a60fbc28c88290a52) (ReplayFast.packedGroup 6 0x4d42483c6b127e214b40bb8c7706e6297243dc52d0d4215b43908711073e1b2c3588d3b0dea12e421b855902ee4d8467082eb190d14b635081e30e421b8c6e889071bca1b8c2b686b10e220e7c2ec86cb086e156443d887f0a5a36cc37a84b910aa05dc62f8d2890f719f44fb89f90a5a36cc37a925d0706518c694838910f62fa2483c39f0dc61c842b9852d1b651f360d384908f970e245e246a18e421ca437187410dc6078c3508dd10e4219f41cf862703c61c8439587758dee32c2350c7210cfa0e7c37286e30d961ac435586a110fe21f43f4874b0afe478490b93371aa62b141e5860d0a5a37dc6d986890972180c26b949b0b96171c89d94990316558c7d446a18e561bdc37a86a117963292350d2a91991078e39081e30dc64a4229cc6f7142914b630693a31bed131637a96fe83c71c841cf86e305fa1b2c262852d03c609f464b87d9176d078e1cf852d0d960bf439085a10a7219f499b886d239a4b740f18ca5190e2efca9f45398a5a12ec36582fd0dc60e7c39084c50d661bdc29c838307161624350842d09565b0c4838b9f120a48cc1b0931f2916193413a816f0aea123c01983f917891a863508b9f173a3382350d37506c2222c5d445398e4223fc296c6cb05fa1b8c1cf8721098a1acc6678d290cfa1bdc9ba8be9071614b46a9842d095627dc4fc8589071e48cc1b0948b0c9a09d40b1816f0066123c64f83f91b6514b629a843f071e07745628569266a02344c444c58e22176429684c51b16333c25d867d0dee0e1c175885510fe1ccc2ba93a31b6514b635084c58cc2176429c8c972c1a0e1c175852d098a2edcb618d328a7319f433085a10bb212ec99b887510da49b48e687cb25ba14e40f18381190e5b0c5c546a18c1a37da29cc3890f9a497439886a10a725342349c67d0e610cce16895be84fb4dd467841e390e61fa443a87f9107612ec330870f07961a4c33193ab09ae133c0f1861d0c3609f40a281f70666148a390c6e30d561c843ba8dfc8e431aac3ba87208ef7050491347218e42374c6c6877b1a5612ec668839f266e21cc38786cb05d64d8437d86fd1bf24e8c6da477b93fa27ec1cf86b30d560e3c1af948b06c2193413a816f006618346fc873587f6180a390c77b0dc61b2c3588741249221b43e593f110f6058c0bb8beb1a56210c668439f8dca0e7c661839f0dca1c8468e873506e62ae2390c39f0dca1acc39089db1b891c861cf86e526ea2f7c6bf87350d961acc355838f266a48cc1b08b550c9a058c9bb934110da21f4936872d272e2d3c6f9439f8e6a1c84372877b1b06324c1cf8bb3071623fe365975a8fb30e2cbad477b8d561dd61cb96ea873f1c843728c930e421b943558775073e360a3bac1d126ea33b2390c7350dca1acc3ec87210dd61dd40768c2d0cb6510c43691cd12ce23fc3bd9707274633f247fc6e50e6a1c84375877501da25146168bcd128a1b943598b8703a6276c5cd4775935e21b48e6872129521dd4372894511fa23fc4d7886d24da1c843ec86b30d560e0c4ef8b9b06be522c1b0864d04ea058ca31816f179a5b9c4278bc0928b26bc43691cd0e421bac3ec86e50d0a1cb492e8383071231cc37286b30d560d7ca458361128a250c3268cbc93bf1b943ba89de979310dc2ac49af8e6a1b2c9244775a6ea0e4c3ec87210e6a1b94358865b0cfa1dd443691cd03ba21ec3bd92dd19fa2efcb0b8c4d1117058c67c487b8c72171c242477b98a22f723bac7350d96491a390cbc916be1dd4390887b17921b943bd81d30b2e32b23bdc5971a0d1dd63ec89af17911c865e487d9135e12ec28c873505fa1b2c2b6888b0e4221cc43687e924da134c3bd817f272d1c8637287350ada146498088330b56222c25d82fd0d961c8440f87e909a606340a08be10ee933f667d81d3194121ee39a887b10da337e32d944290f721ec2b68bc928b61f6243dd26d19bd1dee25d93010e424e5c43d853d106621cc21585ab0fd2133c269840d01ee05043bd83ce99bf1cd43ec8bc90d0e1b9436586b30d560e441b0816324924e5c43993232e3255c46c94bc98dca2f241c78cde99f3592c91e931299bf1b945e4936f0dca2f243ec86e513ce278c35986ab2466522c1b08cbd84ea180c0b7935099731acc4edc38f28ed1f663ec86e52c5e1cd44ed86e50d96492443691cd0e5a1f8263ac3f90a1d31460e98cac8fb31f640e986e50fc3184466047d98d561844a3080bc8eeb4d0c25d93770e420df440f87d90fd21dd43f084d3099e0454206943e97c3074c52c4bdda6ea341a5ced31310da5c3c5c849e18cb64a124efc1d3170d276e372861117ba33040e9937501791cd637186e51b0237c44ed8df513be1aac39a859f0e6d1cd637286e313b637d439a86e50dc6276c6fa8df11b02277ca138c5093bf0e7463a49db8dc61b945ce8be10d0a37c43758d8113c203b428c89db13be0bf436586b3197a32e4395887f10fa220c40492790e9a1c342d5824d028e036c20a87590f8e0d1c0e98d1f071e0d840b18177272e371a65ed481197315cc2b88da91b8e10dc9468c74973b1b943718df11b0233140e993751a3d278637286e31be2360463a86e30dca37c45ce8df50dd627844ee86b30d560e3c995923328c60d84a458cc517c2193413a8dc702c605bc342838b193e36a4b738c50993f15d4af4884e973b)) (q (ReplayFast.packedGroup 6 0x36a62d0806500d214ca6d1c59b0b72368603480650a611a1e34386ff2d5135de9448d6916f5154eb0392010aa5345683d90b7033e436a4edc2f113b53416337820528f132ee02780530a1d313eaa1955f0a0d2f6633a9458969b5534ad14ab1a68a141a231c17708c61aec3638d04955f166c0df49cb80a6565a4e3cc4b07651f6eb8186b306bd1b9633987268d5b3e840c8906489d31b6c55744b7897e10dc3ed444b840613a219dc6f51b7d0c1e21696b484d7112c6f3867d067636f41838d151396271c6bb8b4d096e10dc356826704d632ec42b81630b2a21a2356c33b1b7a2ac43568de51aee2d3433983071a2a0dac627843702221c6c9b686571bb21a2437244b7867636f43568de50ce604441838d1504ba098c25b8bd89aef2ac4183836f1a2935a620d84009a87078c38d864f087a5b021acc71b2d96156219dc44b1bce19f41838d1506762ac40b3885719750cee2258de7060e3454316863b04c20d6419d8b4c939310e40618498938b1764b93444b8d5a1cec6f2433b8676208c1838d150a861a8caff8daa888b112c31584448d5b0c1c3568d14920f0e1c956433b860e345419d86ad1bc90cee39d8de7060e3454483873b1bce220c6b4925e8663078c4d9822f04a60c62183c38f06760c1c5a6836105e20cc2272d43d06c20d8c35986bb05f2191432682750bde180c1de803289430bdc13983668777084c18c433b867605dc6de433b8676379c39d8de5060e0eec5a6433b8a6a0cec2b685751b4212842b1842d138e272c0b78173071e522c01992f907f21f6c1e28ddf07aa18346ec44a1a5222ac41838b4d071e56ec1ba8c4e86770cec250887d24f2058c9cb8d76894320dc65d449da39a49b425e85751b724b7219dc307169a0cec6f283bb86f62ac21a1c43b07890cf625e857506850cee39d8de706762f641c58cba86770e0c1838b4d26ca0cc6627837515610c1e6d48de5060e32ec39d8de7071636aa183cda31bb236a46f286e10cde360462782690e3a272c4e389c9138a0cc439d8cbb1bce0b9c19d833d0e221bdc33e925f110221fc43e883d105e1ef41838e011b8e350c32e8df5059e0e9c16c869729160d7c5ec849d09420be43a493af0fd6377c11086fb0d020cdc1dd84e52add37d670083311b02313c1828da91bca1cec6f38cbb0dee497c43e878b06722ac413491f1013637d40c94e0182c6481a6fac1c71bd30e3c1d943319b523794134838f06c6058c1af82f905ca32eca458da31bb21b843378d81189e1c744e589c70e76379c37b925f10fe21f43de83311b8e589c5ec8221275e377a6e3d7031aee36f436f8aac9b630484a7a93b69b5336a45584dab9bc62f626d4cd8106f2313a6d1cda31bce360462786dd04d232ec17386f724120e3c6de836302c6378c5ec872d10fa2ab46bb4da387224cf435d94609b3f09a41c7835e9b0b596c17893932cba4c0a6c0c38f266935f604580329ad31bdc65d4d638e3659fa6aec6a70d3e0e243ea91fe9a9f288c6f385131b69349e0df80910385349625694d8944f078c178971b144d0c560f18319062a0c7a274c20707d348a4302432789d24a6c1f483270f0e049a691c56523852bc658181d315e1344e0e98b969a13329c0e98d00924b01244924d05ac6a1cda67ec28105ad33be0f38276997b074c65a4c99a7463592649c6ef2621324669681d319a532261d683168fb71a241ff87db034e12625e6cbcd0179317ea1687c1243531463088cae989b0e2c9454c2d99d607446484be19a1a2f760e88cb2979b07446654bc1a4da4c9a5ceccef03a232525a7c1d11919288e28c80ec873f10a498a41e383c618641cf4a1583a232224fcc3f9091d27b61b78afa93bf074452f49af8cea119a4c4c37b06e2299247fc1d1193121ee9ba85468e434e8c05e46e382ce15c48f546ad86e62ac233bcb8b070e2e7a313ca2f0e5a297226bc4bb0796135a296c589092109f6922873283c71c840f1867d04fa58341cf86e31b16189c92e427d8e42078c64b838b070e09f45db41e38cee078c39086ad179e14b41c58cb08a5b078c33b852d196223fc39046ad83c619dc29687210d961ab4bad8cb08d5b1a849ba8d0a8d430e1c65846778e4219f41cf852d0d4215b4358867708624cdc43691cd0ab2485c356887b0dea49740bb8d15120f0e1c65d487b8d5a0e7c350856d0d6219dc90b8da127461b963068dde8d5b1a8439085730a5a15b43588677086215640bb86ad19fe0dcc54d46ad8d621a842b68677086215640bb87210cfa0e7c29686cb2746183435695f1199119de33b87210e521b8c33246778d4215b437186b10cee10dc51146778e4221ec33e84db073e14b433086cb17964cdc43a887310da1fe43f491cd0cee4974942869f1a9e27b44f48abf0796133c26b861d0c360514ad284a1013e112a33bc39f0a5a21ec5e584370e420e0c48386910cee1834356c0bd070e332233bc6e50dc61abc356826f266a19da483c39f266e21b48e6860d17ca1cb4664487b8a5a1a842b68721073e1ac4355887b262621b48e6860d120e26a44d38dad086e1a2430286030ab20fec4a28f01178925163968ca4920f14b4989886d239a1c844a2872d120d25161cf87210a5a19f4989886d0d421bd421b91cd24ba183448383870ada1ac4355855902e205d40bb80bd12d225ac5cf8b7b2d7e) (q (ReplayFast.packedGroup 6 0x3a8ca8181410b6f04541f6c2fd29d60c2c75f43e5a48a3b42113c2270c2e3b8211dc5e10bce09e414093ed1d7d089e1d182271c760fb470d808302561e649228ed1024e0124a98875f006e05041f28ebf0476563a1f6c5e70bc24f0475f92451da204ac3cc87730616246c13c948f01163a1407b8187022a05041d1422782561e649228ed1024e1dcc02683ed1d7e0eac7518141044e00f4044926b01e60c2c0c68114844f4914768812b0f32049c1f68ebf044e386a1f6c04d04b204ac3af85e10bce0104a75821327820bf413c8e1b03224ffc1dc81391d0a396c7364227850a246a093cf0d0bc2179c06e80d101ae3b8471d8e1b2782049c75f8279123504ae922877f006e3b4402482271cda04e412088070ea604ac2db8f0c82573b441138e6d0efe201c09587ed0846106c7888f0b09c20fb22dbc0dd01b63b841d1c3ab1d4504ae76882271cda04e4120803700921dfc40387530d6e1b1435e85e30d5e04ac78894db07863c2c1d1940e82573b441138e6d0272090401b80490efe201c3a9815f0256136c0608f150b6e14c2095c0f5027204ac1d1c32f1df60e841d18ee0900f39b42f185e50806102c785840109b621423dbc4030d6e1b1435e85e30d5e3c4420494db24310e8e06c83a31d45185e34a8f0c844f3b441d68ee1047a012401b87a50c2e1d4c06c82268c2f0504113c3af1d45030626d85e30bca137c2738f1114de3c2a040c04904821d4a02fce3b044e4fd4a048114800b395495c8ed10d8a178c3578339000a1db41108ebf063a0c245224005800a051c475400580be39b400288ea80bf013c30b803f01f649ac3db805f047e01244038081018238ec06688eb87623a8a060c089033a386c0698ea28103013c01f80fb24d6020411f804919fa4bbc04480c1033a3a1470d88eb1d46060494e4cfd9df6086c02486470ca238ec166931f11d64d7a403c04f0bc2179c0d9819f035238ec97b8ea31d0a03349e088068f6f017c30b803f047e012432786510bc2179c19683291cda3bec02780fb24d608a40d981a901323a8c71d8e852782051c3db8807aa4a54cc9af405f847e1e94736832d0f4a39b402f805b2a62102c785847d1c761f0605d88d70ed11ede06681b31c75185e19c876d0c2e0ca41d38efa8f4b100c938840b0f373c3c785476d8d8a1abc18d942e8c2f39540a1823f1d7e078418482230f461f041a34229865a0ca4736819f1df5049e044948e800b049c196823f068e00141818ebe824f0cb43e0877d0f461edc0098126800b0cb411f80490bc2179c1a3834b05fa50bc10b8ee104f2036416b87b30f4a1edc11480050c2e1d5a1f2d13b04f2063c05142279c76032c04d80450bc6179c0098de719fa06a40cc8e6d1d4603d409d8e552ace1da43d282271da208dc151876c844f00d43cd8227100e3bb2113c7810d6e1b1435e85e30d5e08fc19682270eae04b420184db07ca48661e18f0a99fb03cc74280f701f23954736803f009e4bda403c80724323afc17e828527851ede11f832d04451db671d80cb27ea1db43db85e30bce08cc90892b904723afc67e8ee09bcf191c3288de7059a4ae41644de79c763bec98e808301964c7c3b487a50026178c2f382371da2379c73680f901ea0cbc7428e55044608fc11d8eed100e3afa6f3ce3b1df64c7404180cb263e1d943c687690f4a03cc04d804f1bce3a1497b80f7007e39526f3c04f1df61adc32381ab032a3c5439b8ea31d3e4c9401f8de71ca94c962f185e7046e3b4400994b7264a0e1c0c78a1ea64b088c5c1805d0ae2075298ec5e30bce0a8c155931ca63f178c2f380b92aa60a8c98ec2371da1138e06c84e305ad4c4606680d91c6d4c0619f8b0ca573178c2f38251046548f691e805125714ad695a8e9ca573191c3288399257248f6362923ca5df00fc2f385e5012203f401952e598c2184463252e38f1a073295ed2bd06f20dac69652bd95920db453a4d918c8e19446c852bb9cfa39841968e80a56b532474a52a99d3a0634a1b94ad1ca54a8e9518d20a54f52b403195b0a54b194436283a706bd4a8e3078d2a9b1f3ca450d4c919922363a948cdf919a208845f55285a50a3c5a93ad2751d4d4a3620b84151e414a2e2f085e529954a162fd8ed4a4eb17ec74a46618cc21b54ada9336a4e3104420b8f10a4df3afca9d8ed0a48b178c2f39494a4873c2c2f58ec09c9b3b1c2668e4ca47b489cb09522b803a0472913c16f02e649aa728ce511dcd2d065a08c10a44706c4934520d991634dc6aa81d319c947ee7948b6523cf286c1b98b109e533ca4696837b14e93ca61b8836f15913926794818b0302392289dc5e10bce3a5a83dc27f1d313ea674983031d393ca69718e4a9e4711641ed4f0f8bc6179427d84009e073adc2f58ed09e03538c7494ef386123b1a762c0c30929394672884cd1dc13a7e2f18e9f0c323abe3068df89d3f17842f1962f1be53a5e12a82129cb7040ca854d7b9af609aa710d6b91195382e5638c6502263632700cc6518b6183c6304df5958618445634de781a605040c581cc9af703b46bd4de588464ad26efd10b22420a047bd4dd981da09aa6e3c63f2bad260e07689829b7f230c1ba89229b7b0ddc1bd888e8b0f1bac2b886d114462f042c34db9897a4fa26d4c63f2ad1368e6d4895f1b46014c02685cd092136ae346842d0931) (ReplayFast.packedGroup 6 0x142a0fbc04d26f5017e02f859503ed0f960ac823b884614c20fbc1f70e7608ea1d1c5e10bc6539a07dc0fb24d50d262f085e32a510a0673480aa83ef531c0fb87408477159478941f783ee3a8c0028e550222030470d805f0336062474241f78222001472a818f1c364a9c0c18e8483eb1174af040c181ce02ac0139438813b1abc393405f9e263c540028e5500be027406080fd2abe57341228f111c3638ec2d28035008a032c75183af29120ea41d88eed032a0bf477d8ee1029639b43db832b2945030602f86b70d861b1435783590182386c075845d016604442b340c180be001472a81fd01363a1404e805f1e2a001472a86b70d8619443208f110b4a07d475181f70a120ec4770829d03120a0c506409d9e2a017c11d8f1103ea001472a86b70d861b14357809d0a6a0d64ae68e1b048a030471d4245809a4bba0fac4db09ba028c78540c19e2a559c41685768147178c2f28d68813b08ec788805f1e2a001472a86b70d8617842f395430aca056c73687b70a12044470d8047018204fc051899b152a36745988817013a1d6411c81f504263afa11dc05f000a39540fec4231dbd056e22e856280bf017c7868f15000a395435b86c30d8a1abc2d385a31d463c44aaf815a80bf001472a805f1d4607f4afc8e8483fb001472a86b70d861b14357816302b70d640ad41fb81f2030409441f7807e013c07d819d25ed066607d803f009e49ac323864f011212520adc64f0c8250e42b28563004e044423593550155017e0028e5500be04ae09d95431cd9017e78a8f0d01b6001472a81d50f1a1e443be881500be3c44a9e80051caa03cc07d8e6d0182538202fcf0d1e2a001472a84130146030402f80fb1cd9028e28f8a230a45017e78a80051caa00fc323864f018239b40278ec524d5002606d80051caa03f4aaf8f11029207543c887c500be0bf4004965d1dd9017e00281211ca900260a485e30bce002411c823f04663b42004c70b06990016004800500be0ea40fb8e1b007a028c08786470d86194436285e30bce17940958051033208dc1648089033a4f2a095c0a31dc204ac77683a91df6056c08786c50d5e3b446c882a506520c6c5b341f78012064400241998c8e19442f185e70332065c1648236824f172c75140a387620024002805f831a3a8a004c12b1dda043c12482451dc21db475f400580be3c340958eed0286001473680f502b604543bb80090f3a049a004c04702563bb40a180370eee54c43ac400580be3c340958eed0286043c01b86c50bc61abc02780a303fa1f1c3bb823b001238ec02287530f320e8c75f831d0612551c08a8e8501e6004c0fb81fb0772386c1408ee1148a001430783488773179c2f2803d1af90e8e02f8f0d0256043c3b686951dc100260fe8777009e04ac776814300123afc0208e5b1d0a03dc1828114801307f43bb83a31dc2017c786823b0146013c0958eed028600dc1849547022a3a1400480131cb61d4c01e87991c360a040fb43a382563bb4087876d1d7e551c0d38e848477037406d88eb1dc107f602f8f0d0f3a07f4093c0dd01a2049c7708e3b1da208a61288227857649ea0fec03700be3c34051812b1dda050c3ac80491da204ac77685e103fa0c8475f8309112107f608786c50bc61abc908831c8147100c20984070f363c4202fc12b00be043c36286af0635017e02f8e8501ee04ac776814302b604543b9878f01463a8c0fe83a31dc107f6095810f0eda017c74280f71dda050c0ad81150ef21f243bb879d049a0d3495c861924dd028e1d882271d7e017c74280f702563bb40a1815b022a1ddc3b18ee103fa386c14080a283fb07f4af0845d1e2507f61138ebf00be3a1407b812b1dda050c0ad81150ef21f243bb879d049a178c13c81fd148a04ac7768143280d089e02f8e8501ee04ac776814302b604543bc87c9021e17843b683211dc23b44114921a8147021406a80a282b704ac1828eec80bf04ac776830502b63a8c11d8e1b044e04ac7768143077238ec0cc8efb263a017a1dcc15b032e3a8a113c0d507623b820adc12b1dda050c087815b01b2034c0668ee11c3638ec3b6803d009a120472d94ef1e2a39b4060889a82b704ac7768143039a04ac77687910f261ed40ad8ebf07720bf411343b982563bb4087876d1dc209240a180370bc2179c10b832104f23b44a0c82d71e160a9c23e8e3a844f04ac776810f02b63afc3b68ee104921e443c78773028600dc08a800901ea1d5c3d28e6c82b71e443e2878f0f321dcc0a18037048a0c2408a834d0012004c3ab861f03f504ae0958ee1075e3a8c0a0815b0746089c3c843a381b20732113c12b1dc2092c1d78ea301b205041f280370f021d5c3d28806825704ac1d1815b82b6089c0c58e1b04775734789412b82b604ac3b985e10bce08ec70d803d01164f0475f830b07563a8c0a0811501e603d4935804f1cd908ee095875f04760ee471d8083014609e489d82851d7d0ee61f6815b02561dcc1d58ea30282045407a81a71cd908ee06983a282b716dc751812b0ebe3a140ad8e1b030a08ec1d58ee08477035411d83b88b6f3a140a085b682b73a140ad861687cb01241f2415b87563b840ad85b781ee04ac3b981870b6d056e0ad822701d600f40958799028a04e47888e6d084648740a78ed104ae3afc13f891a8c2f3a1407b812b0ee6)))) (q (q (ReplayFast.packedGroup 6 0x548c0ab83df10e2205c70f843f0ea61d7c4d24007800a17842f28cfd04460014945928d010a1f1400341d78102062c0eb4007900e02040a48339000a4a2c02185e10bca224c1ef806900f61184a9688170ea601843af8803094e3c5c70f89a510e23a240c580a52b42001c71f84e11cb639c24d2c1812ae5205e01b8039006a38bc7024807a48a35a22dbc0c903f654b4044957c824f001476e8222810b00141118127010a02045b3928b251a17842f283df293610fc2308e1d1c46387c70b804b0e1616a406d85b72a86381401b93628b6f38740258e230d6e1b0c2858e0709c22694ad241278ca2178432085e30bce08e4126824704823aec76695190425021604080050b6e02140c581811ca6049c7404085800a088c94585b7010a0204069803516ce4a3440395931ddd16de042808101a600d45b3800504464a2c94685e10bca16dc40b8e5d11260f7ca4d807b087e3c649fe94191d161d840c08e54902f02040698035000a178440b818129364a2c2f085e511260f7c03d843f10e24d8c02594df2a86395a438ce5927fa3a2240bc70b102e02022dbc0850102034c01a8b67000a088c945928d0316201c2db870b102f22f496845b7902e3c62042c08116ce0014111928b251a17842db950f010a3bd440b949b1e31205e12680810316034c01a8005009650643b080350ea61dcc2f085e70bca224c1ef807d087e0294438800d04f204541098ef2810b02040028223251616dca87818b01a600d435b8b67251a010c36185e30b523bc4385824d010a1f1478b804b28321d4c3b087731bce144c40b88931c7e01a403e8e5b29ae142c9428dac9bcf191c32794051ce2013c72d84928f8b201c00240858102062c00282232516034ca848085100e3c5a042c085006a17842f294190ec233f405245b78102034c01a8b67000a088c94585e10bca224c1ef949b00f610fc9fe9509010a060405287610b6e506478c85a91e2d16de6f3824d2a09088e00287c50b6d003e00782229cab0294ad080851c82091474545b7800a17842f286410b6e193c23683de9c5f383ca8e8e169bcf09341238ef12a3a3b0a2dbc0051bce16dc7928e2f0ec610fc0408859251a534c96c4e2f9bce38bc0404e3b9d1a05fc72f4e2f831a397a6f3c0050b6e191c3278de7048a52b470dc053092503ee02780fa9bcf531c0408d9183063a326bec0d901a6384a6b4c04b00923b4a5bec7a51e352d9e0a483bb828e3bd20fdc0db299d0206002808103f60eecafb86b70c9e1b0c2f195a7034606740cb81a50a12446c3cd83af0d8a19441af94e91536365c67f81671d191d5652981d114cd185e54d8d97194a33fc0b392ba8bbf506c3089500877702040fd8005075e0ec435780430ca21b142f086410bce17942ef9523112653f414e807d0775177e36286af06360c94113d4ef044d0c9632885e10c82179c10b8c5d0539089e5be861916cd07ee04081fb000a089cafb8e411c561b1435783af063638e418294f0844f390c2f085e52a4657e47018e2f0312531a071c0f90649020600281fb1c62185ca838ea90bc2179404080d71c1a548c7584081810208a40718e9500923aa420a8e93048e00e411387550f4e0eb474e8e95048e1784a4d954324ea4fe47314227abee3ab409f95431cc5038e75484151c96089c70680d72a0e177c0a181451d3a038c75645df81023a4c1148e950092091c01c80430bc217943a9875f0bbe39e467e95808bbf08a474a804d0bce17940488e5b0066398c07985df065e06b47504cfd887e0f7a416cea11d2608a474a80f31c96194436286af1cc60cbca16831f06be1dc43cb830b123604541b78bee844f20b4ab1408181023a7412686171d5210542f085e70bca57dc756814b2a0e1db49e0913b048a383413c83df293639e406b843f1d4e062402588708103185c75485e10bce095ca75951d04260bf472595f71d5a0514758808108c2558a040c03704f2105432886411c1a0a7406b819127fe02041138e9498bb179c2f2804d011200cc36186c5033a065c0864b678bc631745be43a3874609aa4cdca3503a228da475c899117e074444b48918272226a416c4611d61205e2f085e507be3c9421f84612b42387a3d2cf2b09c239d23b1c5e10bca0f7a0fdc1fb000a1d8c3d24815830e062470248078bc2526a3d2c0b50c9e191c3d284930f8b107c44947a58ca2193c04c80430d6e178c2f38053223657dc8fa4763816a0014323864f0bc616dc3b1911b0b3612523b1c64f000a16dc32392528b6f17842f2841f1e4507ee05a80050c8e193c2db81fb0ec61e94045959109291ede1d487368f6b3cc478d84e71ce91e9605a80050c8e193c2f187a5032a126488d84db1cbe389c73a88510106032c3c1876b016d1e9605a80050c8e193c94584948f3752bc3cd84dd09be39ba3cdcf1909ce39ca3b1c1fb016a0014323864f0c2e12521dcc04f02060ee230bd28b1d6107ee0028617251607ea30fc6470c9e124a30bc0b5000a191c32785e30926166c88d45b7800a049e07e812683f7066c758412b8c8e1252093c89300f6047202fc2331db1002620e8f0e800b3c4c02f812700be00142e38f0c800b0014742805f0b420022002c05f0b66001472a95431e2a04ac02f85a11cda07ec3be878d0b8e3c3406d81d4825700140958e5487db1adc361804f00a6) (ReplayFast.packedGroup 6 0x39d20ebcead0b923caa0a6c005078e193c32085c708dd049e2d080d50196021402b805b000a17842f185d31c623a647538229076e138493a83eb1a7236943f583cb1026147a08bc0fb00ba035c04286470c9e3aa479285b5091d03ee02e80d7010a028c0ee8ea880bb017470e80851c1a045c70180cf01f5045e0428e0d08fa049a02ece0700ba381407a814d09ce00141db8116829b02147068e29029a0694701414d9c520174703814d010a38340678e131c0a015c0cd8e09102a226c17e830b285e383a0a6c0d11c3e38a40428e0d0b7e136c2708e2302ba08ea02ece07010a383402e84db09ce13847148e230b76053470180d107ca387a0a6c0851c1a0534093ce1f01ba03ee1d88e1280bb02147068005076e381c02b805b01f6380c0678e13024e38a40cd8e0901f204a43c187e507d617ec02e412787c6191c327856d093103ee00283b71c0e091470480a781f2045a042c05b000a034c0668085014e54b470182291c2211f470e83b70bf603ec70381271c1203e40a683eb0f0e53820a6c47d1c3a139c2408e28824f001423e8e1d076e09142408e051c52139cac3885081f7034c05380852a5a033470182291c2211f470e85fb024e013472d80fa824f00142f085e30082049c4e940fb814e034c04280cd1c0608a4708952d08fa38742fd86510d8a178c7049269017a0d5c07d41278bd6383a00cc0190fe6553a07dc1b31c31029e04280db000a17842f393c1014e3b0c2f580db0bce02142f093c1014e3b0c0fd82291daa013401e808924d603cc02b81271dfe05343cb879d0eee05ac73883b901f654bc1118e5882d7015c197942c829b078402c81f904f2523a093c0850742029c06d808503f608a476a85e70bc24f04761805700b21b142f186af1de20c641818c552a761e643e183471d96088477f82bd16e5029e06680a7024e02142f385e1278238cc01e86470c9e12640b584f7007a029c2f380850bc24f040668e33024e05ac0278e3d000a17ac02d80c90d8a1abc72081d7044a38d4128924500fe38e40a684971c55089600283b70bd6553c3f687990fc654ec1e882fd099a481471541d7807a029c2f380850bc24f040668e33024e05ac1dc8e3d000a17ac32886c50bc612bc0eb92451c6a49a4aa785fb0fda02f43cc953b06d2566a0ebc0cd014e390400280850bce17849e08e330bd638e41d1870b03962ae20b5c0cd1c7a00142f586b70d861784716816b084612bc720850b09c236740e58a9682d703347168005010a17ac2f085e302d63904a6d84e11b4a17ec95c8e3482d7033471680050bd6021402c80c90bc2178c95c8e352a9e17ec3f889d50f4e4acc9fc8e38822f015c02d8116824f033405386b70d86028c20d84791c86049c28485c12845049e0668085014e00142f385e1278238cc2f5841b08f2390c7228f0f1c8216947208005024e1334aa18e2a824f17842e38d72814f049cae6804d077200f4044926b01e6029c73a41278bce02142f093c1024e120423e816b0452001435b86470ca21b142f18e7d1cf63984743954f03c206cc2fd87f10e6e0d9c74180bd0f4e3a7c1c4822482d7022409381d7036605aa0ebd5371ce905ae06385e7010a17849e08089009a00f493580f3024e120423e81d70d8a1abc35b86c306b208a40e38057000a0f1c32386510e6e06fc1b38e9f01f605ac72b8ed31d82490c0bf83df0f3a1ddc11143df861654ea0b5c04d007a022493580f3010a08a42f385e12782015402b805b000a0f1c1db816b1c9e3c0c0bf83df0ee21fac1f384dd27c6173476b43df8452179c2f093c11d6e013401e808924d603cc111c30b022905ae00283b70bc617ecaa780bd0fda05ac75e8389070e2e220b5c005007617842f181e10bd61d140b58dc283af1b1435786b70d860d64042822900aa001401d86510bc2178c76d8ec91d2239dc78e81e1076e17ac2fd954f1b861fb40d9874506ce05ac68d41278112013401e926b01e654dc0534117ab1604a2053c12500ae016c002848108fa1ed478d8129076e562a042c0d901b64c446be8ee5011254dc774405da5723842003c64f0c8e386a002c0052bee0214003805d0482491476b405d800e0214053805c810317842f39513278254d202ec0070482045c042800504464a2c04081271daa16a402e4127a48a021202ec05d00b208e42f085e7248a393c708953529d6084c17e82792b09029e05385e10bce4f049229512822f001c042951d014f4914a9a4007810a0014111928b251a02042f085e5000e3c84053952302ae388c9fe8e8b2b2a550c73940a7800e1f1478c80a701020014111928b1e42036c2f085e510b2397401b94190f220f7c23081d71c45029e00285e12936021419c8127102e001c7118081000a088c9458f2101b64a344038117087e224c0538e8b2b2a269473987610eae550c42c40a7800a088c945928d000e049c71180850672205c4038117087e020479080db0bc2179c03d807d27fa2164a87875303161d7c053827904260a1476341178ec60012003c00504464a2c04085b70102001c042800504464a2c94687c5100e05242f085e5094e00dc3a980610ebe1dcc3f983df000a088c94587c5010216a478b843f08c2387c0c580a5001a004408b851307cd129e04080070b520214002822325164a343e2880702920ce42f085e52a1e)) (q (ReplayFast.packedGroup 6 0xaf6185910285730af419282b887d7051c82d43a1818e573cafa43958e024faa192c2bd064a0e844b4871512960bac1ca873b269227dc4d386d719be12e443986f92dba27aa1d0c32516be0af419283a110e6337c39d83c3929a074c4b643a1864a146436888090c2218641e183a10e190f7e1e681d307a32584111896c879b250c111894c87431844347839526920f344a483a112710f36020804303a60cfc4b0968b121d0f0e37886ef12924e8c49c4325931e0e5419243b78c32261a192c6112dba263215ec32505790e86a1386ff2e450c962cf8750859b2534491833f13ed0af64fd899700da00fc037807112a24dd41a98927067e0af44d6852f0a2a388482d42bd92a227ec4cb9375124e0cfc037806d06a60e34137803f057a232c710905f007e00f47a6836303360c9215ec95113f6265c9ba8927067e01bc0368353071a09bc2b682cd057a00fc01e88cb1c423d341b18195064b063c81442cda6ea265c01f8e2120b90af6036807126561aec36385090b8614ca15cc951132e27ec0e9897084770104021968e844b0b64b3042238dc22dd20fdc2650ce64d6a0fcc051009a195432582cc802f17ac00b880e83ef10643a341e182de0be4b0941d7854e0b5a0b5d239273608ba0a6d3b903c6556a093c07900fa048c08e81e32b3d045e09d94ec81f73764543405793be2b1200cca71013e00649d18a66803329c430c8a6d0c2202f4344801914d6015c53a86f50ae61aac3708a7314ca4c8c439887f2652510a04ec28b2665015e5388a650d56015c53686e114e6196c3089443017a21cc515868d0ada16649918a6680af078c2f4873b0dcd006600c873d14e900665388a650e220274533805714da1b8453980fb14d212ec39085db03c628dc365865b248e006443940fb813a299c5e5809f8c2202f204ec09d00ae29b204ec09d03c628dc36586b10dc229cc2628a69242e298c91f8873101258e419f8a4c813b1bac2b6805714da1b84539932f0b0229a202bc1e30bd21cfc37340558e7e29ca00cd39f1499004e04280191cc6004c73880dd0762399a009c055010a006473180130d6e1b0c36286af00ae573422e93b30222159c2ca835880bb190404e4057803239d202ac0850032398c0098005078e193c32085d31ce2034471695630b96119a00cc01900aa174c0098055013e578422e954d00ae0172053c32d2ad9027e00c809f02ba015421180a70d6e1b0c29583b100ba11f40d2850e813f029c04f80550032004c36285e10bce1abca6d80a31e563c6c3d280fb27820c64a7e812729b903ee00c80a7013e015400980c900ba19043288299007a1b1435780fb06360c9207dd56302aa12a4ae940a78222015400986c32b9a11749f88566813f0ebc00c405d9dd2033c721405580aa015e1d8801880ab015400c8013007a317402b405b8786123a02ac0190d8a1abc02a94fd0632004c00c805500b603f4064802701560444320864f000a0f1c05684670bc2179c9e080570b961adc36186c50d5e15940d2835880b7055436285e10bce1abc02d811f00ae4f0418c40558032004c02a805b0756015ea7d8e3701a23b9202ad51d0032004c0648651004e0eac42d40198026021436186510d8a17842f3805d00ae39e407c80191d52034406e8e311d3208a402d954d2782043413c9269014e530c7d492b517de0dcc51a4019810a015c73c80f9002603ec0428e79002617842f3805b1c62033c0438e9927823a4c95c814d000a021475383b700aa00ec74a81e10031015e042801300ae027c75440578026021402b85e10bce05aa02ec013010a015c2f085e700ba045c754816b81a203747188e9900b609149e081ad1059045e009805d010a027eae68eb080bb004c0428005078e178432085e70d5e027c08b805b1c62033c74c93c11e02017408895e108ba1c9a02ec05d029b11e40de4117813e021400980fb804e54dc758409f810a39e407c80130d861b142f085e71d52034406e8e311d3208a402d954d2782043413c8111013e029e0428e9304523a5436286af05fa0c649e1879702d60e84750409fa9864ad47d48bfc80bb17842f185e71bda06ec15c927480b700f42f385e503ed004e02e80d501f6045ca6d80a300263b8c73380d51dce138400283b7019638dc02d8245014e39fa02dc0d5000a0f1c7288a83013e0f32009c11701f6536c051805d0196021400283c70bc2178c0a6801325720eac7318e311d5a3a5493a8ea7065e13847508da51e0206b4a8e8e491531004e0a6805d019602140098229075638c2009c14d022e03eca6d80a3010a015c02d8059000a075c1d58ead1d2a49d475383b709c20facac487f1002655020ebc14d010a0eac731414d822e03eca6d80a3010a4ae40a683b11d3a178c75692750e1633220a6d2b907624ad2093c0050bc239342668a231c8e17ac6d34117822e017207dc05d01f6045e06b80851d5203541d88ee481f7049c02e80d5019638dc23e811702ba108c07d86b70d861204287852a824f0ec408bc05d01aa032c0428e311d32120423e8085045249d4753804d1cc6108c0648005078e1adc36185e10bc63ad428784e71b4a268478092b304aa1db40ac8de481f7017404280fb022e173c2e08eb0822f035c04285d11d5103ee35b86c301f6160c28440fb80ba021407d8117029a075c0938e630b92) (q (ReplayFast.packedGroup 6 0x3e408b4017848e005a3d2c03912491e5e0768c2c8f0f15c443547718dea327a26cc59b09b11dae38e88408ec71a146ae45998da24dc22c7c42d1a49135e36d84d6822b04e408a40f781ee1662202c4052b0501ae21c806a872b163c1ca450d8b2a1432231c39d08c51d86260976e8ea3078c9a6474783c64cea18cc1e306310c7e0f1831e8637078c18d46e783c61b9a3a2c1e31dd5135636b84d48df3078c47d46d58c865c82365c6d3273d045607a81148ccf0dec1bb8a4a8be719c490f45cf8dbe4ed22e4c06500a6013c03486ab0d625d2a2dfc23d2612075a2ddc149028e1c322dbccdf0f5e259a2dac48d090e195a2ccc18727a90f9e152823d11ad0c760f1831c80231dac3f280b700220f9a189c25706262884a15458d806a032c3a4456b82b25be2297d5e1015a0a4c0474399818e1a441cc930e89b3007c348870307fe182c5bd89c9045a4a1c97c81330a1d134636686d910dd129ea3a956287a3108ca1243cd806e00d47a2414d82b205321a5c23f065a0d2c1e1d56b02590d9e15482a722e90cd67f98feb054a3ff2111c49f249e15bc93688311bad086e2e5856283f700ac017817c818b04fc09e91a080e3007c35d86c719765dbc019406f83c60bd418f406d827e04a2035c271018a0262021c4d90d361342020c673052e0a740f38214807f0e9499e403d865648ba00fc06b0c32007c01f804306e214bc46f401f843625a40fd803d12e201bc00f822f00d6183cb3480bc807f0d9c020803f062d01ae0fd801f00de08bc1b381e3007a01b4035806f00e2163495b89d92cd2088a10dc33506cd010e1b3821b00864d1c1e1421b84360d9c471833512da0dbc46143c38436277410d81fb007a27fc00f806f045e59a430689f0876f19542354367807a0edc1e18971043627fc1b68366878700f41db806d00d601bc03889fb078600f410d89ff06ce0ddc47243c384d24d6c3378619256d0ede1db859f07861a341b383cd06da25a21e6c04100864a3c35586ff13d617d430689d88787010402183972dd65b7435585f504450ede10d83970b3e509c4fb861113e10d9e01e892712420e5cb6e8611123d0b360c5817f1ec9088e30c84a684371cec111803d13c618644fd403d876e086c01e8367124219cc9ad826912d20dac45d421b86ce00f4490803d11be0f0c01ec367076e088c16681fb00da01ac01e804100de0f341a9821b05c6186446c891905a20cfc8a582851f15086e1e681d1076e086c339935b04d20f421e6c21b07990d9e10d833506ce15ac1e6c619079915ae10d81d107a318641e84367866a0d9c2b588de876f086c2cc8335076d166610d85991b7e238a2ccc21b13ee010402186192d3a27722c6c041008617d2297c3ad2cc10ede4a6896d03a227da1c0c54d02f90d9e01f804119125982166c1fb0436242411188fd0c32241210dc2cd06ce086c0fd83b711de0e0447643b7859a14ba10dc6cb0dae1b5410d8986859b0d9c2c68335076e0b322c6c03d008209a4a41436786ce16342cc8383071624d449885b511a648248f9888b127516d619a8377121916662da85991262252cb7e93128b331664bad45b58b3219f4af889348b331b3436b898e8b1b0d9c19a81fb11d223cc47a931310e6202400f8041008601bc482861911fa08bc476833f0c2258e448188f70e06181431f85f286cf07ec29788f311ea23bc989886d239a0d9a297c52f12aa24ac36b87d88a5f0e241b9889d0cfa1b5caf8889487bf1b5cbad438d82260e6a1b3c90711d90cd601f80410573078c8f7429b85ce125a11dd299044b1ebc924421b8082010c33685f683f708ec30c822503f614bc10d83771231086e112821b0a5e07ec13c92be843714bc1ef886d239a21cc40487bd05360ae40fd823b0d9a010402185f50be61aac35886b30c7e1914336821b066a243c488838d06ce058c67c970712290cd6112837703f5086e3758935131a244c302833f05ce5d4c10d870d0ada0cd4288812509be14244bd452f8476010402181e326ea17d44c3894303a625821efc1fb044a199c9b9823a876f01b4035806f00e236f214dc611047508960fd829b26ea0894166c8d106f2221a14dc23b007a010416688d504ca0b6414d866f0c322582166c2b9047600f402081d111a6099416c829b0cde18644a1423b8a5e089446f41fb859a08ec1db81fb11bd0ede11d8223059a07ec30c88d8859b0edc11dc9f7059a25e430c823b13b90ede16683b7044627644ba8223130e163448c82b900da01ac037807112860f7c19f826f071a1f6c4d8873f0976161c4c1458da6ea0f7a1dbc6190a5d0b3616683b703f6186446f852f8a5e4dd42b5c96906de22ea297c92107870dd445d43b7859a0edc111806d00de27644a183df26ea07ec1a9891911b20cfc457803f007a02840898f4c876f263c11183b6859b264c4fb86d105721bac21f871100da00fc01e804300de25341e1937512460d4c166856b0a5e3e5c7a68e1509961334a33456b80da01c4299856b2e3d14be4c989f707864dd4166806f00da0d4c491803f00861634297803f0086466422085cd233916364c989f707864dd4166806f00da0d4c491858d088200fc96d85c720b1163601f80430a5f4b6c82b452b808e4b7a25bc58d096e477a28fc69f253113de2b89752894f18444e944978bb24b22192c283229d) (ReplayFast.packedGroup 6 0x135ca55873f0792158c370866b0e762a442ae87b984d247c423085ee8c5f05cc019462989ae1cfc1e486e10cd61cec314430d89ae1cfc1e4866b0dc21cec18686299ae22aac65a8a230226114a186c4d707620eb416794ab0e7e0f242b1873b1af60bf49e886e10cd618a464d8a9105ce0cfc31787b90aba09a49c581f3051e0c340c686dd83223dca317cc9b0de20cfc42f86110e1a362428b8c988c53522c74f8a230c52254c2168611199a1a2434d816f09c918a625d871305ce0cfc37885f92dae18a431b862f1d36207c425853d0b4e1a5a26bc73b09ae360c39f84d70e76202c1e48df30dba331c19f867304d20bf455e85631b62044c393905d0d6600fa405c73b09ae37cc36e8cc70de20b9c36983c91b921c4c33982690e2e1cfc6c18a23157a12ec08984d3243e2014b268dee89af1b74339826905fa1cec38b861909ae183490f8df889af1cec6aa873b0792374c214867304d2363497e880b1c16135a36ec3c90e761b746e486191ba51b7648686dd0e760dd455e46dd8dba1764489871311ce12ec39f891914460cfc378946692332464486491d8ff6110a48cc73b06ea2b1a48ad3a31bf1239e39d88e69227243439d837514c1243e389924c9213197c389825f0cfe0b4434b884924f2351441f43c9a4120f22473c6191b190f2639d83c91212243c473836582ee0d92487d4ab06ea21964898abc87931cec1e4890924122a442aec37516590f262af855d12121cec487891502260f246a686e10cd635545118c8b08a71b7c173833f0de2114a1e4c909122a0f2439d837524122d8a415d27d045d200682183a9204915ee1ba8b62879324544878cb90aba03b451189090a6a1cec1e4891888a71c3442f88010f72010c9d3830c87931bc419f81130dbe127c386886510be219c3fc88010e9a114c2e780430b5616c41e383c9039607242bd862510564b344f2875692331cec663890902261574511866b2d6620d4076849f0b5616c42b681c7071e589445d4915921e157c2ae873b15022af455a8ac7093e288c0bb873b158e19ac37088cf121222bc2b68a610b560cfcb6b8834921f243c39d89138c322b1a487d20912120dd42f4890d8e762432484c73b1212276c61749098e7624244ed8c649213242439f873b1af6186424f86111446276c4948c5b18c21b84335890f0b5615b4488c38f1175243e41a87e9145212dc61e490d96b218645b149098e7624144ed8c1e920b05dc8f4490380f64d3a112c22512cd24069f38c570dbe35fa47ecb41070e0e2c5b448fb84b2095c14b48f786320bcc11748f581ea4f52479c0eb051a023cacc4523827e148c96a806c91df1bac2b8872a91db16bc0c096a491d318cc317973891cb238c2b893208e63238c2b897088e5f15c4471872f0e62208c9d447c1847a1f02429c1592ae91cce37b88e3104615c438884bb0a7a18cc31b873310a621f2471c57111061a4a46ec2eb02ce0d6a45acfa3050a456a449ca17148e0da453848878852512c91f4829821e0ce418d47fd8a3259e23fac1db03b201fa3ddc71310511eae21783c48ebb00d401d8f970e163e9234dc66d0e3a195c13a87e70065198601a8039007600dc8208f4708c240f22f6c5cf0dbe12e43ae45438cbe1a6a229c0350076114a224c38f110d05ee22489c302f61cfc4f74449889226d40bd89ef0bda25dc2af854313e600ec01b91e3133e1bd42b9898b0a26010c40291cd253117b64f485a1007600d44c585ed10161fe422945ed807600dc51180428a8705ec39d89ee88a7127c2224449916a112405e817b13de1cec39f89f313d2270c2b89753110221fc3d487bb0c32274422988dd0cbe0dd434d891d26ea2402229c9e9007200dc4a38d85123a1b4c1738e24889305ec4f7873b13e627a40e8894684df19d438d84310ab64f1c449417b8892114c4bb826f136a00e401d88e3017a09a445a8379123a198417889d102f619bca2f445388a6238c05e44538076001438e845312021dbc46e837726ea2472229c543110210b401d800508a62374930868d13e61cb44a345438a861ea441d842d0cb600ec00280390bda2744336876b12021a6c46e8d85123a0de445a469b806a00e449f45438dae262a224c45311b909be47180bd0cb600d401c803b085211243fa87fd0ff249b43d58875247e1a6c36c8543123a058c178965b24d2237412e826f050e0b4448048e386e622d2229c37b11690f6e01881e708a60f6a3cec13d0656317a3bbc0d9022d045648d830b0f3a1ddc08a401f803e379246fc01f2479236600f922689cb007c27248d7803e350a46ac01f1395154e00f855291a7007c4ae48d1803e2f5a465c01f2dcd0ff600f83fc9187007c52048bb803e51ea457c01f25f522a600f88a8913b007c900489b803e5b1a44ac01f23c9224e00f9672910f007ca314871803e49da0a7c01f029d21be00f95c090d7007ca004869803e52da420c01f289920b600f91f4902f007c9e74815803e4be216ec01f05b9204e00f92f6901f007c90a4807803e4ac21b2c01f06c91fc600f92868fdb007c93947e5803e21a23ecc01f243900ce00f803280ff007c03f47c58d0a1dc23dec28304fe3cda3dac28304fe3dfa33bc67707160e2463b4127824e01e403e811d024600bc10683dc8b0f16842c347a78b1225921f3c32f07cd075e06781d6822f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29342808a750dee13bc36382e5135a299426a845b14d126b61788a6305e24d6453849a58d8e0bc417984ef149a140453a883710fa1d2c66f8a64906f1bdc2ab8837143e15cc4d68a668a030e5c4d244ef85e20e0c2808a4d09de287c1c589a514e913be178850114e213bc3688a6489df140417884ef14d6299428082f114e226c453386bb0e7a29d439f8a7311320bcc2628a690b0221c444e8611017a0fec98d44ef8a020bc44d88a67149a29c437886bb0a2e270c4da8a730e7629d44b3887f10222024308870d017a0cac277931a938715b42b9937914e926d628082f107061aec4da96eb14e926d628082f11362089453349b185e2140453882f10a02226430884d9017926b69a48a75113215c453488d327e1269e098895c8f5f1ebc9bb49a58d765baa280c5010d760e0cb7549a1883e12d2280c501070e2b1c0e98a90933f19cc3a0486faac60a5a280ca5d10de297c5308389143a186452c8501132f0dc450349938c22296a437c86f0e7e295a437ca6114ba0e2450e86b31326265c529886f112e0bcc2b88a5511a621c2437c5a114c221bc5118a5090df5d4c441874d112e21ba4cbc8970a2e15cc4b388830e9a21be2d5849b10de4a224c9ca6114ba15b4ba9887f0fd2166c529861914b219ac5148a50868705f41a1803291bf127c42488808ed7237c3b548498cba1fe458c8442907f1fb4930475b8d161d6a3a1c713093e10a434b884924f21d0c41f401f809a007a291c41f2849038e07c841301c6288c291498f828a05240a59028931b011c16580b700021d224c5c46127f51ff625d86d10ff9245e03c8916930f00b4013827683e307c401949838dfa29824a5c51312ce15cc8fe493f8a26259c2b98ace91cf1a4449f46df8db61b7c52148db8052252a119c8db11cd07b60f6823292f70e1453049799fba4444153911c92ef438c8108309218912c6394896d096125d603e84b4896312c459e4971952a15d4550496d92da15c42b98b2e92db2d1c2b78b3a92d31bdc37986f5194525961c283891915239e4738b1092c3340c2b78d0e92bb07640b049559a4e05f24a9cfb121fe061483c4951885a1a24249494d87122dfa4a5c02705f5252641885ac928f29344a1c2e70dee5d1a49fc0c7261515063fc92790e9a150249dc6db0a7124e68fe86928a7f098429f49358322063c81b48b5a0ce3e8c0c888b4896315d459844af896212bc03f4931926215c42b98c30926330fc2ba8c32925715c42b9838f072633dc5de8bd51939249e6298c490ade30f2192c32504fe0a147c94325864a3e0a45ad06722b622d449347b98f723dd40c8902a8f7306343dc49298716287a493c30b140924961c38a348bd70a142f585f8924723f45f7492180ee01f4171491f818e5282473cacd07162baa46dc8db11cd246648c8d19197e0e145ed491992322e641c58c7092330e241c38b84921b059cba8401d82ce239200dc01b003a05f2476cc7304422e6a473cafd070a2b5246dc389070e2b2a44fc1e305e256e2324c49f277517e63248b09071e17e2324c64916b22bd40e88b548bf3284c44f8b570c922d645aa867d0e7e2d242fc8b3f0ae223bc43f887d0fd249e45928519097652049cb86d12d591506214865d093e23b42a0489f95ea19245ac88db113e2d245aa81d11612239c2248b3e91cf1b343248b5911b636e4bad8b330716184456884d916a5227e2fc8b3f113e2d522fcc5f916a9235e1798212913f2bd43248b5903a22c242b886f70d9a475c8f5816326d22b8c1bc8a128bf32bd43248b5903a22c2446d85f88dff07bc32b46498c921cf45a44649872e192439d8b5716aa1b349248873102218445a995f30dfe0f8c9f29719167d1926ab88b328c5310ec46b45f98b2a22ea26bc31503c601e412b955b06350f261ba8b10861b17e41e4873b196a0e3c2fc830d26ea1cec5c7895305e2522c1af933d06c21cfc13a8afd02c6135c3a289131129135e645862909ad0c362fc830d0e762ffa2fcc73f061a0f2439d85f9087e192447385632956227a473c5f9087e0e3c1e4880b8ac656ea324c43f071e0f2439d864926ea4da499a816316c6374c40584d717d51926186873b18c917e6186873b0bf231942fc838f1226522c39d923326d24cd413a8d5513fa22543a245f991ce1bc4186873b18a6307c44f83c90e760c346248c2f09760e3c489948b12521fb433887131d3e1b84486869b18c219242ed82e50bf1244e17c816f06c1243649487ed1d3e1b84344869a91cf0e3ca4583c90e764dd417895bb24664da499a83310c9209d40b785630e8a239c44a80530c0d239e44a88678c2227d242fc49f1211206e511881a861b0e3c186480b84d6127c6aa46299916127c65f457b85fa0cfc2ae857b1f2a3dcc197818d1eb648147a6457b8322063c8149125240a0cbc842455d9f0a063c88644d788522422186d48b09ae52ac370873f0cd60bf41e4873b0e2e158cbaa830d158e382c2ae83b10af609a416c938b10560a3c314921f25211ee6815818f1e9d18a6812818f1e91157639d83c909ae0c3456394ab0e7e158c2bd86e10f7252aa186c2fd0e76135c9e886e10e7e19ac314855d0976288c18685ef078e133c406886710162984425c33f0de21c32405ca230226114c1ba8afc861b135c39f830d29560f242b186e10f7319ac3dc455d861a) (ReplayFast.packedGroup 6 0x35762a485669a9b061c85f4d4990d60c6a6a2d21103da0c62600cc01093e30226a1c30b060a452a69cd48b00653496196853e9a371cf42944cfd85e60c72123c24d0496091c8a54cf9a44259da4d6d03103223dda2b0c9ad0ac23d8c80b4cdf859a406265fc18d031e3d4a65cc36b06f231e265ac18f1edd328e7bd8189217d327e890869522810d9e1b3833489e713cc30f4c9ba09e061c8694c99828e48d214fc6410ca20a7a645cf77031242ea644c28b0526195a630c6410ca20a7262fd5a901593176321935698b718fcb974c5598b6315481a4c5b831e06347aa4c5583223dea556c6190c22352209ccaad02713126a7994c4987f06147bb4c3daaca070a619c1e7042d30b614a959c983f190cb534bdb8c22186462a4bd78822102c8d842bd857a408c181902897970c248ce4b7797960c14181903e963b2c74b278dec96e72dcc16885f90c322b925b9cb730c322dda5e5d153061641625c2c04b009201147f44b7f806e00ec01a8f50827304e4806813d20512dee11c823513a12dd689391030bd63dca5b3c049008e420a5afc037007200d47a34b598c1a18646644b57800a0a5c70985eb1d71186e12b83528c27186c31186131bd52c5e1268b1696ab2d548c890a3065a45c25aacb55213a0ca48494b5586560cbc8b64b5386560cbc8b74b4986560cbc88641178656045a5a3c037007641a202cc087016d00f602c80db019a3fdc7fd8fe51f8a3ef4185803c964b011c5924b4181b610549684b31808e2cc254ac0d915291a3ea13868f26152cee59d9030967f0ca48414a6b94d62a52556c141155929ae06e8a6a967b08e4a4f89d096771a548134b338d2a44622c6c58d0eca57ea598c04b00924242592c049008a3f0a58bc24722a92b8e0238ae2857b0c1415e4b09872e0eca57ac5a70b5246324e1c9c30a150996322826d04ca4e02571c0451f812b5612689fa87d7263c1f5461da9ce09aa11fc23f2a8904e60a181410272421230ac6250c3a18546f54ad184120d3c18b425984aa096418b4acf8fe2480a4a7c94f1fb6032c7b84acb95962b3c06b80d11e692b3e7bb80cb1fb92b2e06980db019a3cf2100c20106392ab60a3813b201d2a8602680df00fd2a569ef93db1fdd253e06980cd1e71171619585c49217242c4a78bd514012a4e0cf850e828b05040a2409384e2024c16349ffa0b227fc8084a6b819e3f7220cc053083201fa52bc703242129060a081cc945718643068b5a9443033c06a8f34828b051409c908a816f02dc3b292e2942704ec0a490129343066cae740e581ca26824ffd01d0f3a41824fdc4171bfd27de15282a91f6927d607584b48f3b03e43ce49f3865632d2498c5730ade2aaa493c931124d27c62d087190e2e1d024f7c19d092927ae192823293d30e1c1c48b8293cb1904327846a93c7035c3a487652acd27767bc8189217927660f183110d91274e02480451fb12746125824d048245924e5c3050616454202bc05714e5272646a931a938706ac282498184a208ba3eec0df2a9a099c42d4779980a30f41c48b6e86fb061cb4b83570ef21f741be403d82720cac01e956b068d22be9b380328fcf0c94a0f4211861a52ac457855f106e1b8439f866b0fce019c108806900ca14cc029804d009e0e3c33e871d04d247cc99e816305ca1aec363850b1302270c37586d1243e17bc1e38457092215b4ba9887f10fa1fa455685990c2236524e1c9a92ea226ea4c0c97d2ea226023f3c38f295622bc41b86e10cd6244c2f087e70bde114434d80330c9a05cc1b145878976161a457d4ab0e7e22bc9048562915f0e3c45749b5897623924d6c18f1e8522be33586e1291626b439f963d004a52ac2b18595115d26b6a55873f1b75237e2b8938f11dd13961b0836309ca1aec32696a8906f0e3ca4547fd885219f446f88ee8f831cec5538aab14aa2a843fe887f0fd220243e08a3f03c61844552883715261864551866b14522a1241bc8a5071e289a3fec8a512ce1cb4549854709b3495c99584d907320b6c8e847c18da60cfc37b8aa10c221c345528517162d15860c381891e8914fe15387c0869704f41a545018ac220dc02a871505e60b9433e89b511021fe4417853f140e297432f89ad0cd60834a55873f14ae14043fe8a4e8a7f015441b81d1136a220441787f90cfa15841798a170cbe1cfc13589c30cd6083429f8a7f0ffb127c34b82830ffa4e0229fc9c3295619ac02a883703a226d44408561142e13bc43e91db0a7e058c17888eb0f5a1aec17982f5041a285c9c0889508c24b9c035864d145e26cc30296a1157d270e02a883703a2158435d922915721834aaa8abe936b20dc02a84ef295226c64838a5c8ac31acc02a81f3106e083c2b0493b8ae22a4a2b0c9ad03a22ae44838881107624ec2b089b114fd24ee0e88907110209ac4da8a7f114e2a9c49d8a8c936b20ec4d8c663151926b652c861914b920de41b873b14c120de41b89a58e762b1a41bc05503a61cec54847fd878e1112280c6eb0abe294452a86d109ab12ec2b888e92e8d0156178805514d6293453884d514e613bc17986c70d661cec53a883710fe18643f48a6d0cd614044538a690ffa2992280c2f114e2135453986bb0c3229b43358611017a1acc98b405585e2015426ac2f1149a140453a86f709de135443691cd24bd135617889a514d6)) (q (ReplayFast.packedGroup 6 0x42c2310cf991f3e0cac7af44e381a603347a0411584f20a647438335175a2f8c08a9145231642c46a5813b0c42138a1f4ca7314920da450c4365a3ee0d941f4862d1d2a58cc2a8d65d18a90fa674a862d0e8252ac1b2871b086e165450885510d621b1c35c87270c7e25d418a83e9189118b61b28741075a19cc37286b10b2a23ca242d149031a41e21b2ce950e8210dc1b283b3090a18b42ca80c72406284420d94248c5b3c1449044858e821b943588484880300645498401110220bc34b862d0cb2215c52c4401aea6259c54d436586ca10dc3a094ab1d8258cc0d889c1072606b4b0385512a96248476186b10d7231543938a930c7e126420d840107d23a242b98ec58eaa2a6a761d3fd29ea1c1c4814ec18dca19cc35883a7036223ca75fca09070e281a75ec6f50dee294a65cc65b0cbe2862333cac90cce286a5f7ccb917dd3aee07593fa9d7325a43954eb79f323d7c1968f889d6b3ad47c7828522993ad6141827f1f013aa675480d9019a3fc2754d11f019e3f7a08ad18122b209fc08a4e89864a507c7444ea7a1660cbc8be4115a14a45cc831811522b12b560a58ad49d4704f48454bad975a14642898bc4975b2edc28b8bac92eb240c625897506a5248649094249bd705246f54e719ce2063c8a24ea1831a41d274dccef04ee07bc18c4e958b2a39da748ca3b06da29921e2c41f08360f12745c657011e33ba163c22d058d3a267d791b50bd64582743c2531b9132466488dfc9d0b0dec56c4e8386e2390a740c37106ee28da73fc38715f5285650a8d5293bf29cc4ef8ac49cfb46ac8d485a922692f8e5f18b87173607445ef4e159a522fa45ea8cce91e71c6c2a88e770c9623cca0b45458cfa47e42a244e1a11a44f427091449acb19f4ba844e9897213a26a7cd4f1aca145c2898d8c818b3854062908c9cef39f473b85a50b4e46f273ed1452292168c8a04e7ba24209fc8854e77a38216a48e148f391e63172101c2030629384e02c90fb2016384c8584e73827602da02cc1490b5243dc02c90069ce33eb4aef90fa9cdf596c0d8933484030d3c1004e6997d20e246944a939cd22b1a2cec59d15261cda46cc6510d8a23649344e6d97da4b146964185a1d6419c0c28fa284030bcc1004e35a01246248cf91791a4a42ba70cd1151a4a3f826eece19154d34466ee8d1103a232da4efc9df15912eae5d582a505523f2a5d5cfd1054e43224fbc9f720860a9c7dc496597562594672486390c638d2734ce69152139ae1c781be9cd329d40e98a6097c337445f08dd49ccf10440024e638c9e21a49334e61809a014c2484e5d978220c272dc42d056e0c1a184d08d206a442c184912c9cb30fe40194e5786560b2a72acfc1054e420a729d54d2b620712728cb830ae22e3a727c6031891234e46991de9c174d4c7054de782de379a1f5c14107d50e0604b838083af08f40eb4a2b81ce28aa279c4f302552f5e20a8bd694270504509442f885e5cb21e8c5cd07a1118e2cb84628ec310d43b043278d4e0c9a156c67f055916fe02485be91971c0c46548a983c622a21fec1e307f906060c08e269c9b070cb12810300652246025804520090c2618488909c93036406d918699bf012c66f4e47aa8606f2721ca17141207445034bcb9796390a722c4c10a1d390e83888912159390637b8a349c7f1aacb7b4e3982ba14cc034807d11a11e5e13587971af50b5e06780bb259e0b5a71bc94f1f223fcc1b391209c6b124409584f0967b4b5c719412b8c9e04aa123cb3d048d38ce2cd84909c63000ca704e2f86560ca484a4e2d885a58fc2474e2b9fc24fdc7bd4e25885a56a2710c6912e6a57525a8c0cd01b23fca258c4b112da2d426a5c6771a9634ac1c28cd09a9719dc5f548eb91d6233a556caad1a95387e0e88cac97b3558c5ec954c9c3b448c34a9142966742d434a90ba956b2ad406d80d923112ad689180dd228525c682790612866411249dcb33225124c649d8ab512622a7a49dc971126224ea70dd0ff0306452270cca5503a229a26a6cd4d206a060c80f4d4d831a353270bd0530d2a41ca70ac14702764282280c3170a020c6a709c13b00b138460c18e8e9c1726cc11b82f306310beeaae82fb03de0a6246bc25511ad3826ae88c549b5b41741819040831736b434a818b193d381ea2486969c0b244c9b4811e91af235c10c4e03805207ac42d4dffa3e64ccc1b14d4b9cd6352a6d8c0fd02f928aea729438944328ac2fc494f9442253a61fcc3f203a36c485d4c3f987e36c40c08f52987f30fc8184ded90d60c7a6f5cb172539379e0b982f7006537960c690709b7b36f48984dc983d608ba166c2cd25c135ce21695d49a87350c82583032071288606c8a20952b06447b54a6b952a29aa29fc0cf0a7d043635d810c979745745e5907086cf020c05b433586ce0cd46b991829b7f060c7ea418ba0e2062c7d54dbd9f3a062c8304d7d9afa44826ddcdbb031a063c7a54dbb9ee20644813446d885a19c42364cb5827a3492219c08b015d0ede32283b6813310cc04c40b185e202c2651cca3030632d20f6d21103da0c726d6cdad2241337e02390aa859b337c16681811e9536c60bf818b1ed536b67c8818b20a1119e320864f08cd3696320864f08dd235e46b831a915f522c48988ae91af235c18b4d9da282063c7d54d7d831e3e426b9c2ab22cd) (q (ReplayFast.packedGroup 6 0x146402cc513153500f64b6803d0e0e48144938e6b06d2395a01ec44f01d6240c4fa93ad015e106c24c80270c7e504408f4011801a39dc3a083650022270402c803d019624c201ece77236e45248e1818f1d8600f202cc9c11cee52ac20f83e107ba3b0c3838671006207ec62a8727071e24c435991c3267a3b5410b828522c500460068e770e820d9407594bd0ebe56c437294130d66004424291b7238600f683c84cd002b084c54640119262249c750836b1a9e367ca52400d8e821c5c0068011074e0eb473e8015035e06d4244848d090e322443c8ca31da201b42d480db216243ec08b91a0802b004400683a7075a00540dd9543016d0056008800d074e39f41d6874102c606ac76080c5008a00f4565846d0cb2367462a80590ce639c42d48413211a44b4195824d00290166a0894f4807b00441b281ab001a0eb41d38e7d0e8252ac38b808b109a03a4ad880ad1c4a058402c82df05b20a4c1458e8907a6106490f8e95007a352c7508519176100f67608e7d007a1384184403d807a23d43c6878f0eca1dcc05d862d054616a46a585171795016614788d6802300343a094ab0e2e11e423a847f090203bc06683a7010600440dd9543075a01648a290bf226a442c7bd82bd206a263c142837c80b32d7c651889109c60fac58b929d082e102c8dd40118e2e52ac23a847f01de0e9c04180cd090211e4448856d03560eb40628b1700b2058c38b80cd1122004405280cb9d863152052cb17018a1c5c06684e3093623d43c9952b0196045421f80a50002105c6f54115a84a148c49084031f4e4004151858c81970b3ca5582d90dca19cc5d692211a9e1a1420040119566004202cd1451fc244d48968f7b01960162066c0ef0a5d021e09f8ea8810709541448e9724520b8c0f395f480b301641958417002901667ac9081006a38aa00ac2cb131a1d243b4800327b10046197862101a60cbc3108035039a00543c8900300223fe200ac3670c4100461269418801b00349e98011035606d40db8a6b1d8239f4a4982a91a9a02ec3b387650f121e3400a90bf206a0d5c043816c802b290402c907480231d040068011035e06e424480c710f20ecc73e80151a9a328c0ab95630e0e048a00ac01500db42fc270835714cd00569e98e4911ea1e343be80150b5242b487b89e3237100563bb89b3048500463a0800d27a652ac53583e71d82011400881bb1c320e4c1d29141228a42fc062912d1b7e4f7412489b30eca2b8caf140118e82003476094ab07ce29ac9e981b11cfa0aa405d876906420d94006818d031e00442d48d9d109a41c2008d075109a3eb2006c741295611e423a847f090200340d581b70766524c0a88d4d00220a5c00a8ed51bbe052471b82d111e5005614b8eb51dad0046a5587171d661b943558e4e801b120423c800d228a42347f0912109c244f4067840900221e0c00a806c801b120423f847508f21d0438b8b51010606ec00683931a9a328c0e48eb31db619cca0982992986048c1338079045e3492041c1b10766020c2a883650e8211d423f81b10766384c240884d01d656c4ab08de31d0e3a8419a8bac81070d943a0847508fe06c41d98e1309022d4447a878d0eca0334041829702923b5471b88f30f7a0aa4ab38fa0819b0d943a0847508fe06c41d98e13090252ac42680eb1d8e0334ad886711bc60452109c517150505460a894ab0e2e095c76d8e7b2bba084a76dcc2d1d653b5e66f8a169d6703ac75995e09dab285c28b8a0c9c2752ac38b82571c2639ec8e482132b7625fa73dd4ab28260102709c08b01d630b40554cdf8c3217e2121ccdf237a42c48dd915f0276101c01c824325390f9e9e98a6b1d82384c73e82a901761da43b2878d11ea0c868a2908d027e0f9c88a8e7b0642504c9144e7ba21639ec12182d691eb23d40e64e1383620e4c1d28e129d53052c8424e73807600e488244339d52447c7ef912b211632d4889432f828e04ec84f40839f5a42c480580831ce503de19791aa819b03ac219941312e902de7608d4d016e42fc8a0912d206a021c068940d01ed02de06680b700b2021c87d40b7819a02dc02c814723413b4e0e88a1c9d833b048054c8999125532768cfab233a43dc8a090ad01a6045a297c52f19123ace999845e9cdf36e43aa4e19830643ec2d490f69b7f34948468e19225934966df81831a49003647a800c9a4b438483f90d71a4a4332708ce111d651dde8a28777065f42c4197917a8eef42c43bb90fa9c570c0c56a4e13818a384c85f9141228a42348968fe10826092469293dd222a1da44d995db15c700e4885400d96a207343c687650efa2b8c05b93dd001a43ec879954920fd2b8e7ea900b1f9240144f1c0f92a911d7e07e808b2c6605f41c7933529e91966062865922823dec8a28fe115c644b42098035049a278a052ce2b09c607343c7875f016e02947a0484d836203f4045817d106e1fc4763884d118653d499a8744909b03f4aef93fb1cde2132763c47f2c66498475d4cf998b633e2760d0070b523f82750cea122893a5641b891300653a261d98161101d395ea5289608c433cfc7af8621019a0b2c97149c19f623eb42d28f7a91eb052409d90b091e7253c71b81cd0f1a1d9405d82831e8119660628acb039a1e343b286590b5242b48038e57233919667d69567201518b68d0907511ea) (ReplayFast.packedGroup 6 0xdd43428b3916c22bec25e857525ba0e2c78484ce8ecf0dd45a246cb83ba162436581e183c20b6a365cdfd0c2237ec2348770899f1b2c43f40ff8dea03fa1ccc76710d20e641bc84cf18721f163088c3687331204008838f0eee0de4622861118850b6e1c7925707320b6c3e2486986f24b923e2d1d126091e9e36686d918711d9e2408589002207740f084690ece1f12116cd9b0f4e2ef20f0c38f0b120774b1281e1018e0e64b57822d02e639341fd8ace8ecf12040ee8589002211a443487670d9a0cf4448c37b06f22ba23b3c38f0eee1d9a434c869099e0de463244cf89a20cf2234c38f2c4a1a242f1927f240e4cf423486bb05ee133c6f34869871e1ddc1bc8c448fa71b3492447c586f20dec56e47a78e5a32723bbc58108111dc6633837516c91d9e1bd837915bd1d7e34582c88c5b0b844e346059b2e18646c944cf8c060f04928948d052e0b7c117860488d3558c9fd80730611116e2c496fb0eee585a21cc61919b9100664e8d5903a6365a1c6c1fb28d50cee58d81d115d909f665e8dd2820735b40e88c8e8023120439f801081ff1bac37b8ca48023120439e838d01fe1204696827d2d86338c680858903ba378c1c98b91161e5bec081833b086e18e400884011aed0cee4b78d0d12fe12f42ba87f12e0a19a213ec38d01fe12046968ba10676340413e8435817a0c563088d2884fb12ac2168cf30d0a1bd44b785890bc61a242c792ab07c60fd463c8315071634342ba8d2904fa324a19dcd2d174233cc6718d010972197463c838b1a521b4428a94a90c32220443f8d1f0f521fa440484cf10960f1c607936d03c62c3c2fa82d104be0284b9840ff89021cf41c6848101fe0774648833b2d86031c2c484350ad2378c1c995e110d20dbc73f4435867610dc00887a70803171cb3a42c784da0b1a008c50d07f6014c1c98b91113a09b4008433b818e16249448639086a10e40ee8393172225fc72640ff89020e3407f84ab067632443af85890b8e47dcb03816302ea222c485889081ff0e3407f8401111632440b386590d0a1f143b8862c81ff12041c681dd192203fc32c888b0b1239841b5876708d2116c44d9475098e00a40b188950fa511a60f192ed24be22043d6883b0d0a098c3af8a15117602d4ab193c9056a0b3c16888d7052e07cc107866308d1235e5ae822115f522ee6e384912c462c72234ccc503a237c207fc5890d12526473084370bc6123c05f83f5062a0fec648888b01fd0c562ad947504de56c423440ff8b1210dc06188710d12178c3af871b2ac622440b193f10d621b1c35c856101fe112c18a48918cb21a141318e1510ae4f8468486d124ba0dac30c84b910fe1d9c1b78cc50fd221aca148afa91174b0c736487986d60dbc5734871913a1f92434c1c329264ba23e9cbd51c2a186466244018802374219dc33b0cb22fb219dc86904c610043e98db719a639b419d88dc8fa707443e2440197ba375219dc7d31046059c19d84011aad1f166538cd3171a32cc1c487c490d336cc6fe8be91ba239a43e2c1670f890e36240873d071a0dcc1bd837916223044426cd2b0c321e269b68d208eef040c0be438d89020dcc3bb838d18da339c67b83df07162e54b618b911116335a1c6c5890dea121419e924918de33a468588732eb612e428a87e9102220241c586190e1a0e345cb8d070656078c0638a2909da0f8c6d4477789021ddc6368ce707be0e2c5ca8de306f62c0a3bbc1dd0b121bd4242837b249221cc3bb88110726378c28696fb161a2c041f1812509721454276477786f20dec37a887310da1fa48e6925f1a9608cc3bb838b11fa2e4c2cc8619078e4d1c5f1477797de31ac2cc8619078e5a7a1cfc39f19c11dae37586f519fd121636b86cd19e10e362428c071a160e3467447699c3e37123b3cbfd03a2318a3afc8ff1b1519665c681d117d118b60e88db28c431bac2ab458d83a62e3a2a8c0b5024a0712297cb4f1ac1138e69d81d118fd13861b58c46891321f43a591d8890f0dac6314485897a15d419e93390db23032240c43101f511d625e8429121d10c623a873b086111d613580ed086211d41ce96dd1ae911d613580ed19d60dcc6bc446d8cea30b42354431886235ea22fc595081110c63cb843113b619f41c78dd926d2058c6ad97511acd113e216876a88631e5c3a0821104d6376477e440b8ada0e0c204c17728fe22ea200c4bd1a2d0f9e44e8bc887c306ec24081be86fb23a4ba84367871e21e20c0c1811d610d9671d8eb08303060474641058d760412165c6c30d6e0b2a190c9351efa06347ab4309987a0702165c6c510d20d62142c0cf1969090e15482ab22d108fe76d845f07de096a109cdc102ce34620e6cde30d224ccc16441b78e36190c32584312c8d06d65098145206506be00283c713c905b663089d9052d054658685171605045e678851719cd04568388305233903be07785190a2630e2077cc210a2e30aa066c305065208fa065d0c10b4642ea062c047008a3f1a05dd1571f3a17ac8d3400d801a1abc32087270e8102de438831a815f022c6d8400d801a1d0413580ed29563bf2052d5430635020e66d8d4703a23202036c3ad063100f61d988fb06a5004611695f4801b0d943a0800d002200f4651893100d900f673b806d12623534aa1803d1cd6504c493836b1cad01b670d91c3002a)))) (q (q (ReplayFast.packedGroup 6 0x4668189089226e214489f81190efd1d1e0c3902682331dcc08c46ff9916060c0c78f6a8dc707947014665861e58022f6c1110bd9196632c8183031a407232cd0bb030e40c2324ca3101dd18163938c550d66022c1af817c8a97178cae3810b0a96232c1c086fe825f048c09093b9025d17b6134867318b6317432b409d81d2027423245cf883657122c9c671089d13ae5e0894889c315cc3248966886b30a405e81d317f1101e6118c0703a62fca1bccd6b03a632ba1a0ccd503a231f20a8cb2710fd03be077873b01de0d040a88c39072e5b743e24151868203bc27083972dba1d9c1cb96dd06f20e5cb6e859f02a2102420385170b42184421a8c4289c3167c1cb96dd26fa1aec99e842b8ece0de61bc83bf8c220dcc05e437986e630321a0c0ef077e0e5cb6e842b06f20d02215c77706f2167c1cb96dd08124df437481510b4210ac28b869b086b15bc2948d22885737446678df70e260b9c2ed85ed1b150efe077859f072e5b749be86bb267a0e7e1bc836b08690df64d9920b26a60a5cabd83b2864f145c11dc6d3109505462408739077d03be07781510ee208ec56e832706de3012193cc390422186461a423b899e0e7c11d837512da2cdc59786d30cfa5d4c43f887d0fd249e41a28b1e847716542048375166e2bc458f422d8dd61b3411d415181de08b43b884cf02a20df42b986f5064e12f42708bc10a2e10aa193c32706fb0dac1ba85730dea13ac25e8bc1100a173c59486f50ae612f45e0885d10621c4428b86d306f913ae5a18b050422337a270c6f50e2219f46b288d702c608441c7836118ae0b949f384d518550c9e4b3832710fd121e3b48d0682a315cc2ca8409142223cc1ba836b02a22bfc5858b0c885720c42d681831ac9101e631837b15c90df62d6870d03060bfc1be43c986e63a12116c0ef0ee20c34116839f861a05fa116c593182105fe2c983c882cb0c0443f41138cb22e82077c891022610b4267839f045a25040778165080e19f40bf44078b42249c6188c0516de1de40b3876311c905fe0bf84070d3e1dac37587cb0039101e2b8872b10fe21f43f4927911f61b4c1a2836b19cd0d162b8851909764e5cb56948082ff0dac67b416582221c5c33a826924fe0844903921f0cf2058c30285711d7221f493c93971ac218446af40ef890e15cc33e896710fe220c3f4874d02ca03bc1938d65121a16b446b8c0302fe0e6a193c7e9080e308c47a8c4482cb259c43f880910221fa433e85730dea22ec2e785170da61c343118611068a138425e8d65262a5d1c0b2842b064d13861b58ce8890f15cc08887170cea09a493f8211240e487c33c81631d7221fc43e87e924f2213c203c4070b9e310430c8c44880f273c6b6422d873e224426786651bc6101c1168571090e30e461d86eb0f4e08ea243c89b0da61bac11d836b1a01101e33e896710fa49e4203848709c236e44868c0e89c3301c1b984e0890f303424386e31889101e4b388830e9a21fc40488110cfa15cc37a837909c2121c25e8d65262a4f9428b8dd70da65d1c27581650856101c386813d0c220c9a332c39f1122044c26787470cfa481c0b1866510f2359462386cd0449199633e88791aca31121cfc1130b2a28443b84113899e22440898665073e168447e836b124e30e46188c150a825d4a47ec5a1294a1dac67b8cd70a824a621cfc5730b4219f44b388830e9a0e7c46b85171bae2c2c600890d182d235e606890d18890e7e4b3887f101219f42b9839f0a2e1b4c4258b0b06d631a21cfc36b073e342a332c5a10cca114e339838f0ac656f499e41139122133c2ca92090ee2235c0898c39180a07445f8411391fa0dac339920919ce1464089861919f61b842298c6c91fb482447dc36b19fd235e2d0852911ae23ce07788f30ae6259c30c8b0b10fe306460988f589722c9a479cc2b127e306a46bc5731176145c796836b0a2e15cc37a871112ce2c2c43f8cd509720c0245dc96710fe1fa42e7836b19e1226e67f836d1b65121e2438d2891231dc444884cf0b42353c44d8c1118ca30bc0e98bfe913719cc1b58d2b19ea18640898d210dc2114c63d4891861a1dc633284ce8e8f133c2d08de30cea1c74134838f240e487c1af816312d249643b885650e8d08b66188d99288e08b443648798dea15cc395887f0fd2173c1bc97511add21a615382d6903b1ddc43c8c0e8eef0dd41b58379161d1506440887d0a82220a270c4e11a191dc62d08379124e30c440e92988e8f329c6d78c4d178d08b68e6822c8c7f22443b845f18c7e17c2204c38f08111be60d089ee8d9716544884545897a151226bd63b0306063c7b244cf89021cfc1df4469837e48142b043bf89021cf40f0c481002207841c7858903ba5894489923304ea09cc01986510c9a1914178933d0a9e4dd438e833108d21c143a384d7077e4e0437c446987f6181a1ccc5db0d061eea0f0c01109020e640f086cb071e1ddc979838f0eee07742c48469099e1d9e6558c62899f16240ee838f0eee11a497584cf240e058c34d975106830d046d9469b9ba218446e6446981fe0e3cb1288d90d1211a42678c3b18c62ff45bc8c4715ce15d4ba6838b0cfa197c12f82d111023c24156861923a61eec3558c59084e307441b89130d35133e07f84cf178e2e345e88be9097a15d4ba682e70da65c02267c38f0ece) (ReplayFast.packedGroup 6 0x1c2cb6443cf882a105c20891b280171e3c3f187910eae002c1e743d3871e0ecc1e4cc4b1bfe56c41349560873f1c2c96341f1a1062144812411f80e20e3c3e580ef03e2244c1cf812f023e1aec03c8073260a4cf4171439f80e20e3c4898837003e1f2cb1286490e82170c077856102e600cc1e4801f0ac2069c32487410a5a007c2b080ef00e20e3c48988370f9658940b98e5883e301c40f8817302de007c3e5838f2c4a03bc32487410b8620dc019839f07930fe4283439f80e207c43e5838f034e0e7c1af864d0caa12521cfc6490f96007c3a085c300e207c4077838f02e6589441b86bb10590b3688c8fdb223e0f4c02295a483e3007c3e58071071e0b340df40718c921d042e1801f0f9603bc038839f009e04cc09883c92cf61dcc1d380e905b20a3c145880f03820224ab18bbf07e655f490592310ec207c23b9c0ef073e04cc1e4967b240a04c402786490e82170c00f87cb08560ecc0d985690286168421f87728e8f1d1c85a477394d623cc0ea86590f2610543f743cf8eae0f3c02480451fcd104e209913f081e44da209c413081a44e2215c3a518960d4c0e0825701121f74abe84c087d71c2c89f43d38e16447a0a1c3eb131e050a166d205059a1a5461f41ff83fe01fa1e4c39f009e01c40778131003e48142b081a9007a203c1f9801f073e48142b081a70c9214b43a0439f8c921d042e187cb01de5d14085410d902a20b4086803282170e7c21540a9903a1ddc1e440718c921d040778569177e01c2043c149010d01c640e839f0791007e32485cb07621d043928723003e01c422e89f527e654dcaf094bd00fa0a64014957e80e3007c2e583a903b61f2c077856308c2115405488371bfe244c04595b300e24cf2054c01f0b9603bc32487cb0e821c9439183b1015204cc0ce87170216044417d83d2821755e446d8491025613fa054c01f0b9619243a0856308c24b3407786490b961d0438b801f0f960ea40ed8e5302221c8c3b98563015205f40858703032e376c3cb87630d031a043cb47738b9603bc32487cb0e82007c2b18461265a4b343e583a9038a19242e58797018e1a043b1c5ff0df330ac6328c0d188a240429c8bfa8d030dac05e86111a9633c463b8d2b0e66342a2ffc6110869096e15f80c707e60a341f7825b15410f4e27f8490803f172c3e580ef003e06541e9883702de05cc2ff85630542115c2838053098117fe32485cb0e820f4c108801f032a1c941d481d90f9603bc2b183b72df2526c28343b7876e11ac1af88070d761b1c65d44c18ec200ca1e9c01f032a065c32485cb0e821c8c392871707520ec43e580ef07a6158c22684570542141ca6d84c107c60ffc67c91f12b6e4b34374825d0bfe1f143408e008bff0dac05e85ff0c22352a2ffc0bd0d024a8a2a5c61919d90a8621182a0898325fc2f782170f2e05fc3b1836f1d6a300c28c8c0c87a7007c0cb83b10f960f4c62d8c5d09290f4e3e583a907a60ec4b9b43d3803e058c32485cb0f2e243c0bf876306de300c60389b518210f1611b87030bfe152a0c2cd4b1232168c47e401f8c92172c3a083a907620ebc3e580ef28fe007c0998563030a084441b9207252a0d8c4578361100e30cc32682750982232c92c825b0fea0f4c1e283b6830b172c00f819d07521f2ca3f81db030a142e9ae88d0830b03bc00f86490b961e5c2b1819d0e821c8c39283a907621f2c285844d08ae1be40c282c3292205fc3b1836f10960c923b1cad915b62b940e98ad682ff0dd43b9836b260205fa37cd47f0266204c38b91f12b5e099c17d8831102a13fc3d54185803e067490283a907620ebc2e587cb0c92243c0c2904d11ea1be41ba876315991be642782d116d1142e00f85cb0ac606743e583070f960ea400f92050c92172c3cb86f90762142c48746f9830a24842d188ec8a17316c62e86f8803f0ea43e5947f0c92172c3a081d901de07142b1801f115e0d8428584c10d761dfe23e850e803f1f2c2e581d903b60ebc1d494fd0ac6071432487410e461c941d8877f26ba007cb7c96f08eff03bc3cb81c50a0e11f448880c7121e0614b78949b083249f449085a30efe2d543b94921a0c6061c873490f921e08ca488d1f1052e0edca4d820b0831243e1b78375124523f648c88fd0cfa30944f4849f19b123b687281891f391a0633e925d110221f441e91db0d020dac47681d111ba3112476cbfb17ee183c5fc4681817a1a0430688ec91ff0dac5ac8c7291fb259424f891891f709dc15f48f586d60dbc42748f39666061c59d48bb811622ea2aec24d048215720a1d12b0286051c81948e5936648dc92a48d79c2e063470e48bb92fe205c099817c91371694837484b90963042448c3210b4e168c7bc8191206521e62d4818d20ed213e5748ae10ae22b7a425c571180d20c60e281332b5a00ca3e5c59b01dd19961d98c4b0cca56c23e2ce0117b648ea3dac26b18a62fd40e88c088f4f2cfc842477f993627fc0c38a94817702ec3da82328ef34fec31695de8ee70dac1ba8aea8ee332fc4d646dd8dba40a23b5c2bd031a063c7a683031e8d1996332933c8ed340c4185910682ff0dd41b5817f16022c342c38b048ec71d8c4d98bab030e27da3b1c76305521d9e4e5903b060641523b1c763060a0c0c7d947639f9e061c7db450b84220d8c1b083b70d761b1cb7c949b0a15)) (q (ReplayFast.packedGroup 6 0x16142ea85250a4e5744094c3a72c4a203a08cc0470f1a1e443be8e310ead0376a0b93be803f03bc2c2800b0baa4ee46a680ef0b0a002c2ea93b90b42136c00f838f074a06a40d6967b027229ac0798c9f03aa1e343be94e1043d01067f09115211a44b41429120803f03bc2c2800b0baa149c9dc85a109b60ecc00b967b00e203cc0999563087e327c724801f2d62379200fc7ff10061e043ca94e103aa050480a40178c360f22005c0ef0f96007c00586490b8e1d040ad80dd0082005c1d3897f0e4a158ca7a8797089a115c19087b90232108c299813103865bec2418d4b2746473c30c86111bde15c46e1411980161f2c00f85c701de056c06e8041074e046408fc0a703850466077800b0b8e19243a0815b0f96007c06e8041074e53d43dc856308ae005cb12897f026604c40be8095259a4fbc25482dd121d03760778561240a4ee4065c1bd014f11f428340418016171c324874102b6007ca7a8dbb0f96158c22b801712fe029c1c983a501964d749668041042a1dac5b940cb803e03bc00585c70c921d04391815b0f961c9400b94f50642029c0d6894f074a06a409c83930f2e158c22b8b7f1b7611344bf871709b6141ca6d83c5164a0ffc23d92cd2e92571c32b82470c2603cc13b874904f21df4a5c81291caa16940c69012814f53d407783b3014e070c23e81190a0d029e1d987b901de04c4a1881a7007a0b0c487401781de002c2e3815b003e1f2c1c788371226589423481730066158c22b87608017005c005873f0ac606bc065801f0f96029c1d380dd27721ee439287170c9203bc72d932d1a96184405e836b08690376005801f002e1f2c06580a7074e11a4b12873f0e4a03bc108883712264a940b9881500660374b71876081bb244cb128717076e1fb4b7c83bd0262143c0e186bb056e4cf448b40cb8016007c00b87cb014e0e9c23486490196037490280fd12a9037639f81b48197002c00f80170f96029c1d384692c4a1cfc0778211106e244c0b98033102a5d5406e40a7802e002c39f801f0f96192408f82190ac21bfc9dc8797014e277406585a304b706247be4219802e007c10c93b904631dc434a8dba8433007c005811f0f96005c39f864929ea06d63b888910f2d047e00b800b0e7e007c3e580ef04220e3c41b89132c4a0ecc234930702e6205401980dd02be5be43b040dd8ee21c9444880dd077a270c381861c81bb0edc2b1401780161cfc39187250e2e007c3e5864901de005c1d683a701d20374038954d0112558c08882d9051e0a2cabe85f7057e487c10c81bf240a1e5c9058659036a047a10cc00b0e461c9400b80e901de1f2c00f83a70c92037403880892afa553414785f705b21c5cab1828b243e044415f82df075a1cfc4bf80af04621e5c08f81b516ee1d8a0dac5a70ec60dac0c680bd20da17ec824411f857a1d8a06ed62501d220dc4898dff0116262c260401780161cfc00b80dd0233057c9ae835281bb005c9dc801f00161c9401b873f0f96192406e86590f2e23cc2d388d681bb007c00583b3035a03bc3928037002e59ec08487230e2e1f2c431408381165564055401781de007c0058725006e1cfc38b87cb0c9203741c983a5023e09e408881190a0e5d140298083015e06f405f80c3057e0fe4ab1957d051a099c1f7843f079e096c0198797026e03cc00b81cb014e060c86190cb21ba0c0c3d240a78b4e16a40c190fc802f0f3c4e88b671c3a24ec00b908922220fac05340179ce612942d180610ea644e488487df0f32005a041c0ef0f96007c005872502325d14283811f022203741d2871712ba020c12d81bc8107007c06e83a502861f2c07781190a0e014c0058725006e047c13c83930706026c39f87230e2e192426d897f117606b4b3d83c50dd229ac079813f078e11844c589d1010605fc14a818d113638d20bfc433028a168c9078fdd12f20b5a041c64901de136c13587b50106235c32e817f03aa1e3441385770af24eac920925e82ff24ec1828b3a827f29ac0a1879713a20f3c09f82950866168c0a2d08f224644bc88b82851fc504fe5928b470eb21e0c0948fc5212e16fc849411f81ba0e0c00f800b0e4a00dc39f87230f961924aa68119037a058cb3d95df01fa1184b4c879702fe235c37c88f5080e30444da8c028233037400f800b0e4a00dc3e58649240a06a432c873f0f2e0a5447940dd81de007c0058725006e1cfc3e5864909b658941d980712a9a037c044956304f255f499694c3023e06fc966897f2cf652543cb80f3079e52cc33082cd027e086455a81cb01ba1da408c40dd81ba168c88f413f839205140da813f20190b36125910115ea0634827421984320a541668049008e424a166c7570f6606344b842958b4e21e210ccb670eb21d4c3c1879903e204a4806891b2101047e0998131034e10aa038c1c3038204ccb3d403784220e3c33283b3189637fa005c01f0f96192407787410b8601c41c79625023e00dc0998131001603a441b8dff2b62022c99e880f00660fc4918400b8e82170c01b85a100160f4a01bc38f2c4a070c693954d267a20dc35d881680170e3c26d8131240a002c99e829507661acc29d830e80175244aa68a6b038256c4aef8075189610fc2308219028617a41e7800b006e00ec82b906b073e40b2005c3cf13a229ac00581d513a60b3434a913f2252) (q (ReplayFast.packedGroup 6 0x32604e964681672d4c71790a0815b094c0b5403d82262fb201bce631816234a00fc037003e3dca01bc183031e3d9a00fc189216d002e3768ccc8007002c07791e301de002c8ef801f0762007c0cb800b000203bc2c881d903b6000c150935d11aa1242001c00b006e0004077801f032a1644ba181970006141c2e7803d18b6526201ec01f001603bc01b9743032a16442838723097e142438187252c4605dc510836f06ea2f6c606401f8006002c01b94f501de5d0c00f803d07a21dc4000935d2ab216441d396251cc61ee41d683210e461c940bb854d02ea05c432487970b4e02b430484b7167a0df40d380b309f204e41e6879701de136c20a855d0dba032496683d9076a12945b387490fd61df4ab781f1019a40ba064cd4b0f8a0dac24f8438816712fc38d8d630a1e01c40f782be815b164494482e2807b000c005803729ea007c1d387b901de16441d6974302ee00043248797007a148ca1292cd096e0fcc3e2850d1a96482c2bd88fe803f007c001800b006e53d46dd80ef2e860004aac940b0d2a1dc200fc00b01de00dc001859129ea0c8439187252e8605dc2a68001097e1c6c3248797007a25d400f83b3096e06a428394db00a655dc1fc847b2c460f9c32b826703ce07ac05685a51d6a2882056cb2516fe253c5ba82bd15aa10ca01ec8910ee100de00080368007002c077800301ce00f4933864f036d00f6001800b00021924abd855f0e81000e00080ef0016164432487412e86558ca908e63015a000caac93fb007902b690294f50379000e00580ef23be002c00086490e8203bc2c884090f2e5d0cb4482792ac61c8c39284db02e257349fd877900ea03241708c4b03520e4c17d81430a0e1e7cabb823516f60f3c09f8b2500061d243be80ad1c6a02cc844920f03e244a41428fdc8167063444d40ad9896558c14a817e807b06dc933400181de002ca3785910e36077400092130202190c325864f29ea02b401e80b30a4a149c2e6812903160774077800b0b221c6ca3784090e7e000490986430c96193c08094f5015a00f405985270a4a04a4b0383d90b9a05c432a85a109b6558ca9081c314d6154c1d282991a0a0bec09c81e50dce05041238bd70082087c08c81d4816717542398506807b002c38d80ef28de07742c880012426190c325864f020253d4056804f0262069c0d48553007a14942e6880f0166307c07881fe816703bca3781dd0ef20402056d6cd18a900f600580ef0b22000408094f503ba51bc2ea8ebb18a9005ea7a91d480031cfc2e1800101de002c2c884bf0a121c0c204810a8003002c07785c30b8e1cfc2c881dd28de168438d804f02664814731801724ce19642b086430caa192c21d843d094e06dcb66945d006601dc06482e1189608140f281e907b6050c37389d111e60f3c27f81d5170a1e343c887650eae0004afe8fba802f002c07785c30b8e1644a3781a7002e00f4abb8490807b077402780ef026206a4a378779007a203c212804f01de04c40ee81a928de1de401e83f3101d005e077800b0b221cfc20480a88017002ca7e8016813351fc457836307f2573a038c033102a31d2017ce611cb21242005c7cb0016005c01786490e82076c038809907520ec40ec80ef0a664d74034842307e610849d188d111ce38fc71681972ac61b941b3890f0d590266027819d0a1501c6077859b01de002c01786490e82005ca5583a9076201c40278195033a02b4a4d84911b52573cb778459083e1c9c04c83dd0d5600c4416407183b603bc283807107e61c9c3728671123e02ccae286ad1b8e065c1b3890e815b03bc005802f0c921d0400b83a907620ebc0ce80cb01ba571420d8da9015903760ce805d0e2e076c338842d09521c9c237814f0d561ac40e685050f4211ec11f40cb805e19243a0800b002e06541b3819d009e52ac02e871707520ec41d781db01de5cdc2488dc707fe0fcc3fa929f019604543e291a88197071c06586ad030a254a065c7972766591cae5824f0d020cd424f8b6a815b1c9c35586b10a09029e238963f17b25952038c6ab0d621422017c1dd002f03bc00b802f00e24ee490280838b36032a038c00b1a9a00bea7a80ef0b36005c0058c552c6603bc324802f0106378c75d84590ec201c41c7897f274608dc0d481ad074a0e9c0b18041031a087c82890472c560a147df4071ac665894053967b00e204cc261877e814f379c99e40838d561b943a0402f89563aea00fc1a7014d005e00580ef002e007c6a69205074e2aba00fc00b0106046c62a801701d24fec70482930516022c1d3801f0c921d04a558605005e3b3c71240838016020ca7a8c548107005cae8829301d24fec045801f00161924077874129561c9c35586b11386526c71240178016005c62a94f51945005e00f800b0c92005c6a687410242048c017802d004e01ec03c8073015a02aca5586e5042a037201bc6490e81005e045801f001619243a094ab006e005c0fd897f01061b94aac935d1d9e317ca8a9416802f0e3c1d9815f002d00de005801f0c921d04a55808b01de056c33986e5006e1aac35885c912fe22ec4e181b129360ecca5994170c5a317a0adc00b003e19243a080ef2bbe56c43388063006e1c9c35588bb0362271a00fc00b01de16142ea93b9003e31520a0c4f909e1007e0778585001617549dc801f1a9a) (ReplayFast.packedGroup 6 0x3561e58ab88177001c00485e30bc21874a6a8eb11e5616947988479000a1adc36181ff0a26133451183cb1cbe5c746d3405b87da014c028804f000e178c76c8f1b16fa056a004c73f00b6173400440a38bc617845564009800e00141e3846700b616842f185e51d623c9404285b92a3e29bc00484db1cea13cc09d80a3039e558c0c0955f0235028e09d8005081a02142f085e30c2a0462040c5e10bc653e2036c00706ca4fec08d405b80921adc361805b0b7a01b45a580a280db001c7988f2b0d6e1b0c2828f1b09ba177a02dc0070baa1cf42d094c70097160c0f04049800e00147958e5f099a07fa003c0070092014c010804d00ce00141e386c50c82179c03683af0762000c18c938118c254dc30f40078092012c0038053009e1adc36185e10bc632ec6d0879b1352267430789a2800f01b40248021000e54dc02d406d80da012202dc04900ca018c03380690ca21b140e680dd00b501b62f085e3117e22cc30788b6800f0124026800680b7152400d404b8c8e0124026864f00a616cc24c404980920ec40cc8049010201b435b86c50176044489d81ab075a07d40a58319045204bc05192b90096399c10f913b03d60214002803b0eae1e4494e81d50b4a079a024c08100da016c00283c70bc219042f380bb022201240aa8199030a048c1d788d901aa4e04914807d2bf2550c09f80a303fe1e6c30b950114464f5a06ac0bb0092016c040873b1d3e055446c83af022203040c2806d0d6e1b14114831901a9048e05d8111010201240608155030a06bc10d40d5825e08d2024c0bb022206ac0fa80d503320204036805b000a0f1c2f086410bce1cec0f2951d2702085c914814b00fa01e411c82fd030a550c9fe813f00920734498812283cb178410241ab833201b402d8f2707450666040806d00b61adc36185291dbe1074aa1850e830b0204036864f0d860852091c00500763be44fd8f2e8177016c03682770ac9020604080bb02221b142f085e7075e0c6c10b822681770204036805b0d6e191c3db8740810302ec09180810d8a17842f181850eda0c6c10c4185875a020205dc0810bc2179c9e086c5063e178c05d95d103ca091205dc05b00da020408886b70c8e4d2c3a040818ca217843208081053a06641024081810202ec0cc811100b62c243a040bb83e20206036805b0d6e191c040819902221d041d2873681031b1418f80810116091a036c0bb076201b4a63412b84422972036c06d08f202ec025818500b607f4002803b0d8a17842f3800305fa04ac18c93c1039a079c95481ab00262b52036c06d298d04ae1d680ba80db02ec362800300da0444095406d8006061405d86c50bc2179c14681cd278201b20c2c0bb030a0eb43b64185830a1b1413f4245875a0866a7794be830b1b142f085e70006048c9e0831e81770a0c145856d00b602ec0e38185093607f40d0873b29b63a7c07f84810cfa4eec395418585160a0c088805b017603040d786c30336549a05dc283051602ec08881f504320ecc0d8818484331784a8e820596ae086414a40bb80b60a2c141811101763b7c0ac955f00ee0a040c2c1cd298d02ee0888005078e1cec05d9507298e0a3c00192a9295a091417e85d68177191c00283c70ca21b142f0951d074a08141af94c7051e52b41228b5703ce0b2405d85a903090a562f085e314410a3602d94ad051908163288641053200141e385e104090a3ea8683a2851b06bc6ae428b8506044414581998d8a17842f38199042d0a2e362831f0006531a141c05b0aca165c3a0405b8b8e016a10ad3fd0ab1016e2e1805a83ff17842f18bb0833307fc18d405b8e7e172c02d412ba27601b202dc05b0b66066409585b3035e1adc36186c50d5e0d642b4419980b6048ca63405b80b616cc0cc805b298e19442d986c30d6e142436294ad24d21684008405b842a016a13fc31f075a53bca604215877202060f294c680b71b142f085e700b64f0418f83ad044d016e36186b70b661424323864f0d8a1af42f085e30bce1abc040831b03e2085403e805a83e31b1418d82268103004c0f8928d0b42001401d85e30bce525402480810eae1e440ea950684ef1abc16542478ca253ac625885a847f28ec51a81d3148d04ae122812a846b249c2588369294908a600285e11c5217ac764421f849a0904766421984fe0a0c707404b809608a46b442059d263c0483d85f883d70a7c00285e103d503560428e9901aa38320ffc005078e19042f382572701052e0a583bb1d59012e02580451c7907c642c94b483df558c27941eb9d2617ac70641e783ce3ab20f4d2c111164b2a0a5c14b02923a72024c049008e39920f3c18f1c450796a978e79030e392a0e6d5111c1a062473c41b78b42161400841b580d2018c25a418b985a3a2a0c2c26b0c3234420bfc4ad0952006a0b5c02300ca04720adc5fb1345045e511811682af055c1a7922a829f59741d941438f7a08ca09fd5430a66536a09cc2c30c023882082c1e3020904c66778cfd04ed04a6206954482131b0408497488247545c70681911c95046ea5d8eb0822b4494196910e82271d1c0c1818d2031021e043832f1d4644aa085c9dd031e060c7b6410198b6317424940f18c5e22ba077c6eb278a1c32074c1cb03924b4a005c6f100150376911835e819b09a499940c981d20322065cd3902f9))))) (q (q (q (ReplayFast.packedGroup 6 0x50210ac00511f50276002809c819300140644205800a11b2101c00513b108060028c0a83ff0014101418b800a062a0fec005185907d6002967683e3001441f4093800a024a0f7c0052e9107ae002826e83d300142da41e7800a0a220a6c0050299079600295c683ab00143b741cf800a0b02047c005011d07360028476834f0014a0e4161800a11920afc00509f904460028656807f00143644017869e0d4425740018002156c01f801715521cf42ad8aab154e1bac088886d239a497cb6181af14a9005e39e803f002e277c00b803f000204bc36b85b31526057c99696c3034e07347698a1e82bf1b5c19e8e6f153504be54880db82c22a3200bc03f000216842d98017159223144608a8f158a036c54e932d2cad036e36886eb097615d428a8bc1237e451c312862310ba036c2dd92d0802f16cc01f80010ab604bc36b815f002e4cb4b618547034e0736924886d239a1cb44c941a794ba06bcbad4017898a1b5c75e8a9b24924cbc43691cd2d8652a40d7801682bf04bc0af8a9f265a37d20afc0050dae492443987e9158e166430c8df5078e2af4344866d24fe5954aa696f0825f2a445468db915064cb40e740cb835e297201fc73d007d02fe2008cf6807f00042ad812f007e02fc0b78be0817f00fc0af812f0002069c5df96c3007a02fc30880ca817f333c694816717a900fe000812f02be156c0d3803f10fa1d2c05f403f8b062efc1df803e834f00040b7812e82bf057c000812f192205be0b7800282bf00040978003177e057c0b7c2f1106e153c1c7816f267a03c43a283d50ec1066616882b080031cf400085692aee069c2be8198834f00040d38569039a2a4cabb83c70b66015c088887310da1fa48e68ebd086e18e424786790d12497408c81cf0b32299c1c48a24839f184454541cd889215a20e0ca4f03a229fa0d7c387125106ae37586f714b9057632d937302b9069e39e80010b6615a42d081e12aee066625f85070f9a4fc20c2c37306f62c32025c5a10095057650b8377148d04867408a0906da2812078d48b01e1046e694836f16c1032e5e68dfa812f0e3c2a78173019500fe08d83830cee116c5c880972511005e52a857514a5000600b8001007e043c2b485b30e7a2b1c5648a91022218640908873157a078c3f485f507360c4454f879f1be9005e000803f2a8615a42c08409030a12fc00b850907fa015c374811110da473492f815d02450616204810f1d7a015c088887310da1fa48e6925f02461d541cd816194a20744532412394e20e1c52e4001807e550c2b485a1024611240008011072a0ff4648815f82ae184466680bd03a636220abc3731a55048e01f85b32a8615a42d08729089200040f083fd097e1424374812323be058c0ab815b03a2027a0adc6111995055e33e8ccf1a52215c1308b1d268e2d82091c0bf10da473492f83bf0c7219da05fc123249100fe0ad81570e7a02fc01f8a92817f055c0ad8569030a02fa0aec61102bd02fe01f815d00ae044443691cd295213bc308815f086e1a24247949907ea0fec06180bf10e2080403f835102c20c740d3844b0d7220620c2c5810ad10576562811110da473401f89b114e1056e0ab85690e7a16842d9815b1496057425f946d1be90576564811110e620243878a91119223345638a9f0c4a1bbc25c85150a3a0c0478f8b411d55056e2b481570b66056c2248057022221b48e6815d097e1844a36815f82be296a0aec11110da4734a548873101220443f486eb0eaa18440ae84370d123a4424784b90a2a0e6cb1c83e309da0c142e24181860a418a0aeca4506da02f20adcac509a22974bad8387089229c20abc56902ae1124000873d19223ca48f383731099055e2b485a102ae112400086390ad20ff4394815d2d12056c3dc81e90e52056c3dc837b0465057e483809e82bb15a48ef817102ea12fc7059605113a0fe41a1415b874e08c20abc72903c100fe17882b90636095c1d2803f2466522c322938082971344924413f886e5ad209bc0050ac2196406481138d2a044a097c5a103c1048e1b9848482430484a7a84c71791046ea549283255a332208cca71071228ba088d2490dae1b3454640f58526590206ac1572985029e25580a6817715d42a240a38b42353a042c5191615001e03d8006810317040fe400b8dd6002a036c68b058d017e39f87c080bb19743a1401380265d1a02dce4d038101261c78e04802718c447440098b42206a003c07d1391001602d80050012057400386b70c8e1b0caac935d0a52235402e859d0e8100160038f2b0012001401d804929fa550c17e80131cea011c56a83af1ded016e0038005078e190402d9459000a0024003805f1c4e02040368007001257e47468189017502060038f2b0012001472f84cd010201b622085d31e49017e0048a2b0091016e2e8800980be019403480090a66016a02fc0071d6202140518009000a0f1c294955926ba136c0ff805f00fe108c23380071e4a001406a806d069211040f78e2680bf001400384110076178c2f3813702b2057c0a98e5f1dee39d407a824d0a560cb402f40d580da00142f080d514fd01b60049559000e3ac4036955f0221028e00283c7000e028c6d280090bc6178430e94d51d623cac0ff8513099a288c72f94ad0222550ca6d8a9a8223001c6c840bb869229fa051c0bb0145) (ReplayFast.packedGroup 6 0x17642ed89d4852b26fc4ad838911f109ce4cc895703a224da130c2611322145c4be42619446144c4d4400984c2231c39d8009071e23aa004c261118e002439d88ea80130984463873b052a22fc139816302ee22941579625038e0774455800911410abe1398177114a058c13088c7061a35942cd88a284e7098446388bf0a9e084430c88b284cf17048f1426184c2233c33e865b04e6058c1338295055e22640bb869911490abe133827302c60984467804d112e0dc45ea88891bb6223214ac8cf0ada58940ee88ab0ae2229420488ea84cf09cc0b1826104ce233a139c06500c6019c03482730a9e481c4478377111109ce13088ea84cf0e3c1c98899050a2f5444b4261917e1a1c30888b6847725540df416f8e7601720adc7230abe132401f413f83c621ac01f40f78cea099c08840b1809a014c7308dab0369017639e8a3109020e5cb7586ab2dba025c05880f700ba04fc473970b123e08ac12992112b86515c0018c48827f167c1cb8a312dba5bac35d83ad07625beca49831b06da17fc163405d8b3e28c41cb96dd0162378c06380f702b637dc6d98b610cf609840b7813f060e5cdc6e88d53059e15bc02e416f8b3e28c41cb96dd2dd61aac063873d02de240c18483b12b8a01f4473416f9b56446cb4c8b1c82b718440b78cca81ef02c41cb96dd012e02f418a83972dba02f46f1861102b62c32058c3972dba025c05880f7017a1844694815b86f629c207bc0b106e20e5cb6e80b101ee056c1cb96dd0c2205be0e98d8681ef0dbc56240b1872e5b7404b80b101ee05bc5f3861117d105be1cb96dd02de2f9405e81d3176905be3088b9f06e60a1207bcb890c222e2a058ca31072e5b7405880f71992332c57b865b0d9a491c4398b59101233049b6800302dd03de1cb96dd0c222be45ac8cc326da000c52e40b1872e5b7404b80b1013e02c41cb861103a65b746c3837305150336175838504c61d3c3df82b50aa20cda058ca311a360e5cb6e873d012e02c455f8a71158a08841b68385058e382c8b98059151902c61cb96dd012e000c0588373017a2c3430696a281632d849b68b1c812f167c346839d08c65184b7996dd0d761ae4374873d05b64cf40588481019a163c07b80970cb64cf42a38aa71536297455f8a170cfe088412f82d106c2058ca6688210f5a20f441782af0bfa1a5c05a8a0281ef518435d839d01ee058c1b0416f948a296c1938a9881ef1a34b798463016203342cf858f28c21aec1ce873d09024cf4b6e86b901ee025e04b800281ef1b34924886d24da08ea066c68d2de6518435d839d0e7a120423180b1267a5b7416d86e90cb6159c066923326d209741f7816304e60a5416686cd0a2e491c439886d101249b438694cd06721d44a498d1b01ee05ba166c65b05ae0dec1668b5a85af0dec58d42cd8cf6176c1bd847516850a5614a82d70c22365c5e282cd166d0b5e6ca8bc3166a0b36214885e84e7196c2a382cd04e608ee11d85dc859b20844118877248e1b345538a7f07322afa11dc273299a05763088aa4819b4cf4001815d10da49b4066933d02ba21b4936887310120d840b182730bba533428b823b147d09ce55394cd1535088e3088a44819b2954529924f149d0166511805881631a34b79859f073a1cf4a3086bb09024cf4b6e82db2cb2000c058868d0b3e163cb79839d0e7a518435d933d2dba1ae404bd23326d2191413980cd12261594216846f223612640268097085e1d12058c5670162354c3088d5081634da40b1849f0d3610a40588bc712122ce2058c56f044602c2165c5711042220428f853c858f000c523406b811e01aa160c0030509038e26f85a301c50afe1e18346857b0bf400142b980560f0462f42b79c86286a158c5a923450ab62d385a523350a2612f82d1055909463449281022249f46e4401d82ce0074471869f0d4e208caf6863b0c664bd2090c3870dee238c41195ed0c7618cc3ea88dc81730e1c64340b19aa62b14178933d01624a5c5b0400f8eca1e8c00780b8815302a4090416f8c2259a465740f584a20a22076c0ed04d50326308860d1a390276064809d01e903b6076816e853f013c97840e5887e0f1cabb8443084e1264072848e82df0a7c6758985150e120400182f1056235e4b28838f02de202a158c29f19d62a1c00182b11b022c8a158c37b150d0a866c28210853f0d543cb826b09022cac6ba429d897e18a4933427784ee0782149c2951a7a1cfc14942958e3e0a4c2d0873d03c229e2000c0010ba90a4e53c828f1a7a0a4c1b98cd685270a3c53c80031a7a0e3c99a837b16290a3e53c8003051e335c1c789db10150a3e39d84e31a7d0a3625d857109d50a2e55f8a5b03a62a2a142c28b14660a1450f428b872e28bcb6e8a2c850b28740e88a2e830b0a2c146818921a241f47e882852191046e0c2811a851b3e347ae8f3b050a3e1a145cf950312436a144c9b311ed0a0e37a92dd0aea12f48e342818c322a8a13fcebd13062a7a13bc003113e0042090c12107d109be1238a3312f629d2123c1af149a0e2450e40338fe227e4019424586f202f211ad493063508c65c18d13179d040e0818ce88453184439041c18382298a113c33b15fd087e5c093a31711000639f800084330cfc5284217977616345d1410983a62bf2000c5c7000100160028108820b00140824141800a)) (q (ReplayFast.packedGroup 6 0x17c140830d0ae219f400186df028e0c9c16341478ae212ec33e86eb1446161ca4082db0c3209340a38623094a22b4458929c80bf017c1c7948b154e0cde0018281a66a1d142a7405f80be0e3ca458361267a1d14001828080bf0bc4001805e865f05cc03f8744864f12ec186894314b90c8639f8452863b4e544714315850a0c9c16081e306422e545cf86ef063a2e8418a8ba32532186443f8b9b0fd219ac5148b92862b0c7418a4327865e2e641908b950ae60c9a18ec32f17320c845ca831d064d0cbe2d0832100220a12193c16f17450c8e36883448643136c5cf86112d190c7e08a80bc863b12244b343158e762e82188c4b701790c2636886f70e221354191858680b312dc04f401581da016400a4307a172061c81542fba9524a0c55f42e38d121cd216ec5d90796247431e42d7a246168c88e401b803644ac89485a3225d0b161e5883b0ff2198c8f6844485470abc5804207840e05bc69b4207840e2e9469982c526ea0d02103cd33040e34d430c8d2f058a4db416b8b12840f0b1469986191a5e4b34abb925b0cd61b8416e82a3040e20ac344860685bf000c49842dd9a62184469942d786f629da162c00314ed0ac6214849f10910abe57781d116510ab639d8d710207040c077c0ef15090666429800c81df03bc0018d6d055e2ebc1588c8f02de35c41c594a9110218446b5854f105e1eb439f88370d0a2c843a2825f0cbe0b440cc94ab0d2e02d42b1849b055a2542158cd6f01de0dec59042af950a4dd400142ad83c60e3c48980f1106e48cc99a83bd0c8a17bc3a240ef9b02000c54240538e7a014c5b68ac680a71cfc15780532746595a029c2ad055e03bc36885270a4a4e8c0298992855f1cfc15680ef0a4e149456286d714ba014e029975a855b4e8c10c8abf0e7e03bc56286d7055a1cf456342ad8246278210cc09f0c220a2a077c0ef0e7a2a42077ca8d0dd61444156873f151e1b340778a0b04321c3419c861106ee0dc44c48a8b1476015438e87030611086642e91cd06ee0dc43108a3b10f62992077ca8d0e7e2a3c15685110d9a19f430c80ef15124db410c8a3a855b149c2928a5101b6014e0d7805324ad04fe2d985c70b96170c0004009801204fa14fc00909b100060048000853b002414e4033801200ca00bc009002d03c600480f0816f002405b4037801200da086c009021901c60048070852b0024438427380121b2a133c0090fe90036004800c84c300246a4420f801237b20fcc009159d07c600481f083d7002425741b5801207aa0c2c0090c5105ae004855282b7002451341318012234a08ac00907f9037600488c28163002445440ab80121b5204bc009113901fe004889480d30024435406780122102032c0091059018e004881480a7002416e40518012203a027c0090fe1013600487e4804b00249164023801201fa010c02116920452010c7a7210d006e15682b1233d0026026805300361244004800300420bc400d8053009a098406e402180c6008401280ab00ca008c02783a903620474058404f804a019c031806905c6002401080ab0b3e0144011804d009e16540be815b075e0614119836f05ae25ca034c01b072607e2012c04d1bc2167c034816b036a06c41d382670706083c01289e70c3227f2012c59f0012009409884310ada00742ca809684cf0024001801b00a60134a2982618c9a1954249420f8012000c01281310862018c01089591b4625bca09896b0a2e186408589632afa4d1a0dac16b070600242cf837312e624b41ef895682d7056c034c595075204c41d8819b038e167c00d8053009a0404a908951085a124c33c8009004a10c403280690a62025c0b582611242352c6128866826300240988003009606dc0d885b32b7504c62d080250012162c2d9827681631584004409785be26fa012c01b009a014c719401b80ca018c033806904ce025c01280b1036a04c42cd974328fe0a7c00d4131804a166c133962481631cfc04b40258162025c133800900060bec0da8431004a04c4383415b80ca018c026804f00ce01a40dd96250b2a006a098c097036a19c4216800900061c5c133849b00a601440118021009a013ca9b855f02fa05aca3f97670ada11fc0e383b1075e04442d782c3062e0c6c0988833030a083c17286bb052a352c305800b04e60abc16240258012099c04b82fb086206d400187170936014c0118025009a0bc4add815b24661ba4ae7856d04c20c3433e82cc85f7000c2d080110b8e56ea058c0970e72167c0584097812e099c004804b03ba5892025c58b0095025e04b805d05f6280433e896f036a10b41338053009a0c1c901947f02c6242a183c0090b3616544d5890d13790bee04b805d0936014c02782fb1b4625cc4af95d912b2252c4ab42fb86e6002204bc0970e810a7e0048053009a000c91989a126d1099e24d806500c6019c034831104ce06d418381b101620024001817705f6229c0048431053e28041b98972853f002414f899506e6255a14fc009129625641b989aa84cf16841888009004600840d8838f02fa0044133829e86230ea40b580090ac2353422e95208613053418d4307871e006a180c39d00210bee0328053009e01a42c885330a0d0b8633e8e0685bf24f44dd81d112b50b6e72e85aa85af23c41c5892c859b47f439541f980a601340fc95d4855f) (q (ReplayFast.packedGroup 6 0x21b466182130fa63312109c2130e7e32da109ca5904460894109805f198632b463982390039082652c8223239a08b465b8cc3041219f437584f7195a0c8411f422da39a082452c8223198608b40bc823f98e608e61c48239170d08b652c82231986473411c8b872e7e31cc02f8cc50d9a08b211ccb070fc108b6924886d239a4dd45c3822d198618841c1815b0fc108b652c82238446330a112ccc506e60dec6398d810bf1088e0018ca10cfa08942b98223045a320c66288a7195a017c4868c72844b1ca465b873f03c1084e661821319422964001873f114e320c65b82238ae6145c5854213998618449d18cc0841352a466141ff800629620fec351069e008a037c0fd00de095c18d41f184863fb41528ff4839f094c1278318815704cc05541b7897615c45e088050da2288c0e9858701ae134c12682e905de50ea0d9c429093e5b4416541af800604a2049c2710126073c1644199860a0c2c8aa40f584d206bc07b82692af607741c796b7267a03d42b28198835f0ea41b1419985e20bdc17c80e704d20d74abd81972ac207c46ed9237066a0b020c8c0870866063c75b8f8f1ebe3cfc29f8f8881ef06640c880f7034b07743a04199833237a20d1c13f0e8106661348b71052e0c3c1d2835e8323316c1c89711267905ae24f815583822a020a3c16f14e9050607d8a550d0a297436687af11dd04a6094823f146e050402f8a488283050436682c6828308fc51b8129147e05bc525833d249228f443691cd0282497c51a829f035d05060b78e41149504f627b887f0b4212ec593814682530b1c09484b7044504a609480fb058e04f4366816f1496089451e4129825247843588140825328ec163813d02de292c2ad8a39262621b48e694a9025228f49d1822282830b1c2bf813d0e3e10240b58619015250d4521413d94921cfc163816f149604f425b8a450c1e290c108899a827b03ec163813d1476157c51c816f149628f42b98084827b0b1c30c94ab148504b616982d50eb104a62628a3f0706117c4928a3682430f8c14140d5a2ee46141538ffe816702cc06a410d8c7e199a035c1e500d500762b8801c820b15c409040f78e3a17b207ac7db00bd038e38b85f281c31b04082400780ee001a04cc59b0131035e38984d481ab29344cb8a5e816702cc1b989ec81672bac1bd8c78811302cc196406993be3a0c6c740518bf20dbc1bd8d1e806b014401a954d2ac6022406f800303c6038406b80d5037e077403490e9214e46bc0c3906501c6099c1a7820928ae069a071c4a91c4a46a421080e3235501a601a954d00a2000c06b80d502de06fc0ec81dd01ea47cc034907f21fe031c04480df2ac6246407b8aa10952389487b84210b4643ea07bc34f057e43842b7857313e501a601a805101ae03d403440d5834a167c06a40f5aac6582c2cb81a501a901a61ab803500a2000c06b954d05fa47cc034872901aa06940ee80c70e520c5448c838b18de15c485983b1075e0cda06ad54d23e6558c04480df1a9a06fc0db80d481af0674aa18d4c80d300d4aa6805123e6558c04480df00d235340df81b70b3e03561f08aaf03323892034c357030e038400180352a9a01448f995630cea0694034801101aa03dc99880d7075603d207bd54d23e6069403480d503c603dc0d38ad120f208bc9bc896081ef1aec063833081ab05bc63d89611d4d01a60d2954d23e6022403480d51c8a04b206ac7010e06027c6954069834a11f40f1808901be04a403481412a9a558c216848b01ee0354086412d80d200240ff806282530ef415c40e1800600d4aa6805123e6558c33a80df0e321c6c7478f071c220d5c0d2819d03ba076407089f104250386799871b0d7e1ad432994a50a1e142446a83b11399035e99882bb2c09014600180352a9a558c33a80df034606e40d983931c22353421680d701c226bc9968e0b2c0a0354283848f02b2108432695d300a20a6206ad563085a553433a808901be122c91281fd0066035419340e1aac611f425584a91dbe141a06bd563034610b46a683970112037c13b85a1001a214c1f28c5e806b328c18081a3033a43a483f803506560cba01ac33b000606440aa80e103ba069418090ff033a068c197907f008e0bf47b78035027a04b427384df21e643ec23e88d510a643dc11c90f101ae04a2096d07f025a43a219dc0030602067483f81a321d2136c197832b025b0bf419c813d025a1e143e4921b1d96435c19d90cc857f0bf411c834f21c204f419582be865f0ebc8704301865e328a13bc30104ed0cbe1d4832e86770aec07a432f99460ebc0018ca3033a0bf41d88189065d0cb68ba80b3214e0cb48ca4337a31e1e748d241918322061c0c48f548323407c0c88f6e865f3d847c88f6f1f421e747cd432785ea0c62183c18903063dd20c6c3070306063480d4321a4ba102c395413ba5a2052409d929a80bb0c84762805d153d0c8639d832081e3244c07843219d8a2a7a053c589014d0a0625d96c481df10a415882ca80bf017c07785e9106e186416d8a8c81df017c077873f064e0c841408206864f017c41b832704220a8441b838f12260cbc2a7432795120b6e1c7833685030c34076867d093e10a41658849105e35fc2fc86cf11be0b440b192951765017e1c7891301e200ac39f805f2956084403f856280bf1cfc076838f2916) (ReplayFast.packedGroup 6 0xc34695867f004e2faa016c73b061a34ac0168383004e352a016c73b061a34ac66882eb0e7e09ac6aa82bd058e00b45f5836f23fe2d8c3e787e91b1a4db46f992ff1d5e12dc6da402d8e760c346958393004f1824011c36f16c5002e02f8d0a800f166c0b781dd0012000c1d480070762076c00580fb2746495c09888e71bc65c2c1278e53056e0604192400b83ba0ea40048003035e05bc07d93a300461d04005803102ba2a4c06d8733027a2972011c02302de0774ba187408047001c9d1816f001206bc00183af075207741d881d903b6008c142802708be03d4a45800b0ace08dc0448a6114be05045034027850a03ec1378155004e277c0b5865d005a211c8e682fb1be900b633f869718920b4433586e124b617bc15b820b2df2106428340278db248fc436836d239a29d43968a4c80474e8c1d481dd0762239cb9b807d2b89002e430805e801305bc00585910011002e9d181a5001e0ea400383b10b36008c01380492746069400781dd01da0ebc1d484db000e382c6a5800b032e00b48cb90a9069645da016c5711a1632c40c28bce80170ebc1d48007038a57e4005831a8053098c01482b502560a2a014c01d04c632c48e58dca804f008c0d2800f2746166c1d783a9000e0ec45638cd11a5637e46e981670092002c7058d4b17d60c6c11095f92191008e0e381dd034a003c9d1859b0e2e0ebc1d48007076207640ed8029152601240058319063657e408e81c5005a009c01a8725043610b4031850708fa0fcc24582150046049c10240638a66108430c93832c5d002e00381dd03b61aec36382f305ea14240058e388093239cb85891f0d22031c0e78005038900a607680290ae2027c3088378805319f4a4086111739003e4ed805e8017030c0384009a3be001c25f81750e36002c28783f90011002e1d786bb2bf20c6a003c029033a067c1d880070586002c0ca800f02de026413740318e7609bc204805e801f003c014819d033e0ec400382c3001606540d081dd0006153c1d780490e7600e46a5806300620d5c940809e80c7246418a8e51070e085a024c16f0349003e0ce819f0762001c005819503420ebc0f882c3050a000c2a7816f03e20c541428003007207c4007838717a6059c867832921c5003e5c18167001e3f5a01cd543016d00c65d590c705563f32007d0cf21b208f4007402983b204d40148003033a067c1d880070586002c489816f04dd00a60ec83af01c1001e0cf819503420ec40ed8007136600a4a1382371c161b8c250873b052e02a2014c029000e26cc005819f032a06840ee83b103b2076c0188237045e094c01c826f0006073c18b86c10d8e0124070832728ae05b4ae588cb133e023a024c9b3062e08cc060832480730d8c489864d04ea232c09a403193661b8c250829713d500a60b780071366002c0cf819d03420ec40ed802901ea0a5c37180ad2a860c5c001826e8053001c005819f033a06540ee83b103b2076c4d9803904a650c411780310052550c10740399366550c18b8003035e0a146a182a9007208dc9d18068807326cc37184a10285001e0cf819d03420ec40ec81db000e008c3ec822b049e00e4099869103f20b2427d850304e2019201cc19f033a376c0ca9653001606840ee83b103b204d40708027020e55e40b7800300920c949f882de800f067c0ce8ddb076252840ca9653001606840ee81d903b601f434783af0072000c0d792050092018c003806985be04d408393f0800f01f4473875f0ca6001a031d49112ee0c941ab80a90dc64ecc99980190e2e1c9c91c816080933afc50d403980fa1a3c07087410e2e3514003d4a10d1601b438183f70126001c031850480170ebc005800303b200e4070400f819e003c1b787b103ad00e60ce819f076200e40ca800b034207740e3804902de000c161854f024a01a48648d1521a22eac7e88249062a0dbc43440698006153c14e82c3030e01a406a821304464a0405e82212a862002111cc6f18e215c463d42138006153c161806902ce084c658928118a1084e0c28dd30c224a046e741858d0a1cb40e886f7110a033411080a5a502372a034c31502ce2e0c5e981d1179d012600580030d76029201cc00b000600e40248a5728ad012601c800b00060684aa1831b062e1b1c12789b32422099c00382908073002c00181d901c1002e0cf819d032a06841d883af001600e40249493016e01a2024d267097e01a432a864b030a0b244d99456807300e40244069835e481411187671bb626ca024c3af033e06840ee81d90092465c03481af01c3038411a406985fa0c149029066809305bc498403980160ebc0cf819d032a06840ee83b103b6084c7ff9185232e011406780491bb626cc8ad82972b9600e418186e3035e08dca2b8ad50c0613ec8d6404983b607641d881a1032a06740cf800b00920ebc11195430a020c6c18b86bb00aa26cc9bc8068844706bc90294910ecd01262a79207009223946ff88b4842705bc04c80fb03030824549400b875e077407d819f033a06540d083b105860a1406a816f030224c49408099041229d45558ac71586298438a800b0bb61a0c11082eb219245ac06685370e121aa2104c5711bb906060d08195033e07741d79543016e06bc8ef80150a5206048c9415d82ba2a9a098c131123e08020ffc1ff02de331a0ffc1ff0412)))) (q (q (ReplayFast.packedGroup 6 0x81c5d48bd502c6060c99f82930b22001c0df95430319009615e82c713b6002400280230e7e09ac1c9802519c2321c1038ba917aa058c0c1933f23be0a4a012c2bd058e007c4ed80230e7e09ac0128cf1127e33fc9b680c90621009639f826b093e197415e82c7003e19cc1d39331074a0ea41c98009000a008c33e8711004a325c5c5893f04c6329401782dd006f4db40ff402f8b22109c933817102ea025c0d681a907f22ac40174025893e19cc483888110fa476c9b68025005b0bac5ea835b176e2f7c12e82c4804b22043fc849f0cba19f40b1818303124ef4223856d084e00e40de80c30099007e15e82c713b6002400280230cfa1cfc13580250726007c01691c506de2be442b8163030613848ef8b36805b19f463b8b0d062a1bdc168855724c61b3a012c2bd058e276c004800500461cfc135801f093e009463b8b0d0dee028492f88810ff211141e38cf1259a0f2c68e40258e7e09ac011867d000a0af416389db003e127c004836f15f2241c440882f0d9e0b3c01282af127e2cdcb4480071b7a053c37f4025857a0b1c00280090046276c00f873f04d60dbc48195e1055e24fc59b800723be4ff43dc401f99c20dbc1134009803e0af41638023000a276c00483830e76007c15e82c70e7e008c00289db1a9618240128029a3c61c9401b4025804a33fc1c38ca4804b09ac49f8b2906de33c200fc05f000a008c33e873f04d6007c2b880090cba127c214854105964a6494987f9105e1a7c34e96a50d9e19a43dd809b059e09748f88af8803f008c350800a801302e46704005857a0b1c453805f00461cfc135873b000a007c0e380091a96009400e8cf1267e33fa012c103267e365a00fc005057a0b1c453805f00461cfc135873b003e352c01281630052002c6588bd5179d00a600e89b519e1009639d82bd058e229c02f8d4b0e0e01240c683a70225007e00282bd058e229c02f802303c61cfc135873b0e2e550c014801f0a2214a4aac935d1dbe0534a9e856b02b2235426d840307ae1ba427a870301e651f45988d4b24be06fc44183a5074e1d345bd8025005a16b42b88dc50c1a0292016c1cb039203a464c8061213642643f98404804b05ec30689d6803f00a400f82bd058e1c1caa18005114e017c33880230e7e09ac39d871f0e2e00b422a8461008a553413c8d4b004a06fc1d283a7010e006c0318047030643f42d390f4808f42f420991472272422c88f913f0ae600ec02380f904921294969406380c6104c16b8249069a1f0c3e387d706fe00744dc89b7025a2f3a031c5a50b52060c87c4025aa9a09e406f80b50136043c33e82c70ada06e424681e90b361a4c0c5809d04ba22041d994150f5a0094201806500c62eb40e581c90b520ad43d2915680cb44cc0c190e6808b0af41638707005a1184014801f2a86043c011873f04d606ec0de8383074a0e9c2b6869314d6220c3a68045018a24e42d684a30306437c86a90ef049200ec64c404580460af4163870708c2026c00288a700be1cfc13580630b52166c5d681831fa6437486990ed008a0b4c01d840f1931018e2b6869310fa1e2c0c994ff267e166c6528d97020a33fa016c029003e001415e82c70e0e229c02f86710e7e09ac39d87170dfe042c2d185a92de2018c01680b11a96526c03283a703720402032c307217100b6aa1802d018607a44c3973d1d35018e12d90c0805b06ec0de83a70b36135ca0f82d1175900a600f82bd058e1c1caa18005114e017c33880230e7e09ac38b897f03f603f4aaf965d27fa02bc0be81ef0702021c03d807908d602441ee8acb0162245c1d981b12472064401485710b4a168c4bc8bce805305142d48e34803f0af416387072a860014453805f0ce2008c39f826b0e761c5c24d845d0102007c0b181fb01fa07bc344847f08f608ec2838d4b074e0e3449587051272019c10187e6803f0af416387070102117422b849b2a86001445380230cfa1cfc135871f02160f841c183a5074e021c00f84d704920d343e187c70fae020c07f8bad24be0b541688881283e1eb462d8297136600a40de8b250ada54ac9de8183031e3da2014c3830cfa09ac05a847d0c0e00a41bf4005857a0b1c38386710e2e0e4c002802d006101262b0845d0cb100c634880c70376550c2b0845d026d00b61c982bd058e1c1c33881e30e761c5c1d88009075e0754063970b005a1a440d38093062e0c6c130921124521b1c1fd842e805b1aeca2b870501c604e40e7845704c9001615e82c7114e017c0fd83930ce2078c38b869103de07940fa800501fa01bc13083ad06a2031c473817f0271009e583825080471cec15e82c70046229c6e987071b1a12ec1868d2b02ce1cfc13587150e2e3344175802716c602c46f985d90db600b46da8031050218ec0ea8d4b06b61f3c37d891480631cec1868d2b05d61c5440f88250df64abc6fc884317d61d6c16c845518b900b637e930d2999009e39d830d06de34aa011c73b061a34ac15e82c70e7e09ac013816302ce374c0118d550e2a3344175802d26da37ca016c60d1bf200b4381829c805b36346da80a30dfa13a2013c73b1aaa0c3469587150e7e09ac0168dd308523344013839317d619fc01840278e7635540168cd11ba610a41868d2b0e2a1cfc135802706de2d8c3048beb0063098c42187d1056227146f940278e76) (q (ReplayFast.packedGroup 6 0xc7a00ac005001203b40098717002a006c156857109ee150410386710e0e0754151836f003a045c27b85710a82081c2168691022209b40358393018e001c018859b03f6016a00ec4f70ae21504103867d0dd60b34612849b038e10b41c992890062166c0b18d6519cd006e002800901da288c00d80150e2e007433594ab0ac610b400f856d2512115c966401f8d2201ac216867d03c61bacba982cd10fe126c03f8bb9018e4a2417a80bf02be35ca00dc6d10dd615c406b84bb0b0e0b945e0833906362014b424015801203b40098005002a006c511801f004608c44f4838b18dd008e184861903fd007e36886eb003a12ec14688e3136a2034b56401d8c32121a00dc005001203b4156801b003a152a00ac005001203b40f180130dd61c5c33594ab0ac602c400a867d05460ab42b884f70cbe22043d6801b003a0c5412f82d10c220ccc17080bd016a126c216825112a2339c08b812080372534a22838b18d50056002800901da1bac39480150466006c34283890716088c637872b0976054200dc36f062900560048015062a00741184015a95619ac002800903c61bac38b86850aae21fc43e87e9177249e419180bf0c224b3422882510489004e00280090dd6007c14286850036004c09481e3114e1cfc02f8619002a091c06d925d004a21fa00ac0fb0dd629b455181b71511004e00d8013120a017a009c0230e7e004c00480050dd603ec00a81b7174d004e39f80fb0046002400f82850d0a00145348a651446004a011c01b003e0a1401180192e05008e0048685000a1bac1c4826324ba21f48f491db02c6492a009c6d30dd61c442b884bb11de004c0b2401b8036001430c8a7b259a496c3088a7d003e55dc3449758803f006c004801f0382007c00280230036084430c8a7a803f164c00480db000a008c094873f0cfa009c5d3855f2e0652ac00c8619003d009e36980fb0dd615c40db84bb128d008e00280090e7e03ec37593750046229c10480db174e5d4c0db84bb10fe18645938a6c804700240e0801b8036008c0078210804b19ac0028a232dae5acc19c810f0a01008e39f80fb0046002400280250ae6017425b8218804b0024002808501b5004e35186a50025008e39f80fb00360024002802303a2295400d873f01f603bc0044023800a00243fe8a68803f07440ff401b8012001439f80ed1d4a19f4375893f184e18643088a97154612dc55b401581b60026004873b061a2a4a004c73f001203b2005c007002100260058009000a0c3439d861929560052004c0050012127c00580a10c32168439d843f061a1c94391856300360dbc6908cf51a062ee43fb8b190889006e25b836f013d00561b78d208017000c005873b061a001430c8015006e074c3c44015a6da360a005c73b061a001458881091659002639d830d241a1cfc00a801b000a007c00a801b00120c34a5580b1001500260048023004a2a441b78b2c804b0c34549800503a61b8407686710e2e059c21680251952009c3088ccc804b53345dc881e8047001400fcd8303a607fa004c30d1526007c004827c803f0024156401b802a0c346908ce514ea006c0048d0e80370c34370873f1a3229d433580050e2e33d451184bb085a006c40f88350a6a007c4b08027013d007e9cb81830b59006e5938004802b1864002400b80062a4a004c8a70005001639d8005158e1c4400480050e7e09ac39d8a8d001609fc54d8967127e12e443f8a7f114e157c16394ab14ba0b9c24b8ab88017001400484b7157e1bcc0058a17086e250414291df02c6183455c82a126da29c408c82c704c6497c8ee924a8017002c0028a5d04f219f40048591081229c401491df05da5b7a005c0050356297413c871100121cfc1358a9b12ce21fc00588a7058e2a3425c829b15720844449400b801209cc002873f04d6017453f893f15190026005800900be0014091400b800a2692004c73b000a2b1c02f800500122a9c002873f04d6002c5388a7f151a29743998539058e1b6ca0980b11571002e39f826b001615c44718823097614f431589b50d262204417880d0cfa001400f86970936129445c88bd14e2224c53f816905fa078c011831d1072144456a80150b36001c00d40238b521dec02184d3078e1b6cb4c8ab8803f1cfc135800b11c615c43a6867d000a092c34a85ab277a105c28d80d9117222f494e400b800a2a32004c67d0e7e09ac32e849f001215c447181b308521e1c39888230ff600ec20893150596111c29e85ab277a20bc04d86a301a6052436787bb059e092c12e827b0a4247c44704009954e001639f826b057a0b1c01180050012007c02f80250016158ca0940259a820074670400b803e0024011873f04d6009400585710a81002e00f800b06de2d0a012c26b24be1cbc3ba401f80120014011867d057a0b1c39f826b13b6007c33980250c1200bc24f8635005a31dc18a8cf10e5a24fc4408cff105e001c36782cf26da505468e80c9045e0b1405e864d26d500b6163826b13b600bc0168c97127e32949b681ff096e2d62016c2c713b600bc24f82790cfa1bdc483888110fa220c442883b105e476c3a686cf059e4db4998802d02c600e402281c709c24ef42d88bc50a5e369c2b6841705aa033428d87a50cc501160c683b329260c4c43781ba807316440039267015606fa017cce1190e) (ReplayFast.packedGroup 6 0x162407b93fb10b619d418780dd089e1c7402189b3039a004a010c003035e00641b680328037006c00a400b871e0e5c028808103c60e3c1c983a70706002c002802100b200f402b806d1afa026c023801f005a074403240478cbe007412f94a911021ea4308828706de02f402381f30e0617c4144405980b20dc41bd801880b3390c036837309b62c3430896908043008402c86cd2eb601f202cc021007a0b4400f81d1005901461cb805080ab0a14168805880870b041c78285266a078c4ed923326d2522c4898645012a010c003800f0096009e16d807f011a009cb118c4f18a9010e142816f00da1684007400b8016010a011c16f001b0eb400283a700aa0054489976b0046003400a83a7291604d44c0808900c5008e02a801500ba1d4409483a729160b64af28022801b015400a976b074e522c1d8898100c60184034800c80c3015400a976b00c60e9ca45898100ba03c44898061074e0ec42c4800100d3054c044406394a2294c0268a55098a2982030c3a7002a245c99e86bb0ea204a4a45871d059e126c02782e30046079c33c80310cb649940a5405d874e244cbaa811d26ca360448b4055874e0ec402880fb00a6161400080552a86047a02ac05101f6014c2c283b10002269c0f5825504b2008c09440518b420022023c0790c320142021c007002900ee1c783b101ea066c8f940378b42006c03640258b762d0200ac05d004a006401d82850086005452e8bd502c604fc01b8555154d00de0b7807b098a04ba00ac16f00f600640e8836d0252005401b404381f605bc03d85b7025d00ee6f18036806300c4033403782de01ec0b782b706e2006600c803714e1006601d80fb0b1212ac0218a6d0cda00640ee800100a604fc0538b4d2cbd006653880190252010c9b68a6c80871864538403b828e299401d805d0b6e011a01dc22914e100de01b8047008a074c0264037806e0064094803b03a6005403e403b81b6009201bc019025201545318a65262621cc3f48809006e08a402e4037873620a4b1c401985fa01c4019836d003205bc034803714c62994989861910e629b43f4866f145200ea01bc2fd00e200cc1b68611017a05bc0348a65006e03ec2db803b84523b1201bc689177e017426281b514d100ce0b7807a80631844021402f81d63aec25981fc8023008400180111b020c541b98030802305bc00180211b0219fc00485a10022352c00d802f02ae19fc2d08011003600bc1b98c7707be33c2017c02f00c200cc01d826302ce215a010c01d1652007456980650cb6510c43691cd02de2d8c396801e803b007401082d10509008600e816f00420e941d680052306032c5634021803a05bc13c80090b42077401b838f291605e41d9891713020a140338aa7011e220443f87ad105e20441bb82c7158e097c45e88b914ba197c33e81ab07160ccc42296a10d2e034410e8abf082a056c03180e10aea04ec010408f8c4e2b1a01bc01d00ce0dc4538401d803a0b441bd8030803b000c0b7865f006e2fac018867d23b20dc40048875062a1684417838f0a9e20dc919891300da1a5c0b9864d0936007201bc16f0126000c13c837b00f200cc017838f0812153c1c5872d246600ec0b188810c9a1eb404796a1006e1c0c6b28062812705bc0258008811f1eb414496a1006d018e54d816f00c5021609f855480c7018c042837319fd02160018063010a21f43a5933706f6369c6c28b36810b36d44a29375178900fe01f949d263217d2041c5a1099d001600281a2810300148fd407d800a02ca028c00500a101ee00289de80f3001408d4071800a02a2025c005009501be002810c80af001402b403d800a00f2036c00503c101ae0028cb880d3001495e4067800a2b12032c00516c1018e0028db280c30014694405f800a2aa202cc005143101360028a5e8093001454e4047800a29ca022c005151d010e0028ac0807700146e84039800a2b2201bc0051bed00ce0028cce806300145f4402f800a37f2016c005161d00a60028aba804f00142b4402582de2a4a011c1991b59007e00785a1000a2bcc39e8af9140e07849d1861115ed001639f8004803b166c019401b827e478a00ac619006d004e0f880d4801f05bc004c741000b00140018012800b003c002800901da078c0098015114e006c00e801f010a5d4c30c861110fe337405e866b177212dc0048005010a0a3a00fc013002a0074002809f001203b42b98015114e007c25b8292803f001400480ed002a004c00e8573003e15b430c800901da127c32e8717096e1a2467d866b00460c5439688810ff2039496640238d1210dc100850d00d60fec14a401f80b231b200ec0050012229c00d8a2301da074400e856d0ae6007c14984b70c22321200fc009000a0744375849f0c3218440ff802324be5cfc1c180250fee20d42d892cd078e007a012c66b000a078cb6b96b30672043c18b831b259a083435d9577043e4c5c0f683a0804719ac24f800503c6220443f88830ff22c9cb59874d099616c400fc18f08890076002800903a2229c00d8a2301da001400481e305fa19f404297530c32520449789330c4a188c43f81ff0396072433595452dad006e07682070036074400e8b0b0a22145c6468611022a325200ec1d10ae6323425b86111929006e076801b0ae60164673401b81da2c2c28881170c22))) (q (ReplayFast.packedGroup 4 0x221c0f58a8101ba219200bc0071d7a0054002838f00464dd414289db1b0219f400680090b4207741d9941506a207ac00b872d0716220443f887d0f521eb4404874b00321f4c50b4019803a0b442a188450d9a0acc8bf88390482009200bc063000f00140038019001a0dc415b936d27463122003c009000a1614003805300020e3c011801707650036019816f00720034010805500d60024033803100361bac02f801f09360b842ba93a30091007e0b78009106e00c4344838f12261624078804f2c1100366c0800582de007c006806f000a00a400440218046495a006c00d0041007e007802102de04a4014800d06ee01bc50b944710da4734a54829f003e0a12002c12906ee00840b7800d000a285c5068db92ed6283a014c06700624e8c024802d0c3200a2016c021001a05bc037803100ce0e3c094802109ca058c016801b00bd00b636986eb0e2212f424e80bb2e9a217431b887f10aa011417f9638803702140b7803702ee006a00fc00300de06bc1c5804d06ee007a009c13f006900361c7933d23e605bc009856d1b0209a4001803b001a03c431683b301ee558412b802d27f5004e6c08003002500b636386bb0d663604134871d0cea0a64a0183d5007d004e0b7800f1b0209a41c7803b240e003499e862d1226522c0b983b3027e) (q (ReplayFast.packedGroup 3 0x21c0fb936b164a1d745bd8613292e0102003c00f03ba003c09f8d4d000e003c09f804b01060024001801b001a07ec62a809104c200bc0fe852500010026007801b0096000c00a8007002e022c0044017801e04fc6a6400d801e077c0068015801e04fc62a400d801e04fc0738d4d00ee01d40398aa101ce003c04580030096006c003800983f625fc02d83a504c1001e007813f071e4a840ee8007003616841c1816f291603c4489802b000a000c03681e326d248cc99a8645004d001e025800582de00240038017153e005400289db155612f42a7817302c60e3c48988370046003409f81dd158e0ecca0a86cd06a2) (ReplayFast.packedGroup 2 0x5001e0774007804b0002001c72380010026003a000c00f0e7a168403680072a86003c003955f0b060774000850708f6003c0ee8583000e557c00084ab0006003c0ee8583027e16840008507279a3aec23e81c307260e9c1d2800b1afa4c0c18c80111366)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35998 : (runProg 6 (evenMask 217) (s35998,get4 s35998 0) p35998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h52 h56 h64 h78 h79 h91 h96 h103 h106 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R Z7012 u46 46),(R u1 Z4 1)⟩,⟨Z892,Z4732,Z892,Z892⟩,⟨Z1815,Z5328,Z1815,Z1815⟩,⟨Z2659,Z5934,Z2659,Z2659⟩⟩,⟨⟨Z175,Z3884,Z7188,Z175⟩,⟨Z1088,(R Z4848 u78 78),Z1088,Z1088⟩,⟨(R u103 Z2012 103),(R Z5447 u91 91),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2817 53),Z6250,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4233,Z7398,(R u65 Z422 65)⟩,⟨Z1291,(R Z5105 u106 106),Z1291,Z1291⟩,⟨Z2232,Z5557,Z2232,Z2232⟩,⟨(R u121 Z3037 121),Z6581,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z654,(R Z4560 u106 106),Z7655,Z654⟩,⟨(R (R u30 Z1526 30) u32 32),(R Z5213 u91 91),(R (R u30 Z1526 30) u32 32),(R (R u30 Z1526 30) u32 32)⟩,⟨(R u79 Z2431 79),(R Z5777 u106 106),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3425,Z6801,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3738,Z7065,(R u65 Z24 65)⟩,⟨Z935,(R Z4772 u78 78),Z935,Z935⟩,⟨(R u68 Z1859 68),(R Z5373 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u52 Z2681 52),Z6009,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z248,(R (R Z4012 u78 78) u106 106),(R Z7244 u46 46),Z248⟩,⟨(R Z1128 u94 94),(R Z4876 u78 78),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u56 Z2046 56),(R Z5475 u91 91),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2922 57),Z6314,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4302 u124 124),(R Z7430 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1340 u94 94),(R Z5149 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2266,Z5576,Z2266,Z2266⟩,⟨(R (R Z3179 u46 46) u64 64),Z6654,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z738 79),Z4602,(R Z7723 u46 46),(R u79 Z738 79)⟩,⟨(R u96 Z1637 96),Z5233,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,(R Z5799 u124 124),Z2454,Z2454⟩,⟨Z3496,(R Z6852 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3806,(R Z7091 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u52 (R u4 Z980 4) 52),(R Z4792 u78 78),(R u52 (R u4 Z980 4) 52),(R u52 (R u4 Z980 4) 52)⟩,⟨Z1937,Z5391,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6082,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4041 u78 78),Z7304,(R u79 Z321 79)⟩,⟨Z1174,(R Z4896 u78 78),Z1174,Z1174⟩,⟨(R u121 Z2123 121),(R Z5494 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2941 121),Z6374,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4344 u91 91),(R Z7475 u46 46),(R u4 Z557 4)⟩,⟨Z1403,Z5167,Z1403,Z1403⟩,⟨(R Z2319 u46 46),(R Z5684 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),(R Z6727 u46 46),(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u79 Z755 79),Z4652,(R Z7837 u46 46),(R u79 Z755 79)⟩,⟨(R u65 Z1698 65),Z5279,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z5822,Z2491,Z2491⟩,⟨Z3581,Z6902,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3860,Z7139,(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),(R (R Z4812 u78 78) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,Z5411,Z1968,Z1968⟩,⟨(R u53 Z2758 53),Z6170,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4179 u124 124),(R Z7349 u46 46),(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),Z5081,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,(R Z5529 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z6462,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z595,Z4398,Z7558,Z595⟩,⟨(R Z1496 u94 94),(R Z5190 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2388,(R (R Z5758 u106 106) u124 124),Z2388,Z2388⟩,⟨Z3375,(R Z6760 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z4688,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),Z5301,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5845,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z6942 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,Z7024,(R u1 Z9 1)⟩,⟨Z901,(R Z4754 u78 78),Z901,Z901⟩,⟨(R u4 Z1827 4),Z5333,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2663 u116 116),Z5966,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z202 65),(R Z3980 u78 78),Z7196,(R u65 Z202 65)⟩,⟨Z1103,(R (R Z4862 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u103 Z2021 103),(R Z5452 u91 91),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6270,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4246,Z7406,(R u65 Z430 65)⟩,⟨Z1302,Z5109,Z1302,Z1302⟩,⟨Z2238,Z5561,Z2238,Z2238⟩,⟨(R u52 Z3067 52),Z6589,(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4568 u106 106),Z7675,(R u30 Z660 30)⟩,⟨Z1568,(R Z5217 u91 91),Z1568,Z1568⟩,⟨(R u103 (R u79 Z2436 79) 103),(R Z5782 u106 106),(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3443,Z6813,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,Z7071,(R u65 Z29 65)⟩,⟨Z942,(R Z4777 u78 78),Z942,Z942⟩,⟨(R u53 Z1879 53),(R Z5377 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),Z6018,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z264,(R Z4023 u78 78),Z7262,Z264⟩,⟨Z1137,(R Z4881 u78 78),Z1137,Z1137⟩,⟨(R u103 Z2057 103),(R Z5480 u91 91),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2929 57),Z6326,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4312,Z7438,(R Z515 u15 15)⟩,⟨Z1346,(R (R Z5154 u106 106) u124 124),Z1346,Z1346⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5584 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3211,(R Z6673 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z743 79),(R Z4612 u124 124),(R Z7783 u46 46),(R u79 Z743 79)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5255 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2472,Z5805,Z2472,Z2472⟩,⟨Z3531,Z6860,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3827,Z7104,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R Z4797 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z5396,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),Z6106,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,(R Z4045 u78 78),Z7323,Z334⟩,⟨Z1179,(R Z4903 u78 78),Z1179,Z1179⟩,⟨(R Z2131 u106 106),(R (R Z5500 u91 91) u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2945 121),Z6390,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4350 u91 91),(R Z7483 u46 46),(R u4 Z564 4)⟩,⟨Z1418,Z5172,Z1418,Z1418⟩,⟨Z2325,Z5693,Z2325,Z2325⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩,⟨⟨Z771,(R Z4663 u124 124),Z771,Z771⟩,⟨Z1723,Z5284,Z1723,Z1723⟩,⟨Z2495,Z5827,Z2495,Z2495⟩,⟨Z3586,(R Z6913 u46 46),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,Z7146,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),(R Z4818 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,(R Z5419 u91 91),Z1972,Z1972⟩,⟨(R u53 Z2763 53),Z6190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4190,(R Z7366 u46 46),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z5087,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,(R Z5543 u106 106),Z2210,Z2210⟩,⟨Z2999,(R Z6478 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z4410 u124 124),Z7575,Z618⟩,⟨(R u30 Z1505 30),Z5194,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5762 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3385,Z6771,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R Z4697 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u39 39),(R Z5310 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2560,Z5852,Z2560,Z2560⟩,⟨Z3641,Z6964,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,Z7047,(R u1 Z14 1)⟩,⟨Z911,(R Z4761 u78 78),Z911,Z911⟩,⟨(R u52 (R u4 Z1834 4) 52),Z5339,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z5978,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3987 u78 78),Z7220,(R u65 Z212 65)⟩,⟨Z1115,(R (R Z4867 u78 78) u106 106),Z1115,Z1115⟩,⟨(R u103 Z2025 103),(R (R Z5466 u91 91) u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6282,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z447,Z4266,Z7417,Z447⟩,⟨Z1322,Z5114,Z1322,Z1322⟩,⟨Z2242,Z5566,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6610,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4580 u106 106) u124 124),Z7699,(R u30 Z669 30)⟩,⟨(R u96 Z1583 96),Z5223,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u79 Z2440 79),Z5789,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3471,(R Z6825 u46 46),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,Z7076,(R u65 Z33 65)⟩,⟨Z966,(R Z4782 u78 78),Z966,Z966⟩,⟨(R u117 Z1905 117),Z5382,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2727 53),Z6042,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4027 u78 78),(R Z7283 u46 46),(R Z279 u78 78)⟩,⟨Z1153,(R (R Z4886 u78 78) u124 124),Z1153,Z1153⟩,⟨(R u103 Z2065 103),(R (R Z5485 u91 91) u124 124),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2933 121),(R Z6334 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4322 u91 91),Z7455,(R u79 Z526 79)⟩,⟨Z1363,Z5158,Z1363,Z1363⟩,⟨(R Z2293 u124 124),(R Z5667 u106 106),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3235 u64 64),(R Z6690 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4626,Z7797,(R u79 Z747 79)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5270 u106 106),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5810,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3545,(R Z6878 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3833,(R Z7114 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1955,Z5401,Z1955,Z1955⟩,⟨(R u117 Z2748 117),Z6122,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4126,Z7334,(R u4 Z341 4)⟩,⟨(R u56 Z1186 56),Z5067,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2158 u46 46),(R (R Z5507 u91 91) u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2949 57),Z6418,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4366 u91 91),Z7513,(R u68 Z580 68)⟩,⟨(R u96 Z1432 96),Z5177,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2342,Z5700,Z2342,Z2342⟩,⟨Z3341,Z6740,Z3341,Z3341⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4673,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1736,Z5290,Z1736,Z1736⟩,⟨(R u128 Z2499 128),(R Z5835 u124 124),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3594,Z6923,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R Z7159 u46 46),(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R (R Z4823 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,(R Z5424 u91 91),Z1976,Z1976⟩,⟨(R u117 Z2787 117),Z6210,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,Z4200,(R Z7373 u46 46),Z384⟩,⟨(R u121 Z1268 121),(R Z5093 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R (R Z5548 u106 106) u124 124),Z2217,Z2217⟩,⟨(R u57 Z3003 57),Z6510,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z638 79),Z4418,Z7599,(R u79 Z638 79)⟩,⟨(R u30 Z1509 30),Z5201,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2404,(R Z5767 u106 106),Z2404,Z2404⟩,⟨Z3412,Z6781,Z3412,Z3412⟩⟩,⟨⟨Z859,Z4702,Z859,Z859⟩,⟨Z1793,(R Z5318 u91 91),Z1793,Z1793⟩,⟨(R Z2608 u116 116),(R Z5860 u124 124),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,Z6977,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,Z7056,(R u1 Z18 1)⟩,⟨Z916,(R Z4766 u78 78),Z916,Z916⟩,⟨(R u68 Z1848 68),Z5357,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z5994,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨Z225,(R Z3996 u78 78),Z7240,Z225⟩,⟨(R Z1124 u94 94),(R Z4871 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u103 Z2029 103),(R (R Z5471 u91 91) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2914 57),Z6302,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z464,Z4290,Z7423,Z464⟩,⟨(R Z1336 u94 94),Z5133,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2254,Z5571,Z2254,Z2254⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6634,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4588 u106 106),(R Z7708 u46 46),(R u79 Z734 79)⟩,⟨(R u79 Z1593 79),Z5228,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u103 Z2444 103),Z5794,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3489,Z6834,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,Z7083,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,(R Z4787 u78 78),Z970,Z970⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5387 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2732 53),Z6058,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4037 u78 78) u124 124),Z7298,(R Z304 u39 39)⟩,⟨Z1160,(R (R Z4891 u78 78) u124 124),Z1160,Z1160⟩,⟨(R u57 Z2086 57),(R Z5489 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z6354,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4334 u91 91),Z7463,(R u4 Z548 4)⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2310,Z5675,Z2310,Z2310⟩,⟨(R u128 Z3293 128),Z6719,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4639 u124 124),(R Z7819 u46 46),(R u79 Z751 79)⟩,⟨(R u1 Z1666 1),(R Z5275 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2486 128),Z5817,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3564,Z6892,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3841,Z7122,(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),(R (R Z4807 u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,Z5406,Z1963,Z1963⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6146,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u4 Z351 4),Z4166,Z7340,(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),Z5074,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2162 u46 46),Z5524,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2953 57),(R Z6434 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4388,Z7534,(R u68 Z587 68)⟩,⟨(R u30 Z1455 30),Z5182,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2347,(R Z5753 u106 106),Z2347,Z2347⟩,⟨Z3355,Z6749,Z3355,Z3355⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4682 u124 124),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1760 u106 106),(R Z5295 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5840 u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3601,Z6933,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R Z7167 u46 46),(R u68 Z171 68)⟩,⟨Z1076,(R Z4840 u78 78),Z1076,Z1076⟩,⟨(R u103 Z2008 103),(R Z5429 u91 91),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2806,Z6234,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),Z4224,Z7385,(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z5099 u91 91) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z5552,Z2223,Z2223⟩,⟨(R u57 Z3013 57),Z6522,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z644,Z4506,Z7620,Z644⟩,⟨(R u30 Z1519 30),Z5206,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z5772 u106 106),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3418,Z6788,Z3418,Z3418⟩⟩,⟨⟨Z887,(R Z4724 u124 124),Z887,Z887⟩,⟨(R u103 Z1802 103),(R Z5322 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2613,(R Z5867 u124 124),Z2613,Z2613⟩,⟨Z3675,Z6987,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,Z7017,(R u1 Z5 1)⟩,⟨Z895,(R Z4751 u78 78),Z895,Z895⟩,⟨Z1818,(R Z5330 u106 106),Z1818,Z1818⟩,⟨(R Z2660 u116 116),Z5954,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u1 Z176 1),Z3885,Z7189,(R u1 Z176 1)⟩,⟨(R u30 Z1090 30),(R (R Z4859 u78 78) u106 106),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u103 Z2013 103),(R Z5448 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2819 53),Z6258,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4234,Z7400,(R u65 Z424 65)⟩,⟨(R u30 Z1299 30),Z5106,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2235,Z5558,Z2235,Z2235⟩,⟨(R u121 Z3039 121),Z6582,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4562 u106 106),(R Z7656 u46 46),(R u30 Z655 30)⟩,⟨Z1553,(R Z5214 u91 91),Z1553,Z1553⟩,⟨(R u103 Z2432 103),(R Z5778 u106 106),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3427,Z6803,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,Z7068,(R u65 Z25 65)⟩,⟨Z938,(R (R Z4774 u78 78) u106 106),Z938,Z938⟩,⟨(R u68 Z1862 68),(R Z5374 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6010,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z249,(R Z4016 u78 78),Z7259,Z249⟩,⟨Z1129,(R Z4877 u78 78),Z1129,Z1129⟩,⟨(R u56 Z2047 56),(R Z5476 u91 91),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2926 57),Z6318,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4306,Z7431,(R (R Z492 u78 78) u106 106)⟩,⟨Z1342,(R Z5150 u106 106),Z1342,Z1342⟩,⟨Z2267,(R Z5578 u124 124),Z2267,Z2267⟩,⟨(R u128 Z3196 128),(R Z6657 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u79 Z739 79),Z4604,Z7724,(R u79 Z739 79)⟩,⟨(R u96 Z1638 96),Z5234,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2459,Z5801,Z2459,Z2459⟩,⟨Z3498,Z6853,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3808,Z7098,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),(R Z4793 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1945 u46 46),Z5392,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2740 117),(R Z6086 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),(R Z4042 u78 78),Z7314,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1176,(R Z4897 u78 78),Z1176,Z1176⟩,⟨(R u121 Z2125 121),(R (R Z5496 u91 91) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6378,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4346 u91 91),Z7476,(R u4 Z560 4)⟩,⟨Z1404,(R Z5169 u124 124),Z1404,Z1404⟩,⟨(R Z2320 u46 46),(R Z5690 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3317,Z6732,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z756 79),Z4653,(R Z7843 u46 46),(R u79 Z756 79)⟩,⟨(R u65 Z1700 65),Z5280,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 Z2492 128),Z5823,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3582,Z6904,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3861,Z7140,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R Z4814 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,(R Z5415 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2759 53),Z6174,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4182,Z7350,(R u68 Z366 68)⟩,⟨(R Z1231 u120 120),Z5082,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2202,Z5530,Z2202,Z2202⟩,⟨(R u121 Z2979 121),Z6466,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z599,Z4400,(R Z7561 u46 46),Z599⟩,⟨(R Z1497 u94 94),(R Z5191 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5759 u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3376,Z6764,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z817 1),Z4690,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5302,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5846,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z6943,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R Z7027 u46 46),(R u1 Z11 1)⟩,⟨Z903,(R (R Z4758 u78 78) u106 106),Z903,Z903⟩,⟨(R u52 (R u4 Z1828 4) 52),Z5335,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨Z2665,Z5969,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),(R Z3982 u78 78),Z7197,(R u65 Z206 65)⟩,⟨Z1105,(R (R Z4863 u78 78) u106 106),Z1105,Z1105⟩,⟨(R u103 Z2022 103),(R Z5453 u91 91),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),Z6274,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R Z7407 u46 46),(R u65 Z431 65)⟩,⟨(R u30 Z1305 30),Z5110,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2239,(R Z5563 u124 124),Z2239,Z2239⟩,⟨(R u52 Z3072 52),Z6602,(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z663,(R Z4569 u106 106),(R Z7678 u46 46),Z663⟩,⟨Z1571,(R (R Z5219 u91 91) u124 124),Z1571,Z1571⟩,⟨(R u79 Z2437 79),(R (R Z5786 u106 106) u124 124),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3452,Z6818,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,Z7073,(R u65 Z30 65)⟩,⟨Z944,(R Z4778 u78 78),Z944,Z944⟩,⟨(R u53 Z1888 53),(R (R Z5379 u106 106) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2724 53),Z6030,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4024 u78 78),(R Z7274 u46 46),(R Z275 u78 78)⟩,⟨Z1146,(R Z4882 u78 78),Z1146,Z1146⟩,⟨(R u103 Z2058 103),(R Z5481 u91 91),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2930 121),Z6329,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,(R Z4314 u91 91),Z7439,Z517⟩,⟨Z1347,(R Z5155 u106 106),Z1347,Z1347⟩,⟨(R Z2290 u106 106),(R Z5585 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3232 u64 64),(R Z6674 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4616,(R Z7787 u46 46),(R u79 Z744 79)⟩,⟨(R u96 Z1649 96),Z5257,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5806,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3534,(R Z6870 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3828,Z7107,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u52 (R u4 Z989 4) 52),(R Z4798 u78 78),(R u52 (R u4 Z989 4) 52),(R u52 (R u4 Z989 4) 52)⟩,⟨(R Z1950 u46 46),Z5397,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2744 117),Z6110,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4046 u78 78),Z7326,(R u4 Z335 4)⟩,⟨Z1180,(R Z5058 u91 91),Z1180,Z1180⟩,⟨Z2145,(R Z5501 u91 91),Z2145,Z2145⟩,⟨Z2946,Z6402,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4358 u91 91) u124 124),Z7501,(R u4 Z566 4)⟩,⟨(R Z1419 u32 32),Z5173,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2328,(R Z5695 u124 124),Z2328,Z2328⟩,⟨Z3331,Z6736,Z3331,Z3331⟩⟩,⟨⟨Z773,(R Z4664 u124 124),Z773,Z773⟩,⟨Z1729,Z5285,Z1729,Z1729⟩,⟨(R u128 Z2496 128),(R Z5829 u124 124),(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3589,Z6919,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,Z7147,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),(R Z4819 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,(R (R Z5421 u91 91) u106 106),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6198,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4193 u91 91),Z7367,(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R Z5088 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,(R Z5544 u106 106),Z2212,Z2212⟩,⟨(R u57 Z3000 57),Z6498,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z619,(R Z4412 u124 124),Z7579,Z619⟩,⟨(R u30 Z1506 30),Z5196,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5763 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3386,Z6773,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z849 65),(R Z4698 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5311 u124 124),Z1789,Z1789⟩,⟨(R u52 Z2576 52),(R Z5854 u124 124),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3642,(R Z6967 u46 46),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z7048,(R u1 Z15 1)⟩,⟨Z913,(R Z4762 u78 78),Z913,Z913⟩,⟨(R u4 Z1836 4),(R Z5353 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z5982,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u65 Z214 65),(R Z3988 u78 78),Z7221,(R u65 Z214 65)⟩,⟨Z1118,(R Z4868 u78 78),Z1118,Z1118⟩,⟨(R u103 Z2026 103),(R (R Z5467 u91 91) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 (R u52 Z2865 52) 56),Z6294,(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z459,(R Z4274 u106 106),Z7418,Z459⟩,⟨Z1328,(R Z5128 u106 106),Z1328,Z1328⟩,⟨Z2243,Z5567,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6614 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4582 u106 106),Z7700,(R Z674 u46 46)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5225 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u103 Z2441 103),Z5790,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3472,Z6826,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7077,(R u65 Z34 65)⟩,⟨(R Z967 u91 91),(R Z4783 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1907 117),Z5383,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2728 53),Z6046,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4028 u78 78),(R Z7287 u46 46),(R Z280 u78 78)⟩,⟨Z1154,(R Z4887 u78 78),Z1154,Z1154⟩,⟨Z2067,(R Z5486 u91 91),Z2067,Z2067⟩,⟨(R u121 Z2934 121),(R Z6336 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4323 u91 91),Z7456,(R u79 Z532 79)⟩,⟨Z1364,Z5159,Z1364,Z1364⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5669 u106 106) u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3237,(R Z6692 u46 46),Z3237,Z3237⟩⟩,⟨⟨(R u79 Z748 79),Z4628,Z7803,(R u79 Z748 79)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5271 u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u128 Z2483 128),(R Z5814 u124 124),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3547,Z6887,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3835,Z7115,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4804 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,Z5402,Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z6126,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4130 u91 91),Z7337,(R u4 Z345 4)⟩,⟨(R u56 Z1189 56),(R Z5070 u124 124),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R Z2159 u46 46),(R Z5508 u91 91),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2950 57),Z6422,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4368 u91 91),Z7516,(R u68 Z581 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5178,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2344,(R Z5705 u124 124),Z2344,Z2344⟩,⟨Z3351,Z6742,Z3351,Z3351⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4674,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1739,Z5291,Z1739,Z1739⟩,⟨(R u128 Z2500 128),(R Z5836 u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3595,Z6926,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,Z7160,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4824 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2004 103),(R Z5425 u91 91),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2788 117),Z6214,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,Z4206,(R Z7379 u46 46),Z387⟩,⟨(R u121 Z1270 121),(R Z5095 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R Z5549 u106 106),Z2220,Z2220⟩,⟨(R u57 Z3010 57),Z6513,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4420,Z7600,(R u79 Z639 79)⟩,⟨(R u30 Z1510 30),Z5202,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2407,(R Z5768 u106 106),Z2407,Z2407⟩,⟨Z3413,Z6782,Z3413,Z3413⟩⟩,⟨⟨Z864,Z4705,Z864,Z864⟩,⟨(R u103 Z1796 103),(R Z5319 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2609 u116 116),(R Z5861 u124 124),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3651,(R Z6978 u46 46),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7059,(R u65 Z20 65)⟩,⟨Z917,(R Z4767 u78 78),Z917,Z917⟩,⟨(R u68 Z1851 68),(R Z5360 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z5998,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨Z228,(R (R Z4009 u78 78) u106 106),Z7241,Z228⟩,⟨Z1125,(R (R Z4873 u78 78) u124 124),Z1125,Z1125⟩,⟨Z2030,(R (R Z5472 u91 91) u106 106),Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z6305,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4291,Z7425,(R Z487 u78 78)⟩,⟨(R Z1337 u94 94),(R Z5135 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2255,Z5572,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6638 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4593,Z7718,(R u79 Z735 79)⟩,⟨Z1594,Z5229,Z1594,Z1594⟩,⟨(R u103 (R u79 Z2445 79) 103),Z5795,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3491,(R Z6835 u46 46),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3780,Z7086,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4789 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),Z5388,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2735 53),Z6070,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),(R (R Z4038 u78 78) u124 124),Z7301,(R (R Z306 u15 15) u39 39)⟩,⟨Z1161,(R Z4892 u78 78),Z1161,Z1161⟩,⟨(R u57 Z2089 57),(R (R Z5491 u91 91) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z6358,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4338 u91 91),Z7465,(R u4 Z551 4)⟩,⟨Z1396,Z5164,Z1396,Z1396⟩,⟨Z2313,(R Z5677 u124 124),Z2313,Z2313⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6722,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4640 u124 124),(R Z7823 u46 46),(R u79 Z752 79)⟩,⟨(R u1 Z1674 1),(R Z5276 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z5818,Z2487,Z2487⟩,⟨Z3566,Z6893,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,Z7123,(R u4 Z154 4)⟩,⟨(R Z1018 u116 116),(R (R Z4808 u78 78) u91 91),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1964,Z5407,Z1964,Z1964⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6149,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u4 Z352 4),Z4168,Z7344,(R u4 Z352 4)⟩,⟨(R u96 Z1213 96),(R Z5078 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2189,Z5525,Z2189,Z2189⟩,⟨(R u57 Z2954 57),Z6438,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4392,Z7536,(R u68 Z589 68)⟩,⟨Z1473,(R Z5184 u124 124),Z1473,Z1473⟩,⟨Z2376,(R Z5754 u106 106),Z2376,Z2376⟩,⟨Z3357,Z6753,Z3357,Z3357⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4685,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1761,Z5297,Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5841,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3602,Z6934,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,Z7177,(R u68 Z172 68)⟩,⟨Z1079,(R Z4843 u78 78),Z1079,Z1079⟩,⟨(R u103 Z2009 103),(R Z5430 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6238,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4228,(R Z7388 u46 46),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R Z5100 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2224,Z5553,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z6570,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z645,(R Z4554 u106 106),(R Z7623 u46 46),Z645⟩,⟨(R u30 Z1520 30),Z5207,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R (R Z2427 u15 15) u39 39),(R Z5773 u106 106),(R (R Z2427 u15 15) u39 39),(R (R Z2427 u15 15) u39 39)⟩,⟨Z3420,(R Z6789 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z888,(R Z4726 u124 124),Z888,Z888⟩,⟨(R u103 Z1803 103),(R (R Z5324 u91 91) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u52 Z2623 52),Z5868,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3677,Z7003,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,(R Z7018 u46 46),(R u1 Z6 1)⟩,⟨Z897,(R Z4752 u78 78),Z897,Z897⟩,⟨(R u4 Z1822 4),Z5331,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2661 u116 116),Z5958,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,Z7191,(R u1 Z180 1)⟩,⟨(R u30 Z1093 30),(R (R Z4860 u78 78) u106 106),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u103 Z2016 103),(R Z5449 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2821 53),Z6262,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4242 u124 124),Z7403,(R u65 Z427 65)⟩,⟨(R u30 Z1300 30),Z5107,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2236,Z5559,Z2236,Z2236⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6585 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z657,(R Z4564 u106 106),Z7657,Z657⟩,⟨Z1564,(R Z5215 u91 91),Z1564,Z1564⟩,⟨(R u79 Z2434 79),(R (R Z5780 u106 106) u124 124),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3428,Z6807,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,Z7069,(R u65 Z27 65)⟩,⟨Z940,(R Z4775 u78 78),Z940,Z940⟩,⟨(R Z1865 u116 116),(R Z5375 u106 106),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z6013 u46 46),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨Z250,(R Z4020 u78 78),Z7260,Z250⟩,⟨Z1134,(R Z4878 u78 78),Z1134,Z1134⟩,⟨(R u56 Z2050 56),(R (R Z5478 u91 91) u124 124),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2927 57),Z6321,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,Z4308,Z7435,Z493⟩,⟨Z1343,(R Z5151 u106 106),Z1343,Z1343⟩,⟨Z2273,Z5579,Z2273,Z2273⟩,⟨(R u128 Z3198 128),(R Z6658 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4609 u124 124),(R Z7727 u46 46),(R u79 Z740 79)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5248 u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2461,Z5802,Z2461,Z2461⟩,⟨Z3501,Z6858,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3823,Z7101,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R Z4794 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1946 u46 46),(R Z5394 u124 124),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2741 117),Z6090,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4043 u78 78),Z7317,(R u103 Z323 103)⟩,⟨Z1177,(R (R Z4901 u78 78) u124 124),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z5497 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z6381,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4348 u91 91),(R Z7479 u46 46),(R u4 Z561 4)⟩,⟨Z1410,Z5170,Z1410,Z1410⟩,⟨Z2321,Z5691,Z2321,Z2321⟩,⟨Z3319,Z6733,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R Z4661 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1706,(R Z5282 u124 124),Z1706,Z1706⟩,⟨Z2493,(R Z5825 u124 124),Z2493,Z2493⟩,⟨Z3583,Z6911,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3862,(R Z7141 u46 46),(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),(R (R Z4816 u78 78) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,(R Z5416 u124 124),Z1970,Z1970⟩,⟨(R u53 Z2761 53),Z6182,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4186,Z7364,(R u68 Z367 68)⟩,⟨Z1235,(R Z5085 u124 124),Z1235,Z1235⟩,⟨Z2204,Z5531,Z2204,Z2204⟩,⟨(R u121 Z2981 121),Z6470,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z606,Z4402,Z7567,Z606⟩,⟨(R Z1498 u94 94),Z5192,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5760 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3382,Z6767,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,(R Z5304 u124 124),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5850 u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3635,Z6953,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,Z7038,(R u1 Z12 1)⟩,⟨Z905,(R Z4759 u78 78),Z905,Z905⟩,⟨(R u4 Z1831 4),(R Z5337 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u52 Z2667 52) 56),Z5970,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3984 u78 78),(R Z7198 u46 46),(R u65 Z207 65)⟩,⟨Z1108,(R (R (R Z4865 u78 78) u106 106) u124 124),Z1108,Z1108⟩,⟨(R u103 Z2023 103),(R (R Z5464 u91 91) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6278 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z436,(R Z4254 u91 91),Z7412,Z436⟩,⟨Z1312,(R Z5112 u124 124),Z1312,Z1312⟩,⟨Z2240,Z5564,Z2240,Z2240⟩,⟨(R Z3075 u64 64),Z6606,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4570 u106 106),Z7679,(R u30 Z664 30)⟩,⟨(R u96 Z1581 96),(R Z5220 u91 91),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u103 Z2438 103),(R (R Z5787 u106 106) u124 124),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3469,Z6820,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,Z7074,(R u65 Z31 65)⟩,⟨Z956,(R Z4779 u78 78),Z956,Z956⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5380 u106 106),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2725 53),Z6034,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4025 u78 78),(R Z7279 u46 46),(R Z276 u78 78)⟩,⟨Z1151,(R Z4883 u78 78),Z1151,Z1151⟩,⟨(R u103 Z2060 103),(R Z5482 u91 91),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2931 121),Z6330,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4316 u91 91),(R Z7440 u46 46),(R Z518 u15 15)⟩,⟨Z1349,(R Z5156 u106 106),Z1349,Z1349⟩,⟨(R (R Z2291 u106 106) u124 124),Z5586,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),Z6677,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z745 79),Z4618,Z7788,(R u79 Z745 79)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5268 u106 106),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5808 u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3540,(R Z6874 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3829,Z7109,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u52 (R u4 Z990 4) 52),(R (R Z4799 u78 78) u91 91),(R u52 (R u4 Z990 4) 52),(R u52 (R u4 Z990 4) 52)⟩,⟨Z1952,Z5398,Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z6114,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4047 u78 78),(R Z7328 u46 46),(R u4 Z339 4)⟩,⟨Z1181,Z5059,Z1181,Z1181⟩,⟨Z2151,(R Z5502 u91 91),Z2151,Z2151⟩,⟨(R u57 Z2947 57),Z6406,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4362 u91 91),Z7507,(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R Z5175 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2330,Z5697,Z2330,Z2330⟩,⟨Z3337,Z6737,Z3337,Z3337⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4670,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1734,Z5286,Z1734,Z1734⟩,⟨(R u128 Z2497 128),Z5830,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3591,Z6920,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,Z7155,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),(R Z4820 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,(R Z5422 u91 91),Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6202,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4194 u91 91),Z7371,(R u68 Z378 68)⟩,⟨(R u57 Z1250 57),(R Z5090 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,(R Z5545 u106 106),Z2213,Z2213⟩,⟨(R u57 Z3001 57),Z6502,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4414,Z7582,(R Z620 u15 15)⟩,⟨(R u30 Z1507 30),(R Z5198 u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2401,(R (R Z5765 u106 106) u124 124),Z2401,Z2401⟩,⟨Z3388,Z6774,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z851 65),(R Z4699 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u39 39),Z5312,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2585,Z5855,Z2585,Z2585⟩,⟨Z3644,Z6968,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R Z7049 u46 46),(R u1 Z16 1)⟩,⟨Z914,(R Z4763 u78 78),Z914,Z914⟩,⟨(R u52 (R u4 Z1837 4) 52),Z5354,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z5985,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z3990 u78 78) u91 91),(R Z7223 u46 46),(R u65 Z218 65)⟩,⟨Z1121,(R Z4869 u78 78),Z1121,Z1121⟩,⟨(R u103 Z2027 103),(R (R Z5468 u91 91) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6298,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z461,Z4282,(R Z7419 u46 46),Z461⟩,⟨Z1330,Z5129,Z1330,Z1330⟩,⟨Z2245,(R Z5569 u124 124),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6618,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4584 u106 106),(R Z7701 u46 46),(R u79 Z732 79)⟩,⟨(R u96 Z1588 96),Z5226,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z5791,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3475,Z6830,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,(R Z7078 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4784 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5384,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2729 53),Z6050,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,(R Z4029 u78 78),Z7295,Z281⟩,⟨Z1155,(R Z4888 u78 78),Z1155,Z1155⟩,⟨(R Z2082 u120 120),(R Z5487 u91 91),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2935 121),Z6338,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4330 u91 91) u106 106),(R Z7457 u46 46),(R Z543 u91 91)⟩,⟨Z1365,Z5160,Z1365,Z1365⟩,⟨Z2295,(R Z5670 u106 106),Z2295,Z2295⟩,⟨(R u128 Z3245 128),Z6716,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4629,Z7809,(R u79 Z749 79)⟩,⟨Z1659,(R Z5272 u106 106),Z1659,Z1659⟩,⟨Z2484,(R Z5815 u124 124),Z2484,Z2484⟩,⟨Z3548,Z6888,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3837,Z7119,(R u4 Z144 4)⟩,⟨(R u68 Z1008 68),(R (R Z4805 u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,Z5403,Z1959,Z1959⟩,⟨(R u117 Z2751 117),Z6138,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4134,Z7338,(R u4 Z346 4)⟩,⟨(R u56 Z1192 56),Z5072,(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2160,(R Z5522 u106 106),Z2160,Z2160⟩,⟨(R u57 Z2951 57),Z6426,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4382 u106 106),(R Z7518 u46 46),(R u68 Z583 68)⟩,⟨Z1447,(R Z5180 u124 124),Z1447,Z1447⟩,⟨Z2345,(R Z5706 u124 124),Z2345,Z2345⟩,⟨Z3352,(R Z6744 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4676,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1744,Z5292,Z1744,Z1744⟩,⟨Z2502,Z5837,Z2502,Z2502⟩,⟨Z3596,(R Z6928 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R Z7163 u46 46),(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4825 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2005 103),(R Z5426 u91 91),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2789 117),(R Z6218 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4214 u106 106),Z7383,(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5096 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z5550 u106 106),Z2221,Z2221⟩,⟨(R u57 Z3011 57),Z6514,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4490,(R Z7601 u46 46),(R u79 Z640 79)⟩,⟨(R u30 Z1517 30),Z5203,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2413,(R Z5769 u106 106),Z2413,Z2413⟩,⟨Z3415,Z6784,Z3415,Z3415⟩⟩,⟨⟨Z877,Z4708,Z877,Z877⟩,⟨(R u103 Z1797 103),(R Z5320 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2610 u116 116),Z5862,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3671,Z6979,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7062,(R u65 Z21 65)⟩,⟨Z922,(R (R Z4769 u78 78) u91 91),Z922,Z922⟩,⟨(R u68 Z1853 68),Z5361,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 (R u52 Z2679 52) 56),Z6002,(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z242,(R (R Z4010 u78 78) u106 106),Z7242,Z242⟩,⟨(R Z1126 u94 94),(R Z4874 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u56 Z2042 56),(R Z5473 u91 91),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2920 57),Z6306,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4293,Z7428,(R (R Z488 u78 78) u106 106)⟩,⟨Z1338,Z5137,Z1338,Z1338⟩,⟨Z2258,(R Z5574 u124 124),Z2258,Z2258⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6642,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4600,(R Z7719 u46 46),(R u79 Z736 79)⟩,⟨(R u79 Z1595 79),Z5230,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2446 79),Z5796,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3493,Z6850,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3789,Z7087,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),(R Z4790 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z5389,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2736 53),Z6074,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4039 u78 78) u124 124),Z7302,(R u79 Z315 79)⟩,⟨Z1163,(R Z4893 u78 78),Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R Z5492 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6366,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4340 u91 91),(R Z7470 u46 46),(R u4 Z554 4)⟩,⟨Z1397,Z5165,Z1397,Z1397⟩,⟨(R Z2316 u46 46),Z5678,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6725,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R Z7833 u46 46),(R u79 Z753 79)⟩,⟨(R u65 Z1689 65),Z5277,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2488 128),(R Z5820 u124 124),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3575,Z6895,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3858,(R Z7124 u46 46),(R u4 Z155 4)⟩,⟨Z1023,(R (R (R Z4810 u78 78) u91 91) u124 124),Z1023,Z1023⟩,⟨Z1965,(R Z5409 u124 124),Z1965,Z1965⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6150,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u4 Z353 4),Z4169,Z7347,(R u4 Z353 4)⟩,⟨(R u96 Z1216 96),Z5079,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2194,Z5526,Z2194,Z2194⟩,⟨(R u57 Z2955 57),Z6450,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4394,(R Z7553 u46 46),(R u68 Z590 68)⟩,⟨Z1485,Z5185,Z1485,Z1485⟩,⟨Z2377,(R Z5755 u106 106),Z2377,Z2377⟩,⟨Z3359,Z6755,Z3359,Z3359⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4686,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R Z1762 u106 106),Z5298,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5842,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3603,Z6940,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,Z7179,(R u68 Z173 68)⟩,⟨Z1082,(R Z4844 u78 78),Z1082,Z1082⟩,⟨(R u103 Z2010 103),(R (R Z5444 u91 91) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6242,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4230,Z7389,(R u65 Z418 65)⟩,⟨Z1288,(R Z5101 u91 91),Z1288,Z1288⟩,⟨Z2226,Z5554,Z2226,Z2226⟩,⟨(R u57 Z3015 57),Z6573,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4556 u106 106),(R Z7627 u46 46),(R Z650 u78 78)⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z5208 u91 91),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2428,(R Z5774 u106 106),Z2428,Z2428⟩,⟨Z3422,Z6790,Z3422,Z3422⟩⟩,⟨⟨Z890,(R Z4728 u124 124),Z890,Z890⟩,⟨Z1805,(R Z5325 u91 91),Z1805,Z1805⟩,⟨Z2639,(R Z5872 u124 124),Z2639,Z2639⟩,⟨Z3679,(R Z7005 u46 46),Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R Z7023 u46 46),(R u1 Z8 1)⟩,⟨Z899,(R (R Z4753 u78 78) u91 91),Z899,Z899⟩,⟨(R u4 Z1825 4),Z5332,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2662 u116 116),Z5962,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z186 1),(R Z3978 u78 78),Z7193,(R u1 Z186 1)⟩,⟨Z1099,(R (R Z4861 u78 78) u106 106),Z1099,Z1099⟩,⟨(R u103 Z2018 103),(R (R Z5451 u91 91) u124 124),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2843 117),Z6266,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4244 u124 124),Z7405,(R u65 Z428 65)⟩,⟨(R u30 Z1301 30),Z5108,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2237,Z5560,Z2237,Z2237⟩,⟨(R u52 Z3066 52),(R Z6588 u46 46),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4566 u106 106),(R Z7674 u46 46),(R u30 Z658 30)⟩,⟨Z1566,(R Z5216 u91 91),Z1566,Z1566⟩,⟨(R u103 Z2435 103),(R Z5781 u106 106),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3430,Z6809,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,Z7070,(R u65 Z28 65)⟩,⟨Z941,(R Z4776 u78 78),Z941,Z941⟩,⟨Z1871,(R Z5376 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2721 53),(R Z6014 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z254,(R Z4021 u78 78),(R Z7261 u46 46),Z254⟩,⟨Z1135,(R (R Z4880 u78 78) u124 124),Z1135,Z1135⟩,⟨(R Z2052 u39 39),(R Z5479 u91 91),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2928 57),Z6322,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4310,Z7436,(R Z514 u15 15)⟩,⟨Z1344,(R Z5152 u106 106),Z1344,Z1344⟩,⟨Z2275,Z5580,Z2275,Z2275⟩,⟨(R Z3209 u94 94),Z6662,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4610 u124 124),Z7770,(R u79 Z742 79)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5252,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2463,(R Z5804 u124 124),Z2463,Z2463⟩,⟨Z3505,(R Z6859 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3826,(R Z7103 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u52 (R u4 Z986 4) 52),(R (R Z4796 u78 78) u124 124),(R u52 (R u4 Z986 4) 52),(R u52 (R u4 Z986 4) 52)⟩,⟨(R Z1948 u46 46),Z5395,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2742 117),Z6102,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),(R Z4044 u78 78),Z7320,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1178,(R (R Z4902 u78 78) u124 124),Z1178,Z1178⟩,⟨(R u121 Z2128 121),(R Z5498 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z6382,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4349 u91 91),Z7480,(R u4 Z563 4)⟩,⟨(R Z1415 u32 32),Z5171,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2322,Z5692,Z2322,Z2322⟩,⟨Z3323,Z6734,Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4662 u124 124),Z758,Z758⟩,⟨Z1712,Z5283,Z1712,Z1712⟩,⟨(R u128 Z2494 128),Z5826,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3585,Z6912,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3863,Z7142,(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),(R Z4817 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,Z5417,Z1971,Z1971⟩,⟨(R u53 Z2762 53),Z6186,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4188,Z7365,(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),Z5086,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z5542 u106 106),Z2207,Z2207⟩,⟨(R (R Z2998 u106 106) u124 124),Z6474,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z609,Z4404,(R Z7574 u46 46),Z609⟩,⟨Z1499,(R Z5193 u91 91),Z1499,Z1499⟩,⟨(R Z2398 u78 78),(R Z5761 u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3384,Z6768,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4692,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u39 39),Z5305,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5851 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3639,Z6963,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,Z7042,(R u1 Z13 1)⟩,⟨Z908,(R Z4760 u78 78),Z908,Z908⟩,⟨(R u4 Z1833 4),Z5338,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u52 Z2668 52),Z5974,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3986 u78 78),Z7199,(R u65 Z208 65)⟩,⟨Z1114,(R (R Z4866 u78 78) u106 106),Z1114,Z1114⟩,⟨(R u103 Z2024 103),(R (R Z5465 u91 91) u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2847 117),(R Z6280 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z440,Z4258,Z7414,Z440⟩,⟨Z1316,Z5113,Z1316,Z1316⟩,⟨Z2241,Z5565,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6609,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4578 u106 106) u124 124),(R Z7682 u46 46),(R u30 Z666 30)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5221 u91 91),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2439,(R Z5788 u106 106),Z2439,Z2439⟩,⟨Z3470,Z6824,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7075,(R u65 Z32 65)⟩,⟨(R Z964 u91 91),(R (R Z4781 u78 78) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1903 117),(R Z5381 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2726 53),Z6038,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z277,(R Z4026 u78 78),Z7280,Z277⟩,⟨Z1152,(R Z4884 u78 78),Z1152,Z1152⟩,⟨(R u103 Z2061 103),(R Z5483 u91 91),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2932 121),(R Z6333 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z523,(R Z4321 u91 91),Z7441,Z523⟩,⟨Z1358,Z5157,Z1358,Z1358⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5666 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3234 u64 64),Z6678,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4624,(R Z7791 u46 46),(R u79 Z746 79)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5269 u106 106),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5809,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3543,Z6875,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3830,Z7112,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4801 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,(R Z5400 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2747 117),Z6118,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4048 u78 78),Z7329,(R u4 Z340 4)⟩,⟨Z1182,Z5066,Z1182,Z1182⟩,⟨(R Z2157 u46 46),(R (R Z5506 u91 91) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2948 57),Z6414,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4364 u91 91),Z7509,(R u68 Z577 68)⟩,⟨(R u96 Z1431 96),Z5176,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2334,(R Z5699 u124 124),Z2334,Z2334⟩,⟨Z3339,Z6739,Z3339,Z3339⟩⟩,⟨⟨(R Z780 u15 15),Z4672,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1735,(R Z5289 u124 124),Z1735,Z1735⟩,⟨Z2498,Z5831,Z2498,Z2498⟩,⟨Z3593,Z6921,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,Z7158,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z4821 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,(R Z5423 u91 91),Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6206,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4198,Z7372,(R u68 Z379 68)⟩,⟨(R u57 Z1254 57),(R (R Z5092 u91 91) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2214,(R Z5546 u106 106),Z2214,Z2214⟩,⟨(R u57 Z3002 57),Z6506,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4416,(R Z7584 u46 46),(R u79 Z637 79)⟩,⟨(R u30 Z1508 30),Z5199,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2402,(R Z5766 u106 106),Z2402,Z2402⟩,⟨Z3390,(R Z6775 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z854 65),Z4701,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u39 39),(R Z5313 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2607 u116 116),Z5856,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,Z6976,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,Z7053,(R u1 Z17 1)⟩,⟨Z915,(R (R Z4765 u78 78) u124 124),Z915,Z915⟩,⟨(R u52 (R u4 Z1838 4) 52),Z5355,(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,⟨(R u52 Z2674 52),Z5986,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3992 u78 78) u91 91),Z7232,(R u65 Z219 65)⟩,⟨(R Z1123 u94 94),(R Z4870 u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u103 Z2028 103),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2883 56) u64 64),Z6301,(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z462,Z4288,Z7420,Z462⟩,⟨(R Z1335 u94 94),Z5132,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2248,Z5570,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6630,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4586 u106 106),Z7702,(R u79 Z733 79)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5227,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u79 Z2443 79),(R Z5793 u124 124),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3488,Z6831,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3762,Z7079,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u91 91),(R Z4785 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5385,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2731 53),Z6054,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4032 u78 78),Z7296,(R (R Z303 u15 15) u39 39)⟩,⟨Z1158,(R Z4889 u78 78),Z1158,Z1158⟩,⟨Z2083,(R Z5488 u91 91),Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6350,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,(R (R Z4332 u91 91) u106 106),Z7462,Z546⟩,⟨Z1367,(R Z5162 u124 124),Z1367,Z1367⟩,⟨Z2308,(R Z5671 u106 106),Z2308,Z2308⟩,⟨Z3263,Z6717,Z3263,Z3263⟩⟩,⟨⟨(R u79 Z750 79),(R Z4637 u124 124),(R Z7812 u46 46),(R u79 Z750 79)⟩,⟨(R u1 Z1663 1),(R (R Z5274 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z5816,Z2485,Z2485⟩,⟨Z3550,Z6890,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3840,Z7120,(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R (R Z4806 u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1961,(R Z5405 u124 124),Z1961,Z1961⟩,⟨(R u117 Z2752 117),Z6142,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4164,(R Z7339 u46 46),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R Z5073 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2161 u46 46),Z5523,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2952 57),Z6430,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4384 u106 106),Z7533,(R u68 Z586 68)⟩,⟨(R u30 Z1450 30),Z5181,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2346,Z5707,Z2346,Z2346⟩,⟨Z3353,Z6745,Z3353,Z3353⟩⟩,⟨⟨(R Z784 u32 32),(R Z4681 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨Z2507,Z5838,Z2507,Z2507⟩,⟨Z3599,Z6929,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3878,Z7164,(R u68 Z170 68)⟩,⟨Z1070,(R (R Z4839 u78 78) u106 106),Z1070,Z1070⟩,⟨(R u103 Z2007 103),(R (R Z5428 u91 91) u124 124),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2805 u120 120),Z6222,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4218,(R Z7384 u46 46),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5097 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,Z5551,Z2222,Z2222⟩,⟨(R u57 Z3012 57),(R Z6518 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4493,Z7602,(R u79 Z641 79)⟩,⟨(R u30 Z1518 30),(R Z5205 u124 124),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z5771 u106 106) u124 124),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3417,Z6787,Z3417,Z3417⟩⟩,⟨⟨Z885,(R Z4722 u124 124),Z885,Z885⟩,⟨Z1799,(R Z5321 u91 91),Z1799,Z1799⟩,⟨Z2611,(R Z5866 u124 124),Z2611,Z2611⟩,⟨Z3674,Z6986,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7064 u46 46),(R u65 Z22 65)⟩,⟨Z928,(R Z4770 u78 78),Z928,Z928⟩,⟨(R u68 Z1857 68),Z5362,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u52 Z2680 52),Z6006,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z243,(R (R Z4011 u78 78) u106 106),Z7243,Z243⟩,⟨(R Z1127 u94 94),(R Z4875 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u56 Z2044 56),(R Z5474 u91 91),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2921 57),Z6313,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4294,Z7429,(R Z490 u106 106)⟩,⟨(R Z1339 u94 94),(R Z5148 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2264,Z5575,Z2264,Z2264⟩,⟨Z3158,Z6653,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z737 79),Z4601,Z7720,(R u79 Z737 79)⟩,⟨(R u79 Z1599 79),(R Z5232 u124 124),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z5797,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3495,Z6851,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3803,Z7089,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R Z4791 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z5390,Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6078,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),(R (R Z4040 u78 78) u124 124),(R Z7303 u46 46),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1165,(R (R Z4895 u78 78) u124 124),Z1165,Z1165⟩,⟨(R u121 Z2121 121),(R Z5493 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2940 121),Z6370,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4342 u91 91),Z7474,(R u4 Z555 4)⟩,⟨Z1398,Z5166,Z1398,Z1398⟩,⟨(R Z2318 u46 46),Z5679,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6726,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u79 Z754 79),Z4648,Z7834,(R u79 Z754 79)⟩,⟨(R u65 Z1694 65),Z5278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z5821,Z2489,Z2489⟩,⟨Z3579,(R Z6897 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3859,Z7125,(R u4 Z156 4)⟩,⟨(R u53 Z1027 53),(R (R Z4811 u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z5410,Z1966,Z1966⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6154 u46 46),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4178 u124 124),Z7348,(R u68 Z361 68)⟩,⟨(R u96 Z1219 96),Z5080,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2196,Z5527,Z2196,Z2196⟩,⟨(R u57 Z2956 57),Z6458,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4396,(R Z7557 u46 46),(R u68 Z592 68)⟩,⟨(R Z1495 u94 94),Z5186,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2382,(R Z5756 u106 106),Z2382,Z2382⟩,⟨Z3373,Z6759,Z3373,Z3373⟩⟩,⟨⟨(R u96 Z804 96),Z4687,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1763 u106 106),(R Z5300 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5844 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3613,Z6941,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R Z7184 u46 46),(R u68 Z174 68)⟩,⟨(R u30 Z1087 30),(R (R Z4846 u78 78) u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u103 Z2011 103),(R Z5445 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6246,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4232,(R Z7392 u46 46),(R u65 Z421 65)⟩,⟨(R u30 Z1289 30),Z5103,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2230,(R Z5556 u124 124),Z2230,Z2230⟩,⟨(R u121 Z3036 121),Z6578,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z653,(R Z4558 u106 106),Z7654,Z653⟩,⟨(R (R u30 Z1522 30) u32 32),(R (R Z5212 u91 91) u106 106),(R (R u30 Z1522 30) u32 32),(R (R u30 Z1522 30) u32 32)⟩,⟨(R u103 Z2429 103),(R (R Z5776 u106 106) u124 124),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3424,Z6800,Z3424,Z3424⟩⟩,⟨⟨Z891,Z4730,Z891,Z891⟩,⟨(R u103 Z1808 103),(R Z5326 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2658,Z5895,Z2658,Z2658⟩,⟨Z3691,Z7006,Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35998 ok35998)
