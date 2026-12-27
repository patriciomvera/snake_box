import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s28612 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 138550679928886) (lf 12550758563) (lf 12550758563)) (node (lf 51133264076869) (lf 140754333827084) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153054011731837104) (lf 1153043561404153892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 13624369291) (lf 17046683655) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447573) (lf 1144013269854748716) (lf 103916265447573) (lf 103916265447573)) (node (lf 104576584825607806998102042) (lf 124807724630084) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16443449529) (lf 990896384243367998) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825410071) (lf 963872580610506757) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150619963546) (lf 9371783759039157452854) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025212121) (lf 1153018271159943182) (lf 123710025212121) (lf 123710025212121)) (lf 3227907)) (node (node (lf 87650737709102135901454371) (lf 1144034161180262490) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973286981) (lf 1080981565829988436) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 8560280126788628873242) (lf 893027) (lf 893027)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 12819193999) (lf 125358150811726) (lf 12819193999) (lf 12819193999)) (node (lf 103367511432038939215151174) (lf 15234940950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 8560118009296671146032) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 119855827861548) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 1080981565829988396) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817045) (lf 140752723673156) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089211) (lf 7969876249829001691198) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 1008919575154917454) (lf 14564139161) (lf 14564139161)) (node (lf 17114325179) (lf 9372026953419035902006) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 6789140490831622602772) (lf 1876195) (lf 1876195)) (lf 3293453)) (node (node (lf 125906229469349) (lf 1144039658134208517) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 8265123247394833252438) (lf 1663171) (lf 1663171)) (node (lf 1958115) (lf 101165807632416) (lf 1958115) (lf 1958115)) (lf 3375445))) (node (node (node (lf 1237127) (lf 12483354682) (lf 1237127) (lf 1237127)) (node (lf 16174686377) (lf 126458199326806) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 1022408385884373028) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072821) (lf 122057602613296) (lf 2072821) (lf 2072821))) (node (node (lf 1812127763) (lf 98961684070405) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1144046255204073516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 990910671921840216) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513900345000124) (lf 122060555403356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805797005) (lf 126452897726548) (lf 10805797005) (lf 10805797005)) (node (lf 14161600707) (lf 8412697184591615311930) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 120956211920916) (lf 1892455) (lf 1892455)) (lf 3244315)) (node (node (lf 15503646887) (lf 12482723884) (lf 15503646887) (lf 15503646887)) (node (lf 120959836651660) (lf 8855473103149164445786) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175177957) (lf 8191210140623480274976) (lf 16175177957) (lf 16175177957)) (lf 3375457))) (node (node (node (lf 1384601) (lf 15301640199) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 131956697071716) (lf 12282388627) (lf 12282388627)) (node (lf 12691760790363645214744) (lf 1022418282294476848) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023607) (lf 8191210153817619808312) (lf 2023607) (lf 2023607))) (node (node (lf 12147925139) (lf 981884783251111990) (lf 12147925139) (lf 12147925139)) (node (lf 833265998702641304) (lf 8855419039062914973748) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202699612367) (lf 91268860657676) (lf 140202699612367) (lf 140202699612367)) (lf 9445881521099734106334)) (node (node (lf 14832607381) (lf 1135024762768031830) (lf 14832607381) (lf 14832607381)) (node (lf 113812943986883) (lf 1144027563506171982) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454227529) (lf 855787293360242710) (lf 62129454227529) (lf 62129454227529)) (lf 3391789)) (node (node (lf 15637749927) (lf 119858847760436) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092016033906830) (lf 9298240002412830916708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 7969786163542802956324) (lf 17114718439) (lf 17114718439)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 11068532859376786292772) (lf 117660227125306) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995510293) (lf 1044959917650018318) (lf 51132995510293) (lf 51132995510293)) (node (lf 958547) (lf 8560118003799113007142) (lf 958547) (lf 958547))) (node (node (lf 1206973497100812292) (lf 100064484048940) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915996881045) (lf 981886979388424236) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510733439179) (lf 124809066807384) (lf 121510733439179) (lf 121510733439179)) (node (lf 15638143161) (lf 999906882033008708) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972893717) (lf 1026922976333217797) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021045) (lf 963870381587464246) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179297) (lf 8117423154432903200782) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 1080983764853276756) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 91270202834976) (lf 909411) (lf 909411)) (lf 3277119))) (node (node (node (lf 172037) (lf 117656804573189) (lf 172037) (lf 172037)) (node (lf 855780697633505422) (lf 139651802185806) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 103367511432038389123694614) (lf 1044959918186889238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 972880885416919088) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 126452763508780) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855638) (lf 1135026961187029036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 1022438074980466758) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 122058542137406) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1270046982567772170) (lf 1035941173053407310) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228325409) (lf 8855364999165921312826) (lf 4228325409) (lf 4228325409)) (node (lf 1876069) (lf 1153018271562596372) (lf 1876069) (lf 1876069)) (lf 3178773)) (node (node (lf 1026919682161262724) (lf 1080990363466727526) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14698537163) (lf 8855446079352376918102) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 8560118000500578123808) (lf 1859787) (lf 1859787)) (lf 3408215))) (node (node (node (lf 79791760605869320014184452) (lf 1089620) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 15235055652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 8191345257408394657840) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 1026919680013271092) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 837768492375031860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909938767) (lf 1044959922884509788) (lf 52232909938767) (lf 52232909938767)) (node (lf 69826438225983) (lf 17181687902) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684845205) (lf 139646433132549) (lf 12684845205) (lf 12684845205)) (node (lf 55531042021443) (lf 8412724206189379584058) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 7231844335302459260950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244321)) (node (node (lf 3288670247) (lf 14630469676) (lf 3288670247) (lf 3288670247)) (node (lf 129757137633420) (lf 9372081016405773746266) (lf 129757137633420) (lf 129757137633420)) (node (lf 1941733) (lf 118757993938976) (lf 1941733) (lf 1941733)) (lf 3375461))) (node (node (node (lf 1138699) (lf 15435874311) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 138553901154406) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 1022435874480783408) (lf 14564384969) (lf 14564384969)) (node (lf 16577781975) (lf 120958627840056) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256632912558071889926) (lf 1026920779524898870) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909018) (lf 8855464075059188760628) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144037465621479638) (lf 101164465455116) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9408965512754617893054)) (node (node (lf 990895282853200020) (lf 1144031962157006934) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 118211393151171) (lf 8265123242996786741326) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257893) (lf 990895282181603350) (lf 15638257893) (lf 15638257893)) (lf 3522861)) (node (node (lf 12416589993) (lf 131953475846196) (lf 12416589993) (lf 12416589993)) (node (lf 5704933443) (lf 9372026979807314968678) (lf 5704933443) (lf 5704933443)) (node (lf 2089199) (lf 7231952429390097743908) (lf 2089199) (lf 2089199)) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 12819243179) (lf 126456320278586) (lf 12819243179) (lf 12819243179)) (node (lf 102762974708232082422267924) (lf 15234924564) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974899) (lf 8191246172719034187814) (lf 974899) (lf 974899))) (node (node (lf 1187981) (lf 113254932512773) (lf 1187981) (lf 1187981)) (node (lf 9002839869819446395028) (lf 1144027563506122796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 127558584074344) (lf 122610245001371) (lf 122610245001371)) (node (lf 1108019664322756792) (lf 14765490268) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10268893333) (lf 1144016568389681157) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 9298122883533751631926) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 5903633724897170210836) (lf 141302345441441) (lf 141302345441441)) (lf 3211529)) (node (node (lf 55528357437477) (lf 1135030260326170720) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638143177) (lf 1080987063388209236) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 96767761055776) (lf 811051) (lf 811051)) (lf 3473729))) (node (node (node (lf 1220741) (lf 1089580) (lf 1220741) (lf 1220741)) (node (lf 1071961176731336846) (lf 15301640276) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122610110881991) (lf 1022439171539320858) (lf 122610110881991) (lf 122610110881991)) (node (lf 1728691) (lf 104465416306736) (lf 1728691) (lf 1728691))) (node (node (lf 10805715087) (lf 138547525812268) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957911) (lf 1144037459110920236) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 15235514460) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065690716) (lf 17181474884) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550627475) (lf 1144027563976278094) (lf 12550627475) (lf 12550627475)) (node (lf 175926021652512) (lf 1008908577555513402) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598678076773038304280612) (lf 882808890990297108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293461)) (node (node (lf 10847144904496058220550) (lf 1135039056553410672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832722117) (lf 9298239994716249522262) (lf 14832722117) (lf 14832722117)) (node (lf 9224444023323630321834) (lf 972880884343177248) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277145))) (node (node (node (lf 1646727) (lf 14362001415) (lf 1646727) (lf 1646727)) (node (lf 3959840803) (lf 138553095848026) (lf 3959840803) (lf 3959840803)) (node (lf 9076770979996205891734) (lf 140754334023716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 12617973816) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 1080962875541815348) (lf 12013756563) (lf 12013756563)) (node (lf 3825639449) (lf 9371783757939645825076) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195735) (lf 140753059471464) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544365527102) (lf 1153043565162250332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832607387) (lf 981902372551442437) (lf 14832607387) (lf 14832607387)) (node (lf 15369576645) (lf 8855464078357723643962) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 846766899965755414) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178789)) (node (node (lf 3825541157) (lf 16107044908) (lf 3825541157) (lf 3825541157)) (node (lf 12322920488879339945998) (lf 8855473106447699329120) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 17181179936) (lf 7584211023) (lf 7584211023)) (lf 3506533))) (node (node (node (lf 1812062219) (lf 16107044871) (lf 1812062219) (lf 1812062219)) (node (lf 11363716796102272647188) (lf 139654889193596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008925627905540248) (lf 124807187726392) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17249001689) (lf 8117540271112959230008) (lf 17249001689) (lf 17249001689))) (node (node (lf 118209782145171) (lf 1135007170581987382) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559987) (lf 9372026952319524274228) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 8117423153333391573004) (lf 1843297) (lf 1843297)) (lf 17249067233)) (node (node (lf 1318945) (lf 1026940570868416602) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 8855446074954330406990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145189) (lf 17181098006) (lf 16175145189) (lf 16175145189)) (lf 3522869)) (node (node (lf 1400875) (lf 113261912113206) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1022398488668962828) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510992432) (lf 140750106165284) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539313)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 12819243151) (lf 13825114190) (lf 12819243151) (lf 12819243151)) (node (lf 52232775721031) (lf 1022407285433204758) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 101166881374256) (lf 2023669) (lf 2023669))) (node (node (lf 9731956875) (lf 9060384812) (lf 9731956875) (lf 9731956875)) (node (lf 34638441930803) (lf 126450682986540) (lf 34638441930803) (lf 34638441930803)) (node (lf 9224371956933029609626) (lf 1044959920871243838) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1040507) (lf 999917877149286488) (lf 1040507) (lf 1040507))) (node (node (lf 12416393365) (lf 963883578881130574) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 9371972910223507357750) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214430691488) (lf 6789122476433113088020) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3326217)) (node (node (lf 88255274414891845003001860) (lf 1035953267547095140) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302214667) (lf 1135033558256894036) (lf 5302214667) (lf 5302214667)) (node (lf 1941731) (lf 8560081971703559094304) (lf 1941731) (lf 1941731)) (lf 3342661))) (node (node (node (lf 188423) (lf 12214902838) (lf 188423) (lf 188423)) (node (lf 3288702993) (lf 17046683732) (lf 3288702993) (lf 3288702993)) (node (lf 119311441649815) (lf 15235022880) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 107763951239216) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879587985) (lf 139647037456428) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 1144039658134208556) (lf 135802102669463) (lf 135802102669463)) (node (lf 2072797) (lf 15571116136) (lf 2072797) (lf 2072797)) (node (lf 139104664395965) (lf 17181491270) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698373275) (lf 119855827861588) (lf 14698373275) (lf 14698373275)) (node (lf 13356277955) (lf 8855401027962940342330) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 999902481302142996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227927)) (node (node (lf 12282306727) (lf 1144046255808168048) (lf 12282306727) (lf 12282306727)) (node (lf 14832672909) (lf 8855446081551400173658) (lf 14832672909) (lf 14832672909)) (node (lf 7584194605) (lf 140750106132512) (lf 7584194605) (lf 7584194605)) (lf 3473755))) (node (node (node (lf 1646725) (lf 14630838362) (lf 1646725) (lf 1646725)) (node (lf 12148170915) (lf 131956428636256) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 16845684774) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 140750106329144) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122323) (lf 927841587856785462) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416639145) (lf 1035926877187506228) (lf 12416639145) (lf 12416639145)) (node (lf 140202833862871) (lf 84671790792716) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887647)) (node (node (lf 12684894349) (lf 1008923973335646294) (lf 12684894349) (lf 12684894349)) (node (lf 98530627489893313900199942) (lf 9372026955618059157562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 8117360108436166410262) (lf 1908841) (lf 1908841)) (lf 3227943)) (node (node (lf 7046897705) (lf 102266661453876) (lf 7046897705) (lf 7046897705)) (node (lf 999912930287337614) (lf 9372026976508780085344) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 6789149506826970382372) (lf 16175194343) (lf 16175194343)) (lf 3457383))) (node (node (node (lf 11476770955) (lf 16912449543) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 981883680853491756) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961290) (lf 16845832248) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248985321) (lf 1153043562746331192) (lf 17248985321) (lf 17248985321))) (node (node (lf 963870386017198214) (lf 927843786745823290) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916399648923) (lf 8043618185729653817398) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800609) (lf 7305586271203111387150) (lf 53332555800609) (lf 53332555800609)) (lf 17248952545)) (node (node (lf 15100813465) (lf 1080983766396960858) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 9298194954321929224270) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 8117360110635189665818) (lf 16175145161) (lf 16175145161)) (lf 3227961)) (node (node (lf 3959775243) (lf 123157516910646) (lf 3959775243) (lf 3959775243)) (node (lf 14698569875) (lf 15234859020) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314353) (lf 8117540260117842952228) (lf 141303419314353) (lf 141303419314353)) (lf 3473779))))) (node (node (node (node (node (lf 548875) (lf 3187075) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 139650191573046) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 1022407284896333838) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011731804336) (lf 6789194543922755797030) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7453250302387237781643) (lf 17046757502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 837769590141796396) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350227) (lf 124807858847814) (lf 122610379350227) (lf 122610379350227)) (node (lf 17248887001) (lf 1044939579771912254) (lf 17248887001) (lf 17248887001))) (node (node (lf 5972893719) (lf 981886979388424197) (lf 5972893719) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 8486430115492035936310) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490653) (lf 101164599672846) (lf 141302345490653) (lf 141302345490653)) (lf 3260675)) (node (node (lf 11208532131) (lf 1026943869269082208) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 1135024762163740756) (lf 7047028805) (lf 7047028805)) (node (lf 1007725) (lf 90170691190816) (lf 1007725) (lf 1007725)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 1105925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819161231) (lf 126457662455886) (lf 12819161231) (lf 12819161231)) (node (lf 103366625961301253300994070) (lf 16845553686) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023651) (lf 1153022671488221232) (lf 2023651) (lf 2023651))) (node (node (lf 1140973581) (lf 123154228576300) (lf 1140973581) (lf 1140973581)) (node (lf 34638307680279) (lf 1144031961552699436) (lf 34638307680279) (lf 34638307680279)) (node (lf 68725987057755) (lf 15235334214) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056411) (lf 8117450202418946539582) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 1008919575289135182) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9372080996614564446262) (lf 17114325175) (lf 17114325175)) (node (lf 1892579) (lf 7231862348601457147924) (lf 1892579) (lf 1892579)) (lf 3162383)) (node (node (lf 810740302977712260) (lf 1144039658604183652) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1794251) (lf 8855419057754612645974) (lf 1794251) (lf 1794251)) (node (lf 2056431) (lf 7969822190140798730272) (lf 2056431) (lf 2056431)) (lf 3424597))) (node (node (node (lf 1368199) (lf 13825515598) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 131955757547606) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068487) (lf 1022413883442593828) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007269) (lf 127555160834096) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 98965106884660) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1144052852273938476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001999) (lf 1022438076188426328) (lf 53332690001999) (lf 53332690001999)) (node (lf 9335178535360133824700) (lf 127558113624156) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684894363) (lf 131948912214021) (lf 12684894363) (lf 12684894363)) (node (lf 14161633475) (lf 8855419042361449857082) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127207) (lf 122055723565076) (lf 65427989127207) (lf 65427989127207)) (lf 3277083)) (node (node (lf 8486322021408760414342) (lf 13825065004) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129755929673868) (lf 9298194960918998990938) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980517101) (lf 1153025968949411872) (lf 16980517101) (lf 16980517101)) (lf 3408225))) (node (node (node (lf 1646745) (lf 15301927012) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 138553766936676) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 124807187660848) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 1153025970560024632) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147957909) (lf 981884783385329718) (lf 12147957909) (lf 12147957909)) (node (lf 1531963) (lf 9371927873127721943092) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 96766418878476) (lf 140202699579599) (lf 140202699579599)) (lf 9445881521099734106302)) (node (node (lf 14832607373) (lf 1135024762902249558) (lf 14832607373) (lf 14832607373)) (node (lf 118210990497987) (lf 8043744299713359953998) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227497) (lf 891816090379272214) (lf 62129454227497) (lf 62129454227497)) (lf 3440941)) (node (node (lf 11879653541) (lf 123157382692916) (lf 11879653541) (lf 11879653541)) (node (lf 1728595) (lf 9372026978707803340900) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 8117360116132747804708) (lf 16040911055) (lf 16040911055)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292748) (lf 119859250413626) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632900) (lf 1022407285298987028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958515) (lf 12617826342) (lf 958515) (lf 958515))) (node (node (lf 1206988890263601156) (lf 100064618266668) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6936804533563976614036) (lf 1008908577555300396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510733439131) (lf 124809335242844) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153056760913527000) (lf 972886383780364358) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3825475609) (lf 1026922978548154426) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 1080963973643927606) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490593) (lf 8117459183229922230286) (lf 141302345490593) (lf 141302345490593)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 1080987063388209157) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 1144034160575987796) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 1153012774809681952) (lf 909387) (lf 909387)) (lf 3350935))) (node (node (node (lf 303109) (lf 119855827861509) (lf 303109) (lf 303109)) (node (lf 1071961176731369638) (lf 14362001492) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122610110882003) (lf 1022407285701640218) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056403) (lf 990895283926433840) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 131948911886341) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407757334) (lf 1144034160575987756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 140752723689542) (lf 15101305051) (lf 15101305051)) (node (lf 14020088513050675347548) (lf 17181425726) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1270064574753816586) (lf 1080977169327194190) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228259873) (lf 9298086856935755857978) (lf 4228259873) (lf 4228259873)) (node (lf 57731139018789) (lf 101165002326036) (lf 57731139018789) (lf 57731139018789)) (lf 3195157)) (node (node (lf 1026919682362613892) (lf 1135033558861054054) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13893197963) (lf 9371954913417183887446) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 1153022670414479392) (lf 1859755) (lf 1859755)) (lf 3424599))) (node (node (node (lf 1187975) (lf 688135) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 1022438072698765348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443547829) (lf 1153042462697816112) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 1026919680147488820) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 8264979113515059462196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 140752723869788) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 17181769832) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832328853) (lf 139646903238740) (lf 14832328853) (lf 14832328853)) (node (lf 55531042054213) (lf 8855446063959214129210) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 87970996813846) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277089)) (node (node (lf 3825541159) (lf 15033172012) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 8855464099248444571744) (lf 1695823) (lf 1695823)) (node (lf 2072813) (lf 120957017227296) (lf 2072813) (lf 2072813)) (lf 3391845))) (node (node (node (lf 1006739467) (lf 15436144742) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 139653412798566) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384921) (lf 1044959919931719728) (lf 14564384921) (lf 14564384921)) (node (lf 16577781943) (lf 122058139484216) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777027746147745798) (lf 1035927978779656246) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104751532957843482) (lf 9371972909123995729972) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144037465621479630) (lf 8560117989505461846028) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 17249067261)) (node (node (lf 990895282853200012) (lf 1008926172224684122) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 127007486173379) (lf 9371927887421373104206) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175145191) (lf 999902481436360726) (lf 16175145191) (lf 16175145191)) (lf 3375413)) (node (node (lf 15637815465) (lf 138550545711156) (lf 15637815465) (lf 15637815465)) (node (lf 5704933395) (lf 9372081023002843512934) (lf 5704933395) (lf 5704933395)) (node (lf 1958095) (lf 7305739405685070168100) (lf 1958095) (lf 1958095)) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 11879669903) (lf 131953878499386) (lf 11879669903) (lf 11879669903)) (node (lf 102762974726246480931749908) (lf 16845537300) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 122056931524646) (lf 811059) (lf 811059))) (node (node (lf 1171471) (lf 113258623778860) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 119852807913516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410684874907) (lf 17181728956) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153056760108089528) (lf 14899707998) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805780631) (lf 1144016568389681159) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 9371927874227233570870) (lf 4228341815) (lf 4228341815)) (node (lf 1153045214564942040) (lf 6789077440436839301140) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227913)) (node (node (lf 55528894341157) (lf 1135030260460388448) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 1080989262411497556) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 7969786161343779700768) (lf 614443) (lf 614443)) (lf 3522881))) (node (node (node (lf 1351813) (lf 1105964) (lf 1351813) (lf 1351813)) (node (lf 1071961176328683662) (lf 15435874388) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 135804653084887) (lf 1044959918455324698) (lf 135804653084887) (lf 135804653084887)) (node (lf 9224480056518695862450) (lf 7969849220534656024624) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456911) (lf 139646432804869) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091735) (lf 1035953265466703916) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980386013) (lf 16846127196) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 118760544075846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14698111123) (lf 1144027564110495822) (lf 14698111123) (lf 14698111123)) (node (lf 175926021586976) (lf 1026922976333430842) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598382910851810972958756) (lf 12617678868) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3326229)) (node (node (lf 10847144912192706764806) (lf 1144046255204073477) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13624713357) (lf 9372026971011221946454) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 990895282852692000) (lf 1941613) (lf 1941613)) (lf 3359067))) (node (node (node (lf 1187973) (lf 14362402902) (lf 1187973) (lf 1187973)) (node (lf 3959840787) (lf 139652607492186) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061472918) (lf 124807187578918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 972880885953790008) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 1135006071070359604) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 8486430114392524308532) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025195727) (lf 6051198665889813790732) (lf 123710025195727) (lf 123710025195727)) (lf 115457101795695841518534718)) (node (node (lf 10805747853) (lf 981902375437156438) (lf 10805747853) (lf 10805747853)) (node (lf 1026930679425286276) (lf 9371972912422530613306) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 1153011674626949142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195173)) (node (node (lf 7046766629) (lf 16912449580) (lf 7046766629) (lf 7046766629)) (node (lf 122609439694991) (lf 9298194964217533874272) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735143) (lf 1153040262600785952) (lf 8523735143) (lf 8523735143)) (lf 3359079))) (node (node (node (lf 2885902347) (lf 16107233392) (lf 2885902347) (lf 2885902347)) (node (lf 11363716797751741415444) (lf 837768490630152236) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1794139) (lf 1022421581366280248) (lf 1794139) (lf 1794139)) (node (lf 17249001657) (lf 8191345261806441168952) (lf 17249001657) (lf 17249001657))) (node (node (lf 819738705199775878) (lf 1144014369836744758) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105016045559979) (lf 9372080995515052818484) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690051161) (lf 107761535320076) (lf 53332690051161) (lf 53332690051161)) (lf 141304358904033)) (node (node (lf 6509830169) (lf 1035947769988956250) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 9298167932724164952142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 87971265249306) (lf 132506789388489) (lf 132506789388489)) (lf 3408183)) (node (node (lf 3020251171) (lf 12214501430) (lf 3020251171) (lf 3020251171)) (node (lf 14430134467) (lf 1022405085738827788) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662171696) (lf 1153029267752779812) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3359091)))) (node (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 16040583345) (lf 117661569302606) (lf 16040583345) (lf 16040583345)) (node (lf 52232775720983) (lf 1022408384944848918) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 7969822198936891752496) (lf 2007267) (lf 2007267))) (node (node (lf 13892722831) (lf 117656670355500) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 131948912214060) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224362949183415074970) (lf 15235317828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1007707) (lf 999920076172542044) (lf 1007707) (lf 1007707))) (node (node (lf 14563877013) (lf 963883579015348302) (lf 14563877013) (lf 14563877013)) (node (lf 1432213954964701238) (lf 9298194941127789690934) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 827491) (lf 87970862596116) (lf 827491) (lf 827491)) (lf 3178765)) (node (node (lf 99517145063587) (lf 1080989262411497477) (lf 99517145063587) (lf 99517145063587)) (node (lf 6107521091) (lf 1144040757645852756) (lf 6107521091) (lf 6107521091)) (node (lf 2056429) (lf 1153018272367902752) (lf 2056429) (lf 2056429)) (lf 3211591))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (node (lf 7583703085) (lf 119861129461846) (lf 7583703085) (lf 7583703085)) (node (lf 135804250415255) (lf 16845635616) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 108863462883376) (lf 7852564565) (lf 7852564565))) (node (node (lf 1204243) (lf 819754097153851444) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1135033558256893996) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 16846225512) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 120960775323736) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120409073868939) (lf 123154362794068) (lf 120409073868939) (lf 120409073868939)) (node (lf 13624713411) (lf 9298122885732774887482) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 7231979442191768993812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277079)) (node (node (lf 12282290339) (lf 1144052852877934716) (lf 12282290339) (lf 12282290339)) (node (lf 15906414733) (lf 9298167939321234718810) (lf 15906414733) (lf 15906414733)) (node (lf 8389501029) (lf 104464342564896) (lf 8389501029) (lf 8389501029)) (lf 3490139))) (node (node (node (lf 1253521) (lf 15033475168) (lf 1253521) (lf 1253521)) (node (lf 12148170899) (lf 138553498501216) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 1022435873809694758) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089207) (lf 104465953177656) (lf 2089207) (lf 2089207))) (node (node (lf 46732801155093) (lf 100061195714565) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 1080962874132299828) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862863) (lf 87970325725196) (lf 140202833862863) (lf 140202833862863)) (lf 141304358887615)) (node (node (lf 14832607393) (lf 1026938371710943318) (lf 14832607393) (lf 14832607393)) (node (lf 98531217785703672605851654) (lf 9372080998813587701818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1153018271696814102) (lf 62129454243941) (lf 62129454243941)) (lf 3309863)) (node (node (lf 11342766245) (lf 113261777895476) (lf 11342766245) (lf 11342766245)) (node (lf 1071970524325265550) (lf 9372081019704308629600) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114734831) (lf 846768000416923684) (lf 17114734831) (lf 17114734831)) (lf 3211625))) (node (node (node (lf 10403045515) (lf 16912539772) (lf 10403045515) (lf 10403045515)) (node (lf 103915996995749) (lf 1008905279020367916) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825608357357961242) (lf 1044959920468590648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248985305) (lf 882809993186279486) (lf 17248985305) (lf 17248985305))) (node (node (lf 963870385950048390) (lf 927843786880041018) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 8264979114614571089974) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457348696) (lf 87970459942926) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1157564759124345056)) (node (node (lf 15100813457) (lf 1135026961791287386) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 9371981930616901648462) (lf 4899528773) (lf 4899528773)) (node (lf 16175145129) (lf 855787293628678170) (lf 16175145129) (lf 16175145129)) (lf 3309881)) (node (node (lf 1400995) (lf 125356540198966) (lf 1400995) (lf 1400995)) (node (lf 981902380672499858) (lf 16845471756) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153054011731837160) (lf 1153040262869221412) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3506547))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 113262180548666) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327403610181) (lf 15234875406) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011597586608) (lf 96768163708966) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1155085) (lf 98959536521221) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 1008906378532012076) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350219) (lf 1859772) (lf 122610379350219) (lf 122610379350219)) (node (lf 17248886969) (lf 972885284268736580) (lf 17248886969) (lf 17248886969))) (node (node (lf 2214797333) (lf 981886982274367546) (lf 2214797333) (lf 2214797333)) (node (lf 9224227823600260169882) (lf 9298086854736732602422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025212065) (lf 855787292823371790) (lf 123710025212065) (lf 123710025212065)) (lf 3293443)) (node (node (lf 11476967587) (lf 1026943867054456839) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 1144031961552699476) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 1153011675298037792) (lf 893003) (lf 893003)) (lf 3506491))) (node (node (node (lf 1089541) (lf 9060057093) (lf 1089541) (lf 1089541)) (node (lf 16040583335) (lf 131955220676686) (lf 16040583335) (lf 16040583335)) (node (lf 103367511432038939215151126) (lf 1022435872735952918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 855787295105073200) (lf 2023635) (lf 2023635))) (node (node (lf 2214731791) (lf 125351036813317) (lf 2214731791) (lf 2214731791)) (node (lf 30239992635415) (lf 1008926169741606956) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605909) (lf 16845946950) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056379) (lf 118760007204926) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707987) (lf 1026933971449659397) (lf 50031738707987) (lf 50031738707987)) (node (lf 139650796044470) (lf 8043708259921224646714) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859779) (lf 1153011674492731412) (lf 1859779) (lf 1859779)) (lf 3211535)) (node (node (lf 1026913085091496068) (lf 1144039658738401380) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1663115) (lf 9371927891819419615318) (lf 1663115) (lf 1663115)) (node (lf 1958091) (lf 8117396142730743578656) (lf 1958091) (lf 1958091)) (lf 3473749))) (node (node (node (lf 1630343) (lf 13825531982) (lf 1630343) (lf 1630343)) (node (lf 131953274978448) (lf 138552827412566) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976533143) (lf 1022418281489170468) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007221) (lf 17181311024) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 963869282075574277) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9371765743541136310324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701911) (lf 1044959922616074328) (lf 69825498701911) (lf 69825498701911)) (node (lf 2089087) (lf 17181671516) (lf 2089087) (lf 2089087))) (node (node (lf 14832378011) (lf 131950455947348) (lf 14832378011) (lf 14832378011)) (node (lf 8338874188302428700867) (lf 9298140900131284402234) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 17181081620) (lf 57731273252903) (lf 57731273252903)) (lf 3178785)) (node (node (lf 1384489) (lf 688172) (lf 1384489) (lf 1384489)) (node (lf 129757137682572) (lf 9371981937213971415130) (lf 129757137682572) (lf 129757137682572)) (node (lf 1974509) (lf 107762877497376) (lf 1974509) (lf 1974509)) (lf 3490145))) (node (node (node (lf 1646761) (lf 15435874309) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 139653278580836) (lf 12550824083) (lf 12550824083)) (node (lf 12691792317210304249880) (lf 1022424879364341808) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783959) (lf 107764488110136) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 1008906381015384118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 32439015923739) (lf 8855446060660679245876) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918371161194702) (lf 1153018271025725452) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099733975230)) (node (node (lf 846764701211852940) (lf 1144031961552699397) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 118211393167559) (lf 8265105228598277226574) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960348811304) (lf 12617695254) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457325)) (node (node (lf 12416524453) (lf 125356405981236) (lf 12416524453) (lf 12416524453)) (node (lf 5839167571) (lf 9372081021903331885156) (lf 5839167571) (lf 5839167571)) (node (lf 1958119) (lf 1153018272636338212) (lf 1958119) (lf 1958119)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 123157785346106) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762089264516544363790356) (lf 1022413882368851988) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 974947) (lf 990895283255345190) (lf 974947) (lf 974947))) (node (node (lf 1206988890464952324) (lf 102258474057733) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 9002857885867424759972) (lf 1144016568389681196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733373595) (lf 138003474776156) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153056760913526968) (lf 999907981544636486) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 5972959257) (lf 1080966174076698682) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 1144014369366638646) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474265) (lf 120955809267726) (lf 141302345474265) (lf 141302345474265)) (lf 3383707)) (node (node (lf 1351717) (lf 1080987063388209159) (lf 1351717) (lf 1351717)) (node (lf 14564270277) (lf 1026943867054456916) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 6789194540624220913696) (lf 909355) (lf 909355)) (lf 3375425))) (node (node (node (lf 565253) (lf 139647037456389) (lf 565253) (lf 565253)) (node (lf 1071953479747289230) (lf 14630469716) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 119311441748167) (lf 15234973722) (lf 119311441748167) (lf 119311441748167)) (node (lf 1859795) (lf 1044938479454978096) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 131950321729580) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 1035951066443415596) (lf 105015777091763) (lf 105015777091763)) (node (lf 16980353243) (lf 15235481688) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756268) (lf 8117540274411494113342) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1270064576834265106) (lf 1135020364721520718) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825606689) (lf 9371873833230728282170) (lf 3825606689) (lf 3825606689)) (node (lf 64328208785445) (lf 7969822183543728963604) (lf 64328208785445) (lf 64328208785445)) (lf 3227925)) (node (node (lf 1368103) (lf 1135033558995271782) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 9371972927815693402198) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 855787294031331360) (lf 2056395) (lf 2056395)) (lf 3473751))) (node (node (node (lf 1253511) (lf 1106004) (lf 1253511) (lf 1253511)) (node (lf 3959873587) (lf 126458467762266) (lf 3959873587) (lf 3959873587)) (node (lf 8191327264458147414166) (lf 1044959919126413348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 1153043562209460272) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1035926879268028468) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 8412553066105004310580) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 140754334482524) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 1153042465382170712) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684845197) (lf 139646433132551) (lf 12684845197) (lf 12684845197)) (node (lf 11953868501719538221060) (lf 9298167921729048674362) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608413863) (lf 7969714098252183502870) (lf 128108608413863) (lf 128108608413863)) (lf 3359011)) (node (node (lf 7046766631) (lf 15301640236) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 9298185957018279116896) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 122056528871456) (lf 7584211047) (lf 7584211047)) (lf 3424613))) (node (node (node (lf 1812045835) (lf 16107044869) (lf 1812045835) (lf 1812045835)) (node (lf 31339638464533) (lf 138554572243056) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272265) (lf 140752723509296) (lf 15101272265) (lf 15101272265)) (node (lf 16577650871) (lf 127555697705016) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546404981246148614) (lf 1035927978913873974) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104749883086422042) (lf 9371981916323250487348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621446862) (lf 855787292689154060) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 141304359002353)) (node (node (lf 990895282450497676) (lf 1008926172358901850) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 127008023044291) (lf 8412724217184495861838) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257865) (lf 120956346138646) (lf 15638257865) (lf 15638257865)) (lf 3424565)) (node (node (lf 15637881001) (lf 139650057355316) (lf 15637881001) (lf 15637881001)) (node (lf 6107619411) (lf 9372081028500401651824) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 8117396144929766834212) (lf 1974385) (lf 1974385)) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 12819243175) (lf 138550948364346) (lf 12819243175) (lf 12819243175)) (node (lf 102762974726248130400518164) (lf 1022435872601735188) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 17181229094) (lf 679987) (lf 679987))) (node (node (lf 1215980696489771014) (lf 113258757996588) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9002857885867424645268) (lf 123151745450028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675210) (lf 15235268670) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153055660596461752) (lf 2097340) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12416393367) (lf 113255335444485) (lf 12416393367) (lf 12416393367)) (node (lf 8523341883) (lf 8486511180285328752694) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714764448) (lf 7969669061156398088212) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260681)) (node (node (lf 88253503491431971867082756) (lf 1144037459110920199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214723) (lf 1144039658134208596) (lf 5302214723) (lf 5302214723)) (node (lf 109412288176133264657432618) (lf 8117360113933724549152) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3547567))) (node (node (node (lf 1613957) (lf 12080021509) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 16107044948) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1022407286104293408) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 8117423173124600873008) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805715085) (lf 139646903238700) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 1080989262411497516) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843421) (lf 15235530846) (lf 1843421) (lf 1843421)) (node (lf 141304224653501) (lf 120959567364166) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627467) (lf 117653516222469) (lf 12550627467) (lf 12550627467)) (node (lf 175925618933792) (lf 1080966172667183162) (lf 175925618933792) (lf 175925618933792)) (node (lf 107598678076771388835266596) (lf 972880883537870868) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162391)) (node (node (lf 100616656707747) (lf 1144046255673950320) (lf 100616656707747) (lf 100616656707747)) (node (lf 14832722061) (lf 8412724223781565628506) (lf 14832722061) (lf 14832722061)) (node (lf 7584194661) (lf 999902482107449376) (lf 7584194661) (lf 7584194661)) (lf 3391835))) (node (node (node (lf 1253509) (lf 14630469637) (lf 1253509) (lf 1253509)) (node (lf 12282405043) (lf 125359358771296) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1022425978204897318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 990895284463304760) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1144013270325116980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 9371873829932193398836) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862875) (lf 7231790286609372577804) (lf 140202833862875) (lf 140202833862875)) (lf 141304358953183)) (node (node (lf 12684894357) (lf 981902375571374166) (lf 12684894357) (lf 12684894357)) (node (lf 1630279) (lf 9371981919621785370682) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7305658333195195957270) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309861)) (node (node (lf 3825606697) (lf 17046683692) (lf 3825606697) (lf 3825606697)) (node (lf 122609439662223) (lf 9371981940512506298464) (lf 122609439662223) (lf 122609439662223)) (node (lf 7449927759) (lf 1153042461624074272) (lf 7449927759) (lf 7449927759)) (lf 3408231))) (node (node (node (lf 9597722763) (lf 16912449541) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447603) (lf 927840484519739436) (lf 103916265447603) (lf 103916265447603)) (node (lf 52233044189211) (lf 1022424879901212728) (lf 52233044189211) (lf 52233044189211)) (node (lf 16577798361) (lf 8560280143281303289912) (lf 16577798361) (lf 16577798361))) (node (node (lf 963853893275631750) (lf 1144014369366392839) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559963) (lf 7600896327959819272246) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051105) (lf 127552744914956) (lf 53332690051105) (lf 53332690051105)) (lf 17249050865)) (node (node (lf 6509830161) (lf 1035947770123173978) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 9371954909019137376334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 7010555466210603302938) (lf 15638241481) (lf 15638241481)) (lf 3424567)) (node (node (lf 3959791659) (lf 117659958689846) (lf 3959791659) (lf 3959791659)) (node (lf 14430134419) (lf 1022407284762116108) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 1153030367264423972) (lf 141303419363505) (lf 141303419363505)) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 16040468623) (lf 119860592590926) (lf 16040468623) (lf 16040468623)) (node (lf 48934106488855) (lf 124807187447830) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 8117396151526836600880) (lf 2007251) (lf 2007251))) (node (node (lf 13892706443) (lf 117656804573228) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930775) (lf 138546787287084) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 1022438074846249028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007675) (lf 140752253845596) (lf 1007675) (lf 1007675))) (node (node (lf 12416458905) (lf 981897977390645326) (lf 12416458905) (lf 12416458905)) (node (lf 12819325111) (lf 9371981917422762115126) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 7969714097152671875092) (lf 843875) (lf 843875)) (lf 3195149)) (node (node (lf 125905424130211) (lf 1080989263820882020) (lf 125905424130211) (lf 125905424130211)) (node (lf 6107521035) (lf 1144046255204073556) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 846777895753285664) (lf 1941707) (lf 1941707)) (lf 3342663))) (node (node (node (lf 581639) (lf 12482723845) (lf 581639) (lf 581639)) (node (lf 7583703081) (lf 123159664394326) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631495) (lf 1044959918857977888) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 8117459201921619902512) (lf 7852564533) (lf 7852564533))) (node (node (lf 1543675923) (lf 927840488210939956) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 1144040757645852716) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 2097379) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445872513900345131228) (lf 122060286967896) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 981886983751221386) (lf 125351037140997) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 9371909862027747311674) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 7969849205141493235732) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326231)) (node (node (lf 15503515811) (lf 12080021548) (lf 15503515811) (lf 15503515811)) (node (lf 15906611341) (lf 9371954915616207143002) (lf 15906611341) (lf 15906611341)) (node (lf 7315693613) (lf 7969849211738563002400) (lf 7315693613) (lf 7315693613)) (lf 3539291))) (node (node (node (lf 1384593) (lf 15033491552) (lf 1384593) (lf 1384593)) (node (lf 12550856883) (lf 139653010145376) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 1130524463889874982) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023655) (lf 7969849224932702535736) (lf 2023655) (lf 2023655))) (node (node (lf 10182836929063844724740) (lf 100064618512438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 1144013269855010868) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099727) (lf 1153009474932572172) (lf 122610245099727) (lf 122610245099727)) (lf 141304358756543)) (node (node (lf 12684796045) (lf 1035945571099918422) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821732469624815622) (lf 1035941170838667342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 101165136543766) (lf 57731273498665) (lf 57731273498665)) (lf 3326247)) (node (node (lf 11879653543) (lf 12080283700) (lf 11879653543) (lf 11879653543)) (node (lf 1071978770998050958) (lf 8855473108646722584676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 846773497975144484) (lf 16175194319) (lf 16175194319)) (lf 3309929))) (node (node (node (lf 13624270987) (lf 17046683653) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995733) (lf 1080962874132037676) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825608357357895706) (lf 140752723574840) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248985273) (lf 12752224318) (lf 17248985273) (lf 17248985273))) (node (node (lf 1677910037) (lf 102260219002885) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 8855274924974350483510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517664) (lf 7305658328797149446158) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162371)) (node (node (lf 123156108083344) (lf 1135026961925505114) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286983) (lf 9298239990318203011150) (lf 5973286983) (lf 5973286983)) (node (lf 8855486620552901755048) (lf 17181130778) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359035)) (node (node (lf 1532075) (lf 126456051843126) (lf 1532075) (lf 1532075)) (node (lf 48933972369477) (lf 1044959917515800588) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464107210014896) (lf 8560280132286187012132) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3539315))))) (node (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11068262641749675245580) (lf 12482936890) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972254741) (lf 1022439170734014478) (lf 48933972254741) (lf 48933972254741)) (node (lf 974965) (lf 8560081975002093977638) (lf 974965) (lf 974965))) (node (node (lf 9887652990688889487364) (lf 98964972404780) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702591025301) (lf 1144014369366392876) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350171) (lf 2056380) (lf 122610379350171) (lf 122610379350171)) (node (lf 17248755897) (lf 990899682778251332) (lf 17248755897) (lf 17248755897))) (node (node (lf 3825410069) (lf 1008908580038639674) (lf 3825410069) (lf 3825410069)) (node (lf 12685107381) (lf 9371873831031705026614) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490649) (lf 140750105985038) (lf 141302345490649) (lf 141302345490649)) (lf 3416479)) (node (node (lf 12013838499) (lf 1035951066443415559) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 1035947767908483156) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 7231871362397781671968) (lf 892971) (lf 892971)) (lf 3522875))) (node (node (node (lf 106501) (lf 9060384773) (lf 106501) (lf 106501)) (node (lf 16040583311) (lf 138552290541646) (lf 16040583311) (lf 16040583311)) (node (lf 103367511405016791359471638) (lf 1022438071759241238) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 12617908272) (lf 2023603) (lf 2023603))) (node (node (lf 3288473615) (lf 125353251864620) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 1035947767908483116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057749) (lf 1022435875957178438) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 120959030493246) (lf 2072701) (lf 2072701))) (node (node (lf 50031738707979) (lf 1026933973664432206) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228325425) (lf 8265069188806141919290) (lf 4228325425) (lf 4228325425)) (node (lf 1859747) (lf 96766955749396) (lf 1859747) (lf 1859747)) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 1080990363332509798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893198019) (lf 8486511197877514797142) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 8191183119025716002848) (lf 1958059) (lf 1958059)) (lf 3490133))) (node (node (node (lf 335889) (lf 688133) (lf 335889) (lf 335889)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 124807187562532) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 8117540266714912718896) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 981883680853491717) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 7600896326860307644468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 140752723837016) (lf 69825498701903) (lf 69825498701903)) (node (lf 69826975096895) (lf 127558247841886) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10403094669) (lf 138547525812308) (lf 10403094669) (lf 10403094669)) (node (lf 1613893) (lf 9371927876426256826426) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 6789122477532624715798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211553)) (node (node (lf 2751782949) (lf 14362001452) (lf 2751782949) (lf 2751782949)) (node (lf 1062970471896088716) (lf 9372026973210245202010) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484325) (lf 108862389141536) (lf 16980484325) (lf 16980484325)) (lf 3514795))) (node (node (node (lf 7379454317793767374980) (lf 15436128358) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6863008549520194945170) (lf 131956831289446) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272279) (lf 15235153968) (lf 15101272279) (lf 15101272279)) (node (lf 17114783927) (lf 8191246182614638837816) (lf 17114783927) (lf 17114783927))) (node (node (lf 1237015) (lf 1008906381149601846) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 9371954894725486215220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008928926708973774) (lf 7305739392490930634764) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 9445881521099197104318)) (node (node (lf 990879889287708812) (lf 1144031962022789206) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 127007486189767) (lf 9371909873022863589454) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960214593576) (lf 972880883672088598) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506477)) (node (node (lf 15637749925) (lf 126455917625396) (lf 15637749925) (lf 15637749925)) (node (lf 6107603027) (lf 9298240003512342544486) (lf 6107603027) (lf 6107603027)) (node (lf 17114718415) (lf 846777896021721124) (lf 17114718415) (lf 17114718415)) (lf 3375473)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 11068532859376786243596) (lf 125356808634426) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632852) (lf 124807187431444) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 140750106181670) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 102263507337260) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759956) (lf 113255335444524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066907) (lf 124809469460574) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153056760913395896) (lf 14497054808) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 5973155865) (lf 1135009369605242938) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 8486466144289054965814) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345474209) (lf 17181032462) (lf 141302345474209) (lf 141302345474209)) (lf 3178761)) (node (node (lf 29140078338083) (lf 1080987064931844192) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012101) (lf 1035951066443415636) (lf 15638012101) (lf 15638012101)) (node (lf 811083) (lf 846773497706709024) (lf 811083) (lf 811083)) (lf 3408193))) (node (node (node (lf 1155205) (lf 360453) (lf 1155205) (lf 1155205)) (node (lf 1071961176731369614) (lf 15033172052) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 119311441748119) (lf 16845586458) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859763) (lf 140750106263600) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 138547391594540) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957927) (lf 1135030259721961516) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810651) (lf 16846094424) (lf 1810651) (lf 1810651)) (node (lf 1711436586065756252) (lf 1153042463637340222) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1270064576834265098) (lf 1135020364855738446) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 175926021652528) (lf 963872580610719802) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280644) (lf 855787293226024980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277077)) (node (node (lf 10846928731713944436742) (lf 1135039056419192944) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698504331) (lf 9298194958719975735382) (lf 14698504331) (lf 14698504331)) (node (lf 1663147) (lf 12617777184) (lf 1663147) (lf 1663147)) (lf 3211609))) (node (node (node (lf 1384583) (lf 14362386518) (lf 1384583) (lf 1384583)) (node (lf 3691405347) (lf 131956025983066) (lf 3691405347) (lf 3691405347)) (node (lf 9076798002144061571222) (lf 140752723410980) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 855787295641944120) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 1080962874132037637) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 8855274923874838855732) (lf 3825655861) (lf 3825655861)) (node (lf 69825364418639) (lf 1044959923018727518) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902398014) (lf 1153043564893814872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832328845) (lf 139647037456468) (lf 14832328845) (lf 14832328845)) (node (lf 15369543875) (lf 9371954898024021098554) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 1153009475603660822) (lf 135805189808295) (lf 135805189808295)) (lf 3424547)) (node (node (lf 3288670245) (lf 15435874348) (lf 3288670245) (lf 3288670245)) (node (lf 12322920488879339946054) (lf 9371972933313251541088) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8523751535) (lf 127554087092256) (lf 8523751535) (lf 8523751535)) (lf 3457381))) (node (node (node (lf 5033271307) (lf 16107217008) (lf 5033271307) (lf 5033271307)) (node (lf 11363716797751741530148) (lf 139654083887216) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101272217) (lf 140754334122032) (lf 15101272217) (lf 15101272217)) (node (lf 17249001705) (lf 17181376568) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782161559) (lf 1080963975053443126) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124557991190806554) (lf 9298239976024551850036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144036915530088654) (lf 140750105968652) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 17249067249)) (node (node (lf 990895282853150860) (lf 1026940570734198874) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 127008023109831) (lf 8486511193479468286030) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257833) (lf 122055857782806) (lf 15638257833) (lf 15638257833)) (lf 3473717)) (node (node (lf 8560118009301034123428) (lf 102266795671606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107586579) (lf 15235252347) (lf 6107586579) (lf 6107586579)) (node (lf 1657386792662171752) (lf 855787294299766820) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 11879637135) (lf 139650460008506) (lf 11879637135) (lf 11879637135)) (node (lf 1761367) (lf 1044959918052671508) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 846777896827027504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961593089371192508422) (lf 5637505029) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1499191) (lf 125351037141036) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 16845881406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1024123) (lf 990910677894529112) (lf 1024123) (lf 1024123))) (node (node (lf 14563877015) (lf 113258758045774) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 9371954895824997842998) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564941984) (lf 8559982885914686996500) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293449)) (node (node (lf 88255274378863047984037892) (lf 1144037459715145824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 1080990361923141716) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 8191147090228696973344) (lf 1958125) (lf 1958125)) (lf 3178821))) (node (node (node (lf 122887) (lf 12080685108) (lf 122887) (lf 122887)) (node (lf 3288703017) (lf 16912449620) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415303) (lf 124807187529760) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 8191210149419573297200) (lf 8389566549) (lf 8389566549))) (node (node (lf 11879456909) (lf 139646432804871) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1135032458745249836) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 16846143582) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 122059079008326) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111115) (lf 117656804573268) (lf 14698111115) (lf 14698111115)) (node (lf 4765294659) (lf 1144016568389894202) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 990895282047385620) (lf 128108474179749) (lf 128108474179749)) (lf 3211543)) (node (node (lf 127004935774371) (lf 1144046255204073479) (lf 127004935774371) (lf 127004935774371)) (node (lf 15906611397) (lf 8486511200076538052698) (lf 15906611397) (lf 15906611397)) (node (lf 8389533805) (lf 1044938478381236256) (lf 8389533805) (lf 8389533805)) (lf 3440987))) (node (node (node (lf 1384581) (lf 14630821978) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 126458870415456) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 15235072038) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1044938479991849016) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 927841587722567734) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 963869282075836468) (lf 12416639157) (lf 12416639157)) (node (lf 123710025162959) (lf 82472767504396) (lf 123710025162959) (lf 123710025162959)) (lf 141304358953151)) (node (node (lf 14832378005) (lf 1008923973201428566) (lf 14832378005) (lf 14832378005)) (node (lf 56630687948871) (lf 9298239979323086733370) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 96767089967126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162407)) (node (node (lf 7046832169) (lf 100067638165556) (lf 7046832169) (lf 7046832169)) (node (lf 1071978770998051014) (lf 9298240000213807661152) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523735119) (lf 1153043561135718432) (lf 8523735119) (lf 8523735119)) (lf 3424615))) (node (node (node (lf 10403029131) (lf 16912523388) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740197) (lf 98961684070444) (lf 101716973740197) (lf 101716973740197)) (node (lf 51133398212635) (lf 15235219512) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577667257) (lf 1153042463234687032) (lf 16577667257) (lf 16577667257))) (node (node (lf 7896026202252887867526) (lf 1144014369970962486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103916399648939) (lf 7896044233139708969014) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690018337) (lf 17181016076) (lf 53332690018337) (lf 53332690018337)) (lf 17249050849)) (node (node (lf 1297089471455625232) (lf 1080983766262743130) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486466157489772093574) (lf 9371972923417646891086) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241449) (lf 96767358402586) (lf 15638241449) (lf 15638241449)) (lf 3178809)) (node (node (lf 3959775267) (lf 119858981978166) (lf 3959775267) (lf 3959775267)) (node (lf 14698569923) (lf 1022418279878557708) (lf 14698569923) (lf 14698569923)) (node (lf 141303419347121) (lf 17181212708) (lf 141303419347121) (lf 141303419347121)) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 12819194023) (lf 123159127523406) (lf 12819194023) (lf 12819194023)) (node (lf 52232641372183) (lf 1022425977131155478) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8191183127821809025072) (lf 2007219) (lf 2007219))) (node (node (lf 927820697673220230) (lf 119855693643820) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 65425170178103) (lf 139646433132588) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810525) (lf 1044959921273897028) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 140753059151976) (lf 2072827) (lf 2072827))) (node (node (lf 14563942553) (lf 981897977524863054) (lf 14563942553) (lf 14563942553)) (node (lf 140200551866551) (lf 9298239977124063477814) (lf 140200551866551) (lf 140200551866551)) (node (lf 811043) (lf 6493992585651732906004) (lf 811043) (lf 811043)) (lf 3244301)) (node (node (lf 125906229436579) (lf 1135032459349426276) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695947) (lf 1144052852273938516) (lf 1695947) (lf 1695947)) (node (lf 1941675) (lf 7231952427191074488352) (lf 1941675) (lf 1941675)) (lf 3457359))) (node (node (node (lf 1171591) (lf 12483338298) (lf 1171591) (lf 1171591)) (node (lf 7583703057) (lf 125358687682646) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631447) (lf 140752723378208) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 120958090969136) (lf 7852433461) (lf 7852433461))) (node (node (lf 1812111379) (lf 927840488345157684) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 1135039055815114796) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 2097403) (lf 53332690034767) (lf 53332690034767)) (node (lf 9445872513900345131196) (lf 127557845188696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805797013) (lf 125353386082388) (lf 10805797013) (lf 10805797013)) (node (lf 13624729795) (lf 8265123232001670463546) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 8117423157731438084116) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162395)) (node (node (lf 127005875298467) (lf 12214255660) (lf 127005875298467) (lf 127005875298467)) (node (lf 129757137682628) (lf 9371972930014716657754) (lf 129757137682628) (lf 129757137682628)) (node (lf 8389500973) (lf 8117423164328507850784) (lf 8389500973) (lf 8389500973)) (lf 3318163))) (node (node (node (lf 1646737) (lf 15301910628) (lf 1646737) (lf 1646737)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 1044959919260631078) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023639) (lf 8117423177522647384120) (lf 2023639) (lf 2023639))) (node (node (lf 10182981044251920580612) (lf 963870384741597238) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622745) (lf 8486484157588052852788) (lf 12416622745) (lf 12416622745)) (node (lf 140202699612375) (lf 90169349013516) (lf 140202699612375) (lf 140202699612375)) (lf 140204310257855)) (node (node (lf 14832279693) (lf 1080981567373705302) (lf 14832279693) (lf 14832279693)) (node (lf 98531217821735768226848774) (lf 1080977167783460942) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 1153022669743390742) (lf 62129454243913) (lf 62129454243913)) (lf 3375405)) (node (node (lf 12416524455) (lf 117659824472116) (lf 12416524455) (lf 12416524455)) (node (lf 1071978770998018190) (lf 9371981942711529554020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974511) (lf 7231916400593078714404) (lf 1974511) (lf 1974511)) (lf 3359083))) (node (node (node (lf 11476885643) (lf 17046741118) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447589) (lf 1135006070465789996) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584816600607743361050) (lf 124807321976894) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443580633) (lf 972881985733853246) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797335) (lf 102263641767994) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150620029082) (lf 9297996782744185028662) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1585320401457348640) (lf 96766553096206) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3195139)) (node (node (lf 2617548835) (lf 1144034160575987717) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 9372026966613175435342) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 8560262112390119358490) (lf 909421) (lf 909421)) (lf 3391803)) (node (node (lf 1400971) (lf 131953610063926) (lf 1400971) (lf 1400971)) (node (lf 46734814781461) (lf 140752723214348) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587504) (lf 1153042461892509732) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p28612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9241678531204b09bc3e7c7cf0fde1dba811c1f51fa540863e688010ec5407e12482cf054d3c6e78d8616a03b00c4019825505ae0a4280dc193188d40660e38c5ea02f084c10c830496cf01245b3808ca02b17742fd50138bbe17f2808c5db0dc5403e2ec855298df3c4c3c647b38f66205c3e084fa8a73148432185710a7131463f787ce980331bc62882051801151e2e985468e271ffc3898048a01b18d42dd851b0522063429886ad1ff71f34400880c8e6b200c39a4bab88de019a5d2c11d1ff51fd640587f50c2d1c5638a804888cb119406f87af0e5720143954465870211925b3cfff0e212d9605e80ea96c71a845b18b65097a12fc2608b6696cb2d945ba84c917552d9626584cd16c92d8e35186a116c62ef45b484cf17412d8e35186a116c62e942618b6a96c713142638b628e3b045c079412f825e1c72805c37507c11dd64008774a01318f43fbc8010fee185a803c7450e47200c3915005864a08aa801c315062e2bfa800c1f51eb93ffe402871c9ffb047c7fdc0b900cd3fe62b885fa9fef16b41e24ff58e3a201439b4971868e102a397c97112de019a38ac71501be1f943974ff3806a00bc1e14ff1807e08ca771cee3065d3fbe09080669fdb07d41754feb8202043c21246ab9dce18dc2c286aa9fd30fc41a083709fcf0b2c16180cb022a03d27f2c14302a236fa7f1c26504c63e127c9c6a10bd23e4a7f0c69d06323e8a788cf110f653f7e05c817c8f5720043d54fdd8f2a1e1a3ecc7ef0fb13d7634e83191eb93f6e1b785509fb320543be86cd8d321b3430882e69faf1f0c27e4fd59e26201a7e9c69d06263d727e8c3ed097a11e27e7c62f0b613f3640587c29ec314747b04fcb8c9e174c3654fc98166027a7e3c5a90c5a126a7bec3570a8d1f163e28f7c9f8b0e7c1df4fc38d4a3b6c1818edd04c609947c4473f90061cfa7a7cf4f00913b6e35285af0402080c76d477982ee0b4c3a487ff0ef11dee3df877a9f830fb4212470d8e1a1d7a7dfc5c50bf51f8e2e786ca8b2b1f8c2ca4fbd8bb61b827ddc6650dc13ee634b86510d9d3e1e352863104c609947c3849c9f6b1a947da84969f6f1a9425581390932125c2d78fb58c620c12383c70710113ece38688070d593ec60fe85b09f5f1a940fe83210bd21ba431383049f5b1a940fe83210bd20bf431386e89f57205c3d94f7d8d3611f423d858b1ef91b4634c86d09f530dbc76b4fa78bae1b427d2c80910161e3a7d1c6530d9d1f1634b881510321c3438388070f6a3e8a384c7090f893e8e23e847b0b0a18243554fa1819603ea7cfc4590849114e33682ca889b114c312844c9f3b0eac1d380229f373d8c7cb4f9986de19a42ab822307c13e5e34c864f0ba61b322a5c51d0a953e5629185e306de19a42ab4f9386421b8a7c8c3230dc51f7e38687df0b291eee38487ba9ee31a947b84f8f899a1a647c686ab100e1c343d988151dfd3e3626683970bae1a6430386090d963c3c23c4f8b90161ed27c4c3af1f0f0eb40114f85874a0e840114f0f9e1e1ed27c1c0810686034c0114f81847617c27bfc7d710353df630786ca9ef7149429380229ef3194426786ca9eef17c47bac80910161fa27b9cee10fcd3dc618586c29edf173c7b6c6990d993dae11d85f29ed317242d84f678a42191c2e3853a9ecb07f41174f639eae20523ebc8010fad1f863f085949ec30d5c2a54f5f8fb21fbc3d64f5d849a0b9a7adc3e508411b2e34c86ca9eb31ecc7abc817100d3d562f281c29ea7030c0724f518bca3c8a7a7c7e50e293d361308633019e0b127a5c33906e50a5615982e085170a2c30f82949e931cac097c8050e8d04b61f88496819304bc000812c818f032406386329e8f095c17e4f4581e619b407a4f4384aa0b1276bc66b1dad36a631386310895366621584330c6536366d48d8d03b236626d4c1d503ae36a27a0c0d3091e0fea221c54d0716110a79fc18303493cf6322828e867f011419f839f06e13cee6e783831b893ce62f18f37873e16c2221c04308853cd602181df00cd3cce2f483249e630e8c2d84443838600841ba443d888610f43194f2f808a0e2c0334f2d8c8a0a4a795c13f02860a4a794c27f05c13c9e0a9815905251d4e40287529e47076c7914f25823a05f2791c0430306070a790cf1d0d663c7e403870d0efa1fcc17385910c2d3c762c085870c2e0b9c78dc7f710021e0277bc6a309a63bda78cc05b08e13c5e1f2845908413c562f583e09e27205c3be4f11902e1f02787c70710313b6676c849c9ddb146c31e85bd1dd93c3612b82929e171a7c25c86c29e13116427d4f078a4214e2782c7390ffe1c9a781c66d0c653c0635183a309353bfe34c85d7072e1b2c30784789dfb12e43c9c69f0b961904361470b8e161e4a77dc34f00453be635183f109ba3bde1d484949deb1a8c1f884dd07521272777c6390b7e1ab23bfc6991dde1c344038eeb0efe1c1c40c86cf0da2181c2bf86ac9dd70ba43058eea9de72064778c80b0efd3bbe34c877d102a0ba430886ce9ddb064c29a4eeb85d6161c3564ee98d321ecc3da870d0e0e201c40c86ab0afe1b2a3f0c80b0fc13b9e34d83e7094a11e2772c339070e190c1a94ee38f1a3b8640b88149dbf16fc3584edd893618c41814edb89363b661fb83f900453b5e29185e50382155a76ac6670dd13b4e02d80610489) (ReplayFast.packedGroup 6 0x428e25b86bca1433e2c23c509f86aa0f5a84ec5c70c8e1af284dc30b064942662e483511e0d425e3fa88188e9f1eec3a7507d8b8e41f284ac0cb2127045407950918c824032847c1ed0af93f5e25184590d563f5a846c3070605422e769908983d20b82843c22f046207ec0e14e7983fa0bf2726ce791c9942167ac86b2a10716fc3595081896a1462355cf8b0e0e1aaa83fc7350e0541f63238f06a0f70c2c25b86c0a0f3172c35e507780f63f2283ac07b013d41ce1cf83d6a0e317a4837c65b0dc141b62f48fba8dcf17a43734f119e2213f2835c5cb20d312b435e506387523f9a826c5cb0d7d405e2f38fba9e13129c784500d8b9612e435e4fed8bce136c3704fe7895612527e8c1e303553e8e0f5857c9f330f9c7c8c39708f13df620587a30f6d3d0605880669e5313441f884949e43179c3704f1d8f5610821ecc5a507b13bfe19c83749dd718f48264edf8bc63e625b3c02716cd3b7634b900c9db31a5c7904695801e1a525d2cfcd1fcd1aae34b86aa96cb1a8c76c45838b063c7240bc6971dd5202e32a8f7c900b1a9476e4803899a3bfa400c51d20c51ffe3508f908ffb1a9480b47fb80722d922a3c51d0a8d1fe60f48ba48fe71a747f647ef8d363f423f6c6971dbd0a5608a82948fcb1a647d147dd88563d023e9c1e51e511f2e05b824485d71a74175452f8a3614ba06ec02901b9065e0158196833300ac0cc4195805606521a6c02d0699022e013808a810f009c0434089804e0222046c027011903b601c80ec81d700e407540e9807203a204ac0370129025e01b8096836300ec0d841af807606ba0d9c03b0365037e01480de86b700f41ad435d807a0d721acc03d06b10d7e01e835e8d9f1a6436745498a3a15223b0c80b0ec11f1e40587ca8e33205c38c4717902e1c5a3cac8170fa500163f280048e031ffc38047598ffe1d6239cc7ff0e711cb63ff872c8ee31e543b847698f2a1da23d3c7c70f4d16563f785948f9b1fbc3f64181900206023b6c8010ed91e8e40087a28f3320043e6478b8f161e623cec78b0f391efe3df87dc8eb71efc3ad47558f7e1d5237fc8050dfd1bf640186fc8eaf200c3ab46178ffa185a3a7c7fb0c2d1d363fc86168e331fcc30b41818e9e060238bc74d0301012638c80488e231c5c024470f8e220122381c70f0091001638180048e0b1c1400247018e02001237fc6ff00091ed640c880b0f6a12027d3c6991f4d0b9e34e82e685df1a7417742e98d3a0ba2176c69d05d91ace34b86b28d631a5c35846d38d321b4a23ec69b08f9120634d848088f31a6c23c447b8d3611ea23fc69b08fd14c628d85308a67146c29945358a3614d203ec03f00f9415e29290568e3b010438e50478d42411a808c6a120213f2601f8fc8a01f148c8074fb38b8a3eca821c5c520853fa60228fe89f7b1a847de4fbb8d423eea7a2c0411e893d560218f549ea700c47a94f4b808a3d2a7d0c0411f413de62eb8f78825b1a8c0964f478d4a3d1a79fc1db1e7d110e0f084428387010c0e14375808a0dd21b9c04506e50dc6022837086ef01141bb46e58d421b92371c6a10dc51b9e35086e68dc31a8437046e98d421ba276ac6a11da9069601981a489331a8c24c44978d46125a182c6a506091276351849c892b1a8c24a449b8d46126a360c69f0d81062e293818a868b14941a245578a46155a07ac04101e903de02080f681f7010407d40f9808203e204fc03f013d039601880e481e70104079453b8a4214ea29ec5210a79155629185548aa7148c2a945518a4615420d1c033034506ae01981aa834f00cc0d341a9806606a21a9c03506a50bf635282fc85ff1a9417f43018d4a0c02181c6a506053bbe34b8eee8a7f148429f46c38d3e1b0a35fc69f0d7d1af634f86bc968b1a5c5a245398b8214e27e3c6a31f8d3b9601a8ee48dfb1bf4002506786ea14941a08632a0cb18cc06a8deaa04f16ac10182010c6639661f983f5004537ae2d58dea88cb042401684649bd716a40418f7a9b7336e472c832d1c5d37661679027032637ac2a28dd8a0c7174c2a450618c36188c345407d80fa027a82fc1fd063a08ba81bc523038240da5a2c69b0d3a2d1282ec5bd0326082282dca5b098229427edc65f0bba148c2b58fdaa05301142264e799cf20cb46eb4baf8c9e19445d7500b85b640a234ac01b0756402a349c6930c321a5282ccbab0a31415e1c4838d06892eae2368baaa0ab045c08a868ea0a7189c30f868b0d1a048417050518bba413e1cf83dca0530b640334fcd8082010c1654fb38bba18023c3c7870f2a40a27abc6971f6520267e688088efb1a5c7ab470d8e1a1df240ac817102a3e5a826c51b0f921dac298826f0ab20b34346504b8c6a16ec356c6970d5941262919036a08f196c8084de78ad617ea6edc65b1f2535466f38d510542376a822c76f0ecb1fbc3b25043805e00d41e45041872e3b9a81fc031006640f66078c4704da31c281dc3071e1b00c401986451e1940e639f81288d5f1a5c35750378ad619748074fd98b7e40ba7abc6ad1d073d5c7ec4e7b9cf63a0a3cfc7ef0f3d39ee2958e7aa06b132c3655033806200bc004800702de0594243813c9f673ecc3be503190261c2c197502f8d2e3e6c3564465880e1192816c42d0c65409e0c99026a057099c319501d8c8a4072814c8211f2d409e2de851b0c7a)) (q (ReplayFast.packedGroup 6 0x69a63ec63d0a5609ba61fcc3f18fa0cb463641ed83da0b8291bc3110dd148d632386c2a46704dc099802298df0c4c8118c6f066548c62cb859f045d48be19c835288930ea41ee444188821124319522d8e8e1cac06e522b83be070a2a7c54d0a9e1a2a15ecf45057a03ca7a9c1111ea548a60c181a2a44f098c10082fca44b14fc0f38f06a44702dc1e152218ce6487e33e8632a43b04e42578fc29f0f0e8c254849896cb18c47c342038b5e08041018b64a4370c7c76a50b387ce133485952198ca63db290bc3a3092948560f281aaa42700740d34de78bb2379a302c65107da1812908d0b10d95483e0c987708c0b128c77446038c0a165c301480b8a3a202a906c11301e9482e3188483091e3b6c18252098d663d647c847b38f663e42903d0bd1eea3e02902c4df0dd141ae32086eb20d5480e6c88dbb064e3682900c11501f13e1e24e83af1f0d47fe1f8844aa3fb0dbc334844aa06b194481a51258cc2449279cc5231e7147ee1a3852ea24b1a9489251f99dc23f2a8fbcfdd10423db28fac4d1025947ce18b8f6ca3e3156c2e68f80a3df13447f351ed84b6031c14951eb9eda163417351e9847608228f3c25d05f93e062dc8f80a3cb176c7dd4771a2ee09243b851e389aa1b828f0c1e7035545fe2e7831522fd477e18a81f522f947762b48690a3b70d5c7bc84cf103a1e7c1e751d989463e443dd88110d61475e637832ea3ab1a8433391d384aa18ca8e8c23b065d473e0fa82e6a39b1f1c3f451cb9dc23db28e4c25b01c20a3a8e3c5c9077d47162ad852ea387189434851c18cc20b5c7a151bf9ee61b2a883c139155f0fc48654aa98d4a441a54ec4a7152b18dc3594a93952a2aa454984a315392aa625084a715512a5654a8aa5094a2aba8a4c67f0cea18ca0cac26d03290cfe1ba8371067e452207bc0f7237b033c0668632a377179411550f1a1e215f21e4c3c90b3a0f028dcc3bd076a16c28dbc25904be0b828dac26304020c0a399c37b066e037c399834c8ebb1e743ae4f3786a6172479b51b38e6a03a28d8c59f0b5e0f1239ec28301c90f7e3ce873c87b30f641ef51af8bc21ba28d6c06500c211c28d5c71f011146a62f3904e8f17165c2d283c48e671e2c3994f778b6e3dda8d3c37f0e2546962db91a38c721ab28d0c25522e9467e33585e50382154a164c6490d850b0616486270581467608480bd083a03b28cdc43108e146662f583dca32f1cb4393519581a218ca043c0dd0002021a8c9c5c92323190c29d42b185720ac431942bd857a18ca3aac7550e41463e29b8352a31b1c94043518b8e6e462639580de8e631d54398518786723bfc2b48352a30b01ac8c247259ffe1c928a5c0dd229603aa8c2c097230a1c923a0c0c1025603ac39c8740a30b3ffc044518380ea02bc04f46cd9dc23c4c366478d8f1e1e347788ee10d9946063178623058d45fe34e860d0b2a1e0c40e86cc8c1b1834309917d9eda45ee77982e69eef3ddc359517983ca06928bbc249059e09ba8bac661058545ce31b84a70d5d2e3e05c8f24970f45cc5c784a3170d45ce25384a5176d45c61f8844ea2df0fec319516d8afe3db28b5cffb0a5d45a630882e6a2cf029c0528d909a4701c404b4ca7805200b40158d2298b7329c62d85451989459625784e8a2c716fc31b86aca2c312d428a515f9cb2113a8aec2210b613bfe1c38efea2b705fc0ca515986a60efa8abcf0721323bfa7e7c6a503fa17ac7e78302a2ab0d5421451538d4a0974781513b84ba44ea8a8c3e5081d3d067a0822ea29f178c0df8556a29b03748a5c72b0e6d45262f185b0a28f0924875514584ba0b128a1c1fd2215450619081fd1f26189c182513f8c6e420a17fc25d063e0bfa89ec24b05d144ee18e913983fa0c1289bd02705f944d612e831d21e944ce32886cea2630704165512f819603d2896c60f0b1611e287ac1fd21e944ae16b911ca2531b44367857f224f181c359512584ba18ca891c5e30cd20dbc2a85121832618f4298511f84921fda177c6cf0b1a1844177511d84aa3cf288dcfa71651446631b86aea22f190c29f47ff8cce17a43ff511584aa0b5c14651138c9618ca046c0a9011944460c9826e956b16ec2df8ab4a21f0f9c23d510d8bd20c8437450c5860e095c862510b860e3d1a884c30721d1441e12b90271e8d441617c8632a2071acc7b186cea20319a431950ff873e42fe2f190bea1fb172487dc64b1e0d43e62c78478a1ef18e484150f5860a43ce0a882fca1e319742ab50ef849218e487550ed822203ca875c51d0cae1fda874c25705fd439e1db85b08e9f147432b874e9f3f0f947cf50e5849a0ba2871c11701f1438605a83c28ee31dc430b50df873e139a86ec5590a75436e2c486caa1b3095c14750d787820f141b4836521ab17241a950d38b0a1aca868c1391f85433e09c90caa19b17ac2d850cb874612bc24d50c984ae18ca863c63708b21abc40484fca18b07f418150c38b7618d435950c187ce42ca7f3c3a31fcd42fe1b783d6a17b16fc3564ee99dd211e42c2858b0d663d8c36550bb8c7e1fda859c637094a1aac7748479103242ca85cc6b3216f15fc36550b59dc211e4859c58b0d9542c67b186aca15f17942a850ad830e068a855c7a7102142a619c8370a14f1ab47ea82e8896712cc83c50a58bc2198c1c483910aa102660ff8099045d) (ReplayFast.packedGroup 6 0x386e70d832b1b454d461f3847e9f6b3ed42d78498a69f18c417c849a9b5308ac7e482328e3b36a438e84549fe3010c7f8534da3ce169c76a534b8b72082a9a4c01b07f54d1e34d83e70fe94d160598244a687080c5b283049df7067c77d53418a7e48940d1413b84ba44ec1f8813b07ee2e940dd8022a67f1bc4538533d862e486299dd03507da132c8508818871707041c582cb0586007c99cc11501e94cde2ac85f0a66b136483653338ca63b847898f6d0b1a3f4a998c1fb0376062a853d04b100e3c4c77086350b76429c17586110b1a3db2997c5bb0c6a14c2996c3a309313e26318825b1f121272995c4ab092f4c9c919849709320fe4994c3af00454c9e1fb83ad09294c9631685b0a64716d498d870d26254c862e7823b250d4c7e378931d8cb61b8a98dc19303ea47a298cc6ad100e3c4c18a86531fa616348585301900e1634980438b9dae467c1c58370a62f12ac86851ef87e247ba98ac769102542c68588f6ca627092c8e75311800a1d0c09551378d4a44da76fc5231dbd02062d68080a60716dc981446182121182045c1c701150a1e08c82869e9304147a451d9897e4762863c4a7218d409e3529026a0cf011483351f78ca647da968c5b725a14a663529298a61f03fc0bb51db8bae476a8abc5c922ad18362c4860c9faf12f47eb52198b9e4862222c6650889083e083820ea22714848895295870e4a523aac1030ea9037e08280dea30b028c8c2419583a206528c3c38f230d1aae25286aa8303147c0c047178a3e1c5a986c0b725f14b5e18692d68223044415a454d83c21532944c66525111cf608c873ca3430b5c8d0480b8baa202a8a7c66b229d4c2e0f181a4956b16dc55a48018c9e20023fdc0fd0ff5151e32785468fbb0cf43ee530983d21f2a259c6f7096548be1c3922ea60f0e3492151af8cc646ba854c38721513d2e1c38f4a9e7f00cc79f51f7863247dc7ae4081a32a020409e52e184b64b82982cf851fc604c41815303a162486296dc65b25b54c0678982e68ae715cc84c52ff874612bc24c52fd897242728bec57f0b0e45f297dc66b0aad11162f091af088a155a7f7c1e91fdd4be60f18244a5ef078c0d147738fea1dcc15352f5a5620d4a979c5eb23054bc63348554a1f7068c87d81a4832f0734295817f032d4bbe32e8550a5db000c04b52eb8086008c0df80f2a5d3119c22652e78bd60f6a972c01506a54b8e32f8454a5c3096401152df8042069296ec5dd073e17142d852db8dde3ef2864c6a521914b6612c825b1f394b5e25c82c8a5ab04d40988f7aa5a717141cf821d20a14b4611d90bd1eeb3dd42f944b38c8212ca967c61d0c4a1a3a118ca471452132452942298462169c11452cd8a3a17343ef52cb8ad2467a964c1fd06014b1e26c84db143548d62e39234a58b126424d83f109d94b0e86a83c487830f041e285c9245d4b067bd8ee5067218cc1318022a57f314429a52bd84ba39e28e2c5b523894aee0589074a5730fc426f8494a31702f48c54f459e8a49fc31952b7888a03d2159c115056603ca95acfff254d4ace3939270a5270dc49498374a32b034c8ca52ab80d64aaa958c5c90a7546ae0bf81aea3130e2403346778cee1a04063412f825e02223d8c50b02f9118e7a787b108c51d2e7a7874b02ed1ebe33d867123790d768d391aa81db03b41ef835c88c311848c487ae8a9b15340e1522da45a05da957c38f06a54ab61c58374812b01ac04a511384aa444a955c0a301114aa61c68470a54f01b404452a58cca138c94752a388ea2922950c11f24c302c40be518b81fa462c930529fa37a03d2823c6ef208d4a761c48370856b030c07a42ad856a0ab4319529b910621fc03351a7807a469a94cc64504ae366294bc0090022019a142c18704cd003e003800f00cd09de14282770c654a0e8de9282850f039413c82870c654a5619c8eff06e24a4e2f18552a52310d4897518f871e463a914c1db24511c560148714a25f045c897528f8bce1ba2946c39f251717ac1eb528989c64432366c31503ea1b3280bc4e3202d4a1e3298317059e3b8c7b6421d842608742d85285817e456e20487328eab1074075408b81161d548ad420f817e09b406e4207840e161c1075283822e10d407a528180c201941a9801f01c949fe21f80cf01e949f61e9807ca4f7032c38e4f1980be3c6293cc1c702fe066293bc3d520e949d68cf8376a4e717141e34f4982ee3d2406f527180e20252631cc63065a31c2937c07b1ef548e616b9238a30301040219180a4db086410b91748f670f9c3d9526ba4d6285c1898a02a4d70c5418b89eea4d3276418a89eca4cf029460252659dc21b3a931c0fd24c302f4074525f8f9a1ee292dc52b188d406692d8cb89883310480c8c4c982b04340828c14a4bb029c6024c4183a60734620525b8706326a92cc0a917f1021e389870f0e3e1cac0435257850648e292accad09ee32d2232c0bf08c904be0978176a47314842939238a4a73c4c3b5525181fe03aa927c03d0072307a926c6230c5e148c29381c306460b12925cc39249332c427c8cac834f148429381e7034d491e25e924587da11ea921c5210a4a0d4a920cc4d182e09b463d523f8a42148c5ca8b9d0ab62e6a4c6c8191de20ba24c3cc7b065a31aa4c2c5210a4626144c3855b131948f63ab8702a477133c50f523983ca))) (q (q (ReplayFast.packedGroup 6 0x5929dcc4bf1f314ede2ac9122812f1be404b53b187460f129d6c11901c92d562ac8b5516014e9e09c90c4a6cb04e4183816aa6a303c41fa80d4a67f18ac31692dca43f19b481351f583ae1d2a78fc2350bfd160e34b8313049a19642c18f1f0d59470e2d48632991b093431b8c8ca11b0c1c95e40978de2025c5374f898cbe191412b9027157933c612c8f88991715a48914779a5c218ca04bcc8b267e18dc2db80970d5a203c3b2880d0de21de41888313110621fc5018cf1148e27540fa91e9031a0ad44f6824b2636447c84642b58c8a095416b91c10522038c15a4cf1895613448fa8f29265616a4678511f8c6e1a5c7f2c3e50eb5184e2c8861305cd3b662ac8b069c3b0ea424c472185a61c840444c8d87ca3b62645d33f0d4e1bc470e86610c6e16dc04b86ad100e3c4c407876505c61de41888a53094a3f944f6824b096a27549b2830f03ea4c6c7158c8d1916082c1768a651da60214091864302da031c072508d94ca4b2c5354fe5a67e18dc2db80970d5a203c3e687650de246840e089d526ca29ac0fa85cd23e208247c08a65031a4eba3bcd33f012e18dc2db86ad100e3c4c378877913da4c4c4ea4f778dfa1c6a3bcce1d04d20a5c99f86370b6e025c35688130e16203c3b286f109e227549b281f505560ccc10587790411387699f86f1012e18dc2db86ad100e3c4c501902313a93426233865f22e133c633086a304be06ec5d2917507e2487a04bc0970de2285a180c4c92081025e1808096960f198432282d70d210de66ca8e1c86030c441bc8fb7027212ac28584d3116e07f4182830104c609949a785a5075e0eb46d48043004522de017803102cd0de699f86f106f2140c2858507116d2b56252910e916f12ec35283110b6e18dc52981fd094a0f9c359880f100e1d947d5847b1dce048c2c9858b060a4d944ea86270c5e18c41328f770416156404293b5050e059a1bcc6f1267e0de489d933f0de20de4188825d02624af489a8143116e1452551c4a526a122de330868708de119c07a82c486f30c442db86370d2e294c0fe84a507ce442c359880d0eda4d941bc86370b6e129435988071f56203c3e683e702464c5c23f477b8c864d021bcc305140627544f6824721d645dc535818d03264d8453240978de2285c45b8507267e1bc404b84d30b6e18dc09c86ad101e204c3e6870b227604e40fe8abd26ca0cbc16683790ef617447c08559219618748e1477b960e0b3c56a4379950e0b3c5404097916e12ec99f85b70de218dc34b877b094a0f9c3598097101e20344038fab1f32443c77381230b16163c0fe837909ae2af49688a8715462a0432c911e957b095c84643798b6e0de4548477b95560aac9d890bd101e1d9416685b70ef6191412b8307051a06348f4858d25a122de3788abd27591dee58982cf15c50de63e693a6812f4cfc3788e3504ba198431b85b70d660f9c4038fab101e1f3423f93790b160e7489a913b257a0c740a18149029a3f947e68d3f19e2041405480890e361c8c04b8d090be608ec11e8dbf116a22dc5488b671cbe026c1bc900a8e431dec39053b3859e0aaa55ed3b7267e4ecc37886370b6e1acc409870b065e0ccc08583e7100e3eac40787cd0eca13c44ea85f30b1a162c105812f08fd2ae655c855b15794ede11d86f113a9435e0a090d6a76b187c3138690a7674cfc37884a527594ec62db8b4703fa097418e910b0d5a2aac40782ab0f9a0b348ba81c124522f142e691f11f022efc9d7c55923254eb65298a1702723e1a9d5cfd521793b6632c8ed8a75315648cf4557808601142ab537987ce4de29d3c23b262f162c2f94e35824644ea6cacd951c6948f60c182c6a3a30c1c98b4fa58bd21ba2155d0bd1f4a4742154c4ab274d06c615482ab049e00ec91e81b0a74f04e48fa53a5a00e05da097c06d015204ba6dfc327065a36fa783c5c91e0d45368a680e8a74702fc06e522d817e041491653a1805200b4209539f89764dba9cec25722714d3618f934ca6ff147432a87188ef3074408580a90ef11d6e28e937e8e0b1d6c382539b82464e62998c25f26614e661d484d309314e5e00f802120554e560ff81fb00454e4e34e824d2046196478d51158c8a44526cac3291b294e462de8c510eca4e441058347010a0f229c8c5bd0a5d4e3e18990e4a71b0fc4319538b8baa1f7a9c4c021069e4d029c3c26100454c962f583a909a6125c0fd9324a70b11fc2c982eaa7070d4c1e453818cd6070416352d78b964b5a6dbc32d1b6d2d568cf8b54a3af475c989537f8caa1fda9bec5e10cc6154a9bdc0c501c94de61cb847ea6ef475c7e9537589b64a3a637c23b18dd4dce1e4838707814dc604091950b6207fc09e5349a69204f29b7c5e906463b52964c39f07893cc600f813c9df717147984b6586424b22101c20316ca0c0a325c64b1df534f62048d3c87770ecc1dd85b09aeb38dc23a8d74a2730c8489c536d8b2e16941df536b871a0d4a9b4c56926cf19742a94efb8b923c1c77d853aa57b0c7495e536594de4d8e11d89d4a6c3190c2b492b0a67f1bdc99f535f823603921b6c04506da008a9aec5a509394d6e2ad8beaa6b316d42ad91f1239a44823cac7950fcd4d5e11582290bd641d29aac11701e946ee0e091baa26307ac1224e1b8cd644c26c9ce1b064e0ca46c95325a64a12529a9c245045d) (ReplayFast.packedGroup 6 0x42d2787d3b91e1e52e2a6fc1232189501e1b483d6957b12ac09c940715792c468cf8b10a9bb0c5c3f254db862a45a2a6ccf630da1535e2dd8a9ca2a311648a854d5862e3e5c508514fa8ca0dbc85f914f01e23e728b4c6d10d9e16348b454d382721272a60c6f32981533e1f294ce8e4302a40b987209cf739ec6f754d1899a3e9aa67c45908153d7634c824d1e363d72853c315214d3f863298fe0a7e319449f854cd8b9e1b42904c3e7094a4822404ca9d10123c22a0cd419153951d62ad9474a9970f9c25084bf2411531e27094c6a7e7194c9f954c98bbe3beaa63c3a9093953162db8a9ca81f503c8b150d3894a434aa61c03d0076152a81cd0390e5153062ed91e2a97f17147d854bd89523c02831c4d320c552ee18a8f6d1ec645caa5cc5d7099a1b2aa54c3972951392e2ed8ff89bff392c7e88dfea96f12bc77c54b58bce0f5aa59c38906e952c61d484e1092952be32f86909ff317047fc54ad81720912a55c07b027952a62eb933aa94f173c99d50698b861bd43209068a94b1314a51c6510fc513ee2db84fb10121acaa50c65b1f49527e26090c0a93b092431f87f4a937130436886ab103152660c68f66a3e7194c8f954978746502257bc4e907ad2bd657a912315ed4c3e32d86e8a00f03e4079865f2379398e32086bc8e870294987900724e104a61958e62800b00143a18128a89743dc0c9944b101952562ee8fbea19b07f4866549387da13247c8538ba716201aa48d32f1ff6430aa47c7cd0f0552362e28600a91702f438a53aba756408aa44c3ed0b054f3e7b392290aa54e2e34d938a9f631a947d852c7a58e4f3a9c4c5c927113bee3518efa8c0b130430254618ca25182880c6a32201152e327854a9a13134468451218b8a4f32402c5bd22411676258830b02720c0c30f859d10094b0602292c0a04b16f4890819320493eee26c8fbaa90f28ec88f8a4c8b030f9c25290f90d6616042c287f70f6e3b9a9e0c663278152161e283c90f160e849578fbea907177c7df548189b21994372542b89aa50aa372c6e11e661b92324c30d096e1922a3fcf8b0fdd51f62e393bca5734f642d284b1257151ee38682e68b3b167436154798f9a51de2e885eea8eb17342f751e58de64792a39c4d70a29452e07e914aa3cb13648f2514b817a452aa32c66928c92e265c484c1172151c63ba860ca8df17741ed51fb8bfe0efc2ac91faa8db1d4c3ed546b8752134c24e46c18b4a0f1a324c6490d81165634e81f50b7216527f0c24d0d3a128426083e71fc151a62de8ae8a8c7131c7d351eba8c613348f554678b5e08b2a32c36f08a9518e2eb84cd0da551862eb84cf0da54fce126831927e5517e33485e50aa5517625a8516a8b7173c2eb8a24a1ff135c87f451f940a448c508424f8a3e093c38c5459811e0e941e254578b923e14011834f077d5156125944ca8a70fc4a155451a2fa42c28e5c3e7239544062919100a89f033407d544d85ce3f5435951cb894a45b68b685810b12472c35953038b9e4c0aa25c76d04dd3fce2e28ff2a89316dc3594f0b8b963c2aa23c369068944061f89100a88b07d48fb4ba187ce0f945d050f9901a201c3fb8fab21f1510e8de80fa9fc33f849fb881b0b121fdaa20c1f522c63f54173527b8cd20dbc8fe927b08a945b634b87f50fee2064406916ca87f173c81a53f78d361b2c40d93f710314086810905ca87b092c138543b8f9e09c29fcc5cb27f1494e12581f503260bb49298270a2a70fc48a942c9861a0b22a1cc7f70f6e11e2a1bc5af045d50d678987c8a8673bc498954318bbe1a8c2e293d2a85f503c89f542d8dc61b942f384e69e3b3c7440d542b895e485aa14c1bb0585509e3189387075a12728b6d16d0d6550961a78344a6534c9c9948494a84716341755421826e0ebc24e541f837636a22a5c5d30a9550762658a3ca1a73e2c38390d31545506e1d192b8a8333d6456a541782d205bc03b813ca70f097c9c3477f862a1dfa9eed3dd27b20bd42d29408a7b70f949ed54158cca18caa09d3dd1e664f62a08c6cd0ebd1bb62e186ed0d79503e7ea87f29cbb175c9f147e19b26397213dc27b0c65184e77886130fc1503624a81510939502e26f936ea8130fc426f849ca80f16bc24d540582723bd2a01c03300620a4aa00c4b11df14ffe270928ea7fb3c4c98952058cca48129fdc4cd1f314fe625686c2a7ef1fdc7c590f8a7eb17742ff46178d32185a9f9d17d26313dae2dc8f6aa7af1a7477893d6a7e3132c86053ef827244ea91dd23b14794fb62e785b72161472e8e58806a7cf4f9c50651eb9e1e3e42306c7810c19185e2c886170fee3f74306c81b23d516462c8860ca7d705449f4c14d07894f9e18a8a5ca7cb297452484cd143d3ec62ef8fb0a7c716fc85853e1871e490a73bcdd51cee0cb4725538b8a3a0e5c9c553dfa5a63eca884c13922114f7633284df0dc93c862708f20a7b7146c9c953d989be3eea9ebc6130fe94f561f28582a7a70e8c2579395a1963f1c1fb83f9272a16c29e8c5c525914f3e50f84e314794f0e12b830727854f361cf83c29e23128425f8f112771453605e80fd229941fe83f80eaa79705c40b353c98f724ee29e3c30b25794f1608f817ca7870c8473c53b989424ee216ac25501c60b5414753c18bc215429dfc32325494ef601a80330a7d4eee09180d702e2)) (q (ReplayFast.packedGroup 6 0x3dea579c61b0c5e0a342908123027e40f45408aeb11aa2bcc7ea92d515a154ce31185a10b5618bc163811302fa02c4116535ba062492e2d5862f0c36492c0aa814305224c2e182830ea49718bc30d815505220c7418750a38b4216643004c6198c231141028bf6975b14848518bad188d428e2908eef100e311c789819326262d4a847c5a10b3217fa818c1af0b421664a99953b0bfd3f1e0dc81ee99371ddc0d786230c3615647e386910b4216642ff953b260e31242958c9a9f8f15642cc81af0b423f1c2ff5019a062412a7e3c2d7247206bc2ac8a7119561be43438235059a1ddc825862f10261c2c80c8ae7065e0cd41888fc6a033204c385862f065e0cd41888ccb15623f1e64292491bd743d41874ccb83263122663d2d5060532ae2d085990bf531b6a9c8dea98bf4d6c5f24bad97ca064c5614b7b8caa152255cc39121e1268e293852515710e3e2e685d116f506be2908523035e31b44d1908f0d121a1416b838f198e328429085232a4a100425a8cca96ef166430d90a2934706bc16b8c6d0c46186c4d18b770d16025c29085232a492dde3438c5f19a1268e16c86230b4216a431786290a42148c30d89a3134a2f7c5ca809720c211b42338bab20ce2eb4655835716ee026c1ed4fa3821a118a667c24b04dd31b60d782d714de14842918c6d035e32f4342868714de3e8c7e3804b00a6017c3fc8cce9f8f1bec25c924a9f4729bc0d78cbd0d0a0b641228cce98cb30342038c64999f32e4633823b0a2131b65e78bd515ce4d645584c5fa472313c295930719412ffe6278c6d040a2ffa0d7c1af14de4d8c6334c3d8a42148c02f805d0af92ff62e69206835f148c29081af03d63e8c4c3c05f048906be311861b0d1a29bc5b086230c361a4437b8987035d2ae69198fc6930f14842918a650ab629aa3bbc52114c91446290852315710b4e2958a64835f144463d8c4d199e06bc61e811f1fbe302463580a7006e07442d085ab045e08b415f817d1852017c05a810124862ff480c820516cd06be63d8511189a074414b86230c5e042c4c38329193208541638c5f02fe06bc3ab877705a609a47a99240999f54e4950898718792e2e1858a1096c3188c2d085a90c5a18bc31485230c361a34348930b0df611b4286850720ce12541eb8b612a56333a5b0c097170a2d842648b8a8a231484293851103514c2e311861b0d1a1a4423386fa8a231484293930b0a2154e6311862f0432085c16145118a42149c0d2862f0c3654e414791c905aa00cc3118065009e01740ed82c70a2230de6318c368a233dec2918525027e054c6f5817d01ea02741b98c930c4618b42858511089554e653785210a4654e4a9d8cd118da08ec55c553b8a42149c9855539861a188c30d86910b52166437d850d08da490c1df553783262b02a3dc1f504960cb4194947b20b954d604b8b9caa67148429381e6aa633c2c37d4c9d849618f40fa819320ba41141374c4b989614ac64e552f8b5216641e2552d8d1e0e447d1526f819649ba7a0c5a10b563d02a95c097247d404e04b86fa9f1f090c8094aa98c8a500c5544d9b8b6e3e3a6c2cfcb1efe152a66ecd8519ba08146cd55298c9e47aaa93c64f1e1d549656e8b9b153e2e749ac8b949bef39146fb820519ed548e3408d98aa430a041704f03a70e3c0a8f1c65b0de2478aa8fc5790af6019aa8ecd0f079a3ae290bc3f1242d4b8e022804107e24b8aa8dc66507e2544a1f0c3a907c154667e58a10aa2f01440268470aa2b1774022803f073e0f6aa3cc5bb1f96156ca3c881c8ddb190425c86ec8cc717843318556a0f3190483c540587120f5a5d4c56b25dd2e8e5d184c509962ee25d1cba909822e8a7dbc653062e407a38eca131f6e1c741549404aa2701040228454a80b29bc52c84c7280a289238ecfb714de1c74a04ca43098a296238ecfb7142604e453794091486133c51246278c4e1c72a88c4a90791543e336825f0c653ede50983211f6d534e09c940989564e627dbca131f6e04e493d4fb7a812534c25d8fb714b1534e2618a42a813289425d928f07521894a6950ed818643b28c4c045231149eea0485a524093a1e1f8927a9a6f3a1c69b84071d2d543640c8ef125db0c54989472780921c4c3ce872725da0d6a3b9c2490c7e0b3c3b943e18bce0f82a85c39f233154267cb8f7f1001541e12586392899470e30586ac8bab19542ea47798c8a1a8c2d483af0ef1127635191c3093954161f286510c2d4bee32786d2837f06fc97d50bb87ce42ea7abcf5705d94c6631a9318a2f707d418a877d8efa5414305917aaa0b3db4303877caa0716dc35655018c160bb2a7fc7bb103e1ef47ee94da83cf079c0d254fd84c608041824f61874252fa23ecfab1dc211f423d858b0c1e1b4a5f9c20517e517562ea8f60a1bb1ad486e85f0a71b1a8c9c654fb8c2a183c3049451862a4c068be945126021ab2a7cc645006600c41484edf873e3b7a7deca0b097a2822742c6f31f7934d669a84091d0953de4fb93b913e153d63799010a9e7176c7df4fd58fe63f5482554e5868e53aa8b5c5bb22d65392a75d4eb077d53c62dd9208a9df1714a76c3a309520efaa75c163078553a62d783be9e5312ac79454e786424422a72c4a52185538e18a90b0964b131c5924e5d862e3972a70c20d01560822a5cc4ff015a02a410550b59f56) (ReplayFast.packedGroup 6 0x23541178c17060a17e2314c24f0c5e186c148828f034e0c442d085ab045608cc01f8c170ffa17e61898a1685a727b4293852103520b4c2fc85ab0c5e069c1888305051e093c3bb8b9b0c5117e6147824f0a422d4c5cd8a8c8a5f54ec11542d3834e0c4c147c1af1405069e65e81af0a42069c58c85f916460a3c2ac82d32096203c628932f031a093c317861b150e14bc4028ac50522055463645f985a606bc14781a70a422c642938a8703ce14bc2fc8c1b188517e60d381af150e08ec37a8b208a5f17e460642d3851e06bc0d385211632093c31785270c362a1c0f3828d20362b12147c1af0a46069c58e8521163214bc2ad8b210df21bd458b8b23183e0a3c0d781a711e623dc64981af034e2c8c2908b190b7618d435988130e16188c127861b0a462c74348855b164215745f2930718c62354a9d8a87175a0b4a147c1af11e623dc1474c1f8c46093c30d8c1e97cb16842cc8f1f066514be0d781a70a422c642978b23150e32445f28c4d1837064c1868ac497cb1484293953b03520c245f2452f835e069c2908b190b7618d4648904b101e3144997852f031a306c0d785211632093c317861b24823b745624c1b868e306a147c49f0946268c58941a7834e0a3c12786230a42149430d868d255e0ff25b0c6230a42148c30d952d0d192356291852703ba070a0d3c1a711aa30a46068b6098531be414781a711aa093c311861b0df617e460fc691183b4c1c1fe494b8c6a4eaa0d3c1af183a252c0d3832496c3093c5b04c1d983a069e0d3828f060e27b260ec28f11aa3074187824f035e18bc30d8be5052130763118559049e186c3489307183716a42cc816102ba0f1a5f2c5ab0b42148c7919004834f235412785210a4e09a40d38be503522e6c56141a79836069c12782cf18f5306e31181a7049e186c3488249059e1ddc825880d0eda31f49838c74834f09a40d3824f0a420b3c62289d50326299260bc0310a4e149403d80c50045252e2d085ab0456252c64c4c0f83ea513246ac28f061a093c46a8c73181e0a3a2fec6f50bf9303e0d7909a981b30f489848d5851e148c25c88d5059e2bb246ac5990c361af429082cf061623524a5c5230a4e07860f081c2851f0a3c63f48d595a22a0457590230dea1e0c57887cd23e10a3e1278c7112963034147903f19250a3e0d7824f051e31c44a588d519250a3e3178c710a46186c1474c0d835e0c924a5c0410086252a5f7c4b50df52f7e60d8c290a8a307a147c28d051e3c8c876894a97370b3c0c98c44929730741508c52849f3184127894b0c46186c983868a9297252c63086f92a5632e2579c06300ca0b824a5c94b035e2bcc031806525ae0b824a5cc61035e1014291894b17d6093c57983870fb52bce921824e9297093c9838c6120c2093c290922f129526d665c83851959252e37d894b17e608d40f4824f059a06bc4da852d05c126d6291852117be06bc58e85ab20320c44189910b1421252e0d7840518c21f6e65187539972151462b456780a2490a296c0632485144629385210349119608c9520880b148c293922a849f093c1fec5a90b3253aa127cc610c46186c288868b08ca14b492b824f12950b4e6408c4718a60e0c295927928da159a127c2d30dea144423285ed035e14842918c8107062fbc6238c8903a614ac1fe840508022f7c58c8be50ace1abc32b87db101a201c3a990eb049e09240cc452d8a2211942968c0f129714845ca925b190114b6290852722f1144634382d318c232aa232cc6119a21a1c6308c9f035e3314288846500c62bcca908c17080e28e2288c2d318c207a4847446598c206bc23281192a423242232cc610a4e14840d28c4d198a327c1698c17080e2e544a7894b153e064c56e82df00ce090c84742d38a4e14848bc861b05a61194288952b2a611446579846585a6318428886b702a2058437d868709e254ac64f8cc51866119460b451185a626d463085110df61a1ca9585210a46313464f8cc5199210045ca8b9b173e14b42e69207153d14461698c610a42148c18695250d0e144464f8cc508023322288c2d3061a1a1c29085232a4a26d42d485990a2208ec1e3930902ba31924dac2d318c2148463486fb136a31346068c9a936b31a45ec852117c626e44da923f1942312c25089a3178d32861698c690df6186c35b8f0a98d354d4169cc610a42334465082d3189d303e6448c81080e303a632cc6518d1326e5f1953715e1324e2d5862f198d31863428cbc857f2014a1a9312835f06bc15f86f5197930361868c9097e716842cc85ff0d0a180245ac5a90b320f0a15fcc9b057e22d416b830f15e732443428c92916b188c317831d1f9a2bca314c8b9116a4b5215fd031057e18a461b862f0c3631b41488bf3029a44ec1874bf3a06218bc30d82bf0c5231b414889d518c22fcc6218c0d04da27b2636cc370b5216640b08c3582ba0f125f9c32d17e630d2314cc9b035e18a481891810c5e186c7a0830f29f20a440a480e102ba31b27a0d18115e706bc2d4913b1fe64b5215fd031249606bc15f8c9b0c5332442fc8c92857f06bc85181af0df24604311862f057e0b14089817d00be01740298f40857f06bc37c935b2a6640c430d862f051a460418882bf15e6088c314903f11a918a62cc85a90c52054c0ab83c48c53186c31786230c5a18a406a9065011e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c4da82b3052632e408681a700521c3c0248fff0e561e7429780750566024c651925509e2043401a86230c5a0ee45fc829501124aac24380010006301406f803f24de1164228862909cd069e0498bc30a5e01d44da82b30526043416683b9034d0e1e95a870e856f14bc03a8093070e01d44da8bc305660a4c049810d059a143c28881a7834e2fe43878fff254e0ada288c3b90a5d143e4da8bc305660a4c049810d00521c4c3a481770125069e014802b004e069c5f8429385262e6c9274387877249621aec0bf0e290ade608814b18590ace58e852e852b024c29780a9185a0acc036802706b9069e5fa925717ed030e0ec81d318ee495c62440758a5e148429292af00ea3014049852f006a16642938525034e043460a80ff184a030c02094590045069e65c809302e2069c28c85150a5e1f6c288807524ce2f0c4da9249006a188c2d085a90c5a1bcc14a8c4103a6075c02184051886268c92182b700be0e1c12283db08a2143a14ac52f0fb6144414a8037012649243a5452da18a0c9214ac02b0a5a1ec40a38c2a834f024c03a92670a5e1f6c28889b52492069c14a8c09198a31346358037021a00ac0e7874a852b16842cc81a70bfe14bc3ed851100ea024c93389b5249216a42908523130a490c1c383db052a159c5e88bcb131615746518cad06ae3e8a2b3d2670a46328c6568c4918ce043401581d308c608ec1ab8aac852b14842918b6d16de156c5b841a78a5e159c0d3852f0fb6490c02f8245130e16642d085fb0b5201d42979243070e0f6c01a89a30126492460a952f029a1bbc049926727ca13ac60386f31861069e29787db00ea024c92480350b4216a414a89a32486017c1c3824507b6069c65542958a460104021804513122a1c62d8bdf12b2107464141a78dde4f942758c8e80eb14bc01a803f034e3dec03a952e852700f401d8c54834f14bc01a8b1d007e268c921805f0526235453f81a701262f0c83087db0c5e0a545f982190ffa49245068315192929fe01f86230b4216a4316926f20ea114457b429580be18b431785990c361bec36192d7048a2bcc14a89872a5e053406a49878b52166461a42958b4216ac14a82b7045523565e1852f163a418401f924300be00d43ed85a10c5a16ac31785270a4a1bbca9780750046235436e8987048a08ac20282b701aa05346424987812614bc58e90612a5e235436e9183254a00fc2928527006a01d4011924905261bbc37589a30a42030c4c38cb9196229fc2ad8b8d176a12945e64a7f812649245c88bb914fe2f5a4c3c52311ee2e9c5cc8ca891ab16842d483d723050a4e049906102e2188c2d485990a2a0a4c0d388d507890a4e29787db2486418437b852305262a5c37c8be7130e148c5698aba952f14bc830924305261be402f87db0a42148c1228a9715662b4c5ee4a978c6a14bc01f87db1786418414986f9006a268c16685110a462a5c53f8aa717820aac1888315199628448a18ade952f18d42918a99172e0aac1888315199628448a18ad894ff12946584293812605c428a84bb178641847e5881d10321d943838293209614bc3ed803f0df200d42d4862d0b5618bc2cc85270a4a0f14a2c8085004629fc64992d5060a0574183829501a929fe2908ab50d5a18dc54b8b33172607d411d934a8527024c0b88515097614bc8308fcb103a1f3462887db007e490c03186f7006a14442d4862d0c5e166429385250c362adc1e29459004629fc0708293029a03548c184d7160e03e253fc6f9157e2bbc8f88a7e957f18f477691c5157d2ade29787db24861bdc02f86f90a422f8455b824515a708ec63348d58dba4dd48c147db80ca490a3d8c02b004e2fd2379c093274a49c2296c0290056302a287c6f309dd024e29787db1872024c28780b10b4216a4290852d245e54bc8c187b107ad143e61c87db0a1e14bc049924300c64982049c09318091f6e29793070a5e4f8483040938a5e1484291852501260f2c7a58c39255e4c1c58b8cb50fb6142c83047db8a5e490c2928521255e017c98386230c363c9434847538796131c9f24093812614bc159c521245e328a049c52f1872024c0a981572a5d024e9f08cb906fe0d542d080930b5630441598753023a1f6c05c8233006a3cd446a838d052e0adc6568c21233a462c39b8fff18191f6e04985a10b5608ba3a9cc950b520d542d0809307b631dc3a9832718cd1d4e63b8c11006a188c31785230c3654ec624829104da2b4c45f875303ba1a441c68ffc856730442d485a101260f6c31785230c360acc10a87db16ba31dca9d8c49052209b45694b5d8a4624a405c8c11006a1fe41c68cad16ba100c65884b51e490ace0148cb9006e024c633925d03ae2f949838cad02121c4c38f8c0d175a1c5461080bb056530362018cb107724aac5fc4be5a60e2f0e311861b0d212eb607e948a8e83107c3a04b9b856e10125ccccc3083a309a5c3c3e508252c8e2dd8635205d2c76290922e96333c143fd4b17879a328a543c6230c5a0104022845091ef2e1c5e98b9909422f0a479c5a90b320efa3bbc163186d18a61e583588bf3075c8d3452f87fa3202127c0bf049d0b4e20b87fa851f028c04a424f820a03720d7c4c728f1069e16981a7062206bc2d085ab0a46093c791852e849f093c317861b05220a3c0d38311035e16842d586290086) (ReplayFast.packedGroup 6 0x3b8440787cd0b06173c8f89207267a23342ac919f1175002e4248583006600d400588c9080a14e4321853d11a623442ac88870c6e173c903400b80160a54453400b8b0600cc01a8511107e1f9c770800b080a190c29e856912a626ac990864f12ce23c2005c583107e1fa477892ed0a22267c320890b0016260c37b907a801714444cf8583107e1fa477892ed1216002c2ce896e801714444cf883f0fd23e2c30b890b0016172c397483f8a2220c442f472f80aa016402b805310b61cbc42484b3130612842c184c107ce1a7c0178033006a4ee48878479124e048c1c985eb22423f3c1e385b1048a1adc5ff46178b06130442483e70c7e0c541258fe129fe541430b88e92772256c32789271f522662418c583006600d420286430a7a254c2ac89848a2300cc01a851110623bbc4038ee1101e1f342c1805500a6015c02c899d264226144748559107d20c677788071dc2160c02a8053006a015c02c853912ae23a406f9037106126162e78f8092d743dc7fd8eec92cf015c02a805300b2037c2c18fcb0d9626ac2e79037135d255e2c183170b7e3bbc31c880d205e1dd44cc8fb7035a41224a9c035133e14e44d74921806a229c29c88ac920f00e45d6400b801600d42cf81fd0ef6242a472c65d0ad61a2a45bc4bb29b921fe4569049115121de0178035074612bc939486f91de037c8cf8fcb134d219e2e785b72421216e2e5802f006a0e8c25683c690af08bc7aa8228909f064ca484843a27609747d481c10cd62e9241fc0df233e20c67e589988e1f146c80446498b6e1ac22c1c87f1092160c324870f1bb620fa387c65b0dde1c3c886883e8e1f17a438786dd107e014c02b81fd26a519262f4858310621bac421885710b6192425d84df109d192642d84a7261e0c44a29864890b71bac43b485780aa014c02b805901be502c43b884fa2e620443848f09109d210e2f491e310b520c6171805500a617a42c191e302fa196c02c87ff20e24f64371903308e20c444188843132223944ab863727a9210e43b8839109e129c646483180aa015c320830d05c21a3a2c1c009000e20c46ed813d00aa014c2c184f102fa22dc24f907109761ffc42186370d5e201c7d58f1310ae0f9c23c859310ce20fa421c8311bb60154029858309e205f40048007027a22dc25c88768b0720c42c1886f1bb61ffc01a8637108625ac4bb88e1120a4cd429c8953113e4f6c4b7484390b6196c2f486e30622376c3ff9335107e1294324c839191a213a2c1c8311bb61ffc32d86a100120034421896b11c2241499a83fb12a619241f2897b0c6e160a421c83120e212ec6ed87ff0cb6210c43746498012002c3208b770c9240aa437cddb0ffe196c35080090016003442d8877266a19045bb864907f640aa421c3e70c6e12942db94492412201c7d58f1308f2164c42188679fa620e2421c9071fda23e2418c6f110b61bbc43786ef0dd62484421805500a6196c2f4805700b220c425d80df261e44345a2885707ce12f443b8839107e213c31b94c5049a3b7c40690eb10cd20c642b887709420f9c31b94c5100e3eac23c858b25a220c2490c033006a26144908967130b12fc42b496790ee18dc2db920910ad24c631b85b7241124864bb89af0c6e53c4a65899d0b66445a48cc5b70f1123562e18837897217ea2cec1fd0b390c261848f0c9013042c69647dba29a10923d8c66522e11e7631b94888f13130c404478786ae3d6a3a4c90b080a243a398c8e9080a23c2387c053000e1bce270809e814718dc04ac5bf181d01ae03580a3231a0252314c37308a917ee37a8e628acf467c0e0868905811576017803522421314267891d29de2482297d021100906564b3802f006a44840ca891912a6131ca7789568a23190c2e4853e852b172414a4337848a08a20cac195099613244984195832a259a14ac64327790656266891881bf065403384bb26de037c94d83370a22213c262829510b514461d4940110ee3ca442d8fa910ce174c3278ef51df2212428894bb107d144695e831d05f243d2287cf4f0f110cde42184c710b6133c8f7884e856f19b4322825527190a5601780352a21037e14a84bb26de065403382b710ae037c0178035253613344218337107e07f489d91e702a20f2219bc8491f52219c2e9864f10ee0ace18a8336852b12ec9b7819500ce215c06f929b099a210c0ca8067278e215c25d8fa926de4a6c4248867107e0f9c1598294880b191ca3e4295862a0a521acc78726250ade0ca806710ae0c74188819500ce12ec9b782b7099a20fc06f88431f52219c42483e705660a56327861704960a5219bc4a51eda3d8c88c42b789764dbc43f42b38c7e0a5680e8836832b12ec9b781952535083e021803f0b5e16941194195832a083c149c853099e2112107c045008212ec336845507e2069e42284cd10b10656022803f008212ec78a83a9032a216426092e910b9065642984cb10b1037e94d88570996213a061c1950e62083a049cfcb1ec6535a03ac4cd29e1012619b8358808f02fc7a4400386fe3d3a000c52f260e14bc9f0852f00ea0ee400080490006000465c81d3178607140eb80c3008e2e6c04940c38a42149c0d28c428127101414b82172472302c5fa8c19180602547829262809307142908527034a3102001c001018632e2000ccad01260adc0ba8093056e)) (q (ReplayFast.packedGroup 6 0x49fc15880f301f2111c8de472f8b8a379a35fc3cb0ea64f9425f8a528d2b0e7c10e4387804e0e1a141c1e50506484c39e46178cc21a42301c4cf147517f605492a68bf701ec34a435d972a092c1c081f5172a064c2de855906ba17ec3b7876504124c6c11a8b9d0b86177c2fe45fb84962e5431e826904de45dc1668b0d0c8219848cf868d0dea54921aecb950b7a2e7c4a691a303ea092c0c9863d0b7a203c406880718a21d943b68f131dda0824a708ccf04e20bb41c181d5020e0d721c0c63d03ea14bc8128327057d04a60948dc3064e36aa094c32d02510d361c0834c8b0729744fc8319141910560ff809d0105103620a8609081915763c28fdd0f76204c23f85118b0a1ac2065c2f501960b2a25bc1fd0455118e37c8602880b001c0338fef03d61a321e1c5e526d248a49b043098b8215c48c842958c6e12948428aa28363165c37141958b5e0f0a076c65b0de23fb203ac63d22210166156863304ea414a02bc30b00a7170c320805280ab09b469440538dea1afa017c651005d00d632884c5242100c62ec8ba8805f1314365400d8c6e1334904400b84921c3a004c7e31ec65122003c00b000e40744248583001218ec31b8731001a1d24184825712a653e41668024801b001c2c1901d0e620c5ca2293330b9e175c2e987e712a620c42e58927133a266437a856b202900260058007001a091c12b872f0012001c80e88490b0623c44879003288a54142e785d70ba625844d7892d1fb626aa006c00b0012001c32288490b06500c0068653062e40ec186890f03ea1644a22824d1eba174ca8283e713562584880897a804b0c5c11d8ee326790036003901d061a23c2004c009000e407441c4009801242f44038ee10b7e001c2c18653062e4eac98186cf27c640bc25d871d0bae0034012825714223f6c47c402587e2197c3229403271a16a4a06400d8b06194c18b93ab2606002485e88071dc21b3c38e80250d8a15740ca4009804a16fc003901d0c8a160c004800d11c2194c18b93ab26064f8c817890512ee175c4b986a504ae2474291865d0c663f6c1fd4025a17a0a544038fab0b7e001c80e88490b064fc425293fb004a23a44ad8927062e4c0c817899d1fb62662012c849094a42f44038fab0b064fec9f8880f0f9a001c80e802511be235c01788ef23e226149db88ea805f001c80e8849094a3eac2c193fb11ae00bc01a9120804b2124252858327e20f9c85e88130e16201c7d5880d0eea1e8c2df800704d2009432983172162472ca4f902f0b16091c23f94f9059a0cbc1988239046e48b4209840f069604340d8803908c5002e003901d1092160c4448317001622bc31b9303124222b40188b230bbe227c454807527e22ea4449836f113500c60038583203a222400588af109218dc9f993a7111d002e2c18007203a222432988490d4e101418488a7111e146c31d824d001603b4456933d10324d1c42d889e8017001c184888f203a22243e48849080a229c31d85831fc212dc45140079092160c34c800b0a3618ec01886170bf6221c45780071112194c18b82490962227c1f393470ee620640d6933d1f2e21fa003c031110e2124005863b0b060154029800700ae016406f8511048a22b441f888f062a092ca6695051032226c77882e703e220dc45485e503823ea404f822c906f015c02a805300b2037c0188511115a160c41f888f062a533440c800b0bf622bc30b88490c76146c3278836907f00c42fd93c7115d144601885fb115e185c424800b0c76146c2c18511206e2064454864f106e44d44474837910e092c9a387c98962227a3b8cee30da117ee00580310c2e127c861880d0eea201c77085fb0b060154029805700b20914456933d1112037c7e594cd11520c54437888e8bf7160c2f688870a22222418b8fb7164606b443f45118b060154029805700b2037c81b8fcb11510ffe2e785f081db22bc019c5c30bf500c6005805500a6015c02c85bd0a22064c3b883ff052e037c33090370062410c2c1805700aa014c02c80df0b7a212431d849f00663f2c4d59135142207d418a9454806721242c188192a1a1c1c8b19135121d00c6424858300aa00c4019803500b21a7c32086f50b8617ec6f98d25189e38041a58349080e036c06c8dfb0a0211c420b8431086a36646fa8d53048e03b48fc8eea87ff002c28887710326212431d851b0b060154017803500ae0b841ff85c52242235c3e4887711c253c441b88f08f9300bc01a912110ee235c26688e087ff21242c18699006200cc01a83fe8ee314440058193107e212431d851b0b061a6402a8053006200cc01a805700b209143e480df05c223bc1ffc653059e1dc469083ff1bd11f260c988490c76160c3e488ef062e45dc3f28ee10ed51f26424885f22c626bc2c187c9134e3f2ca8693c712191f262c1919f0ab220143e48f1325da2434437c1fd063a46ea42fc193109218ec2c1805500a6015c02c880f101a201c628876d1dc220148bb855910dd20fe42485830d8a014c0188033006a015c2f6823b048a37946ef8ddd1a3e10242038de31bc21adc28686fa8a231444469872f8972185e01780350791144600585bd109218ec2c1802f006a42f44038ee10a22234430b88bb0ca60c5c85885d7224222f230bc58300aa014c02b805901be40dc7e588cc8a23212431d90bd100e) (ReplayFast.packedGroup 6 0x1f443d388a51285118e4a48bc3116509ce32182730a9214cc2b985710df2420423187f90d2515264138bc3104909ce23385330df20c242b8827329e6209c41693f1105114ce4a18bc3115509ce236846f096a1be42318fbf03c61e2c048806681c3038443242078cb61a3a070c82b0b9a00ac01480e10c7246945c9880f101a201c49e87d90eda3b84321827304e222348bb82cd048e184447e88db040e15642a481ad063a45d2103c6610c2e1a3423386f1126a40d44a440e19056209c2db85cd004e00ac4608645107a14cc11d893d040e17243af87650ed2203c3f886b11f02127c2ac909928b2192c070872b11fa0c1c09888ad1c4e1fe40b4472b9e2616dc34b81f50e5611dc966483d912e20ae31b84a5173242aca24482383ca0b82208c8471782104442a8637005a00a44119119101a1e8c9d08b8707c620f4a7d809712ca254499a897e904718dc016802910562e1c3d18822905718dc88c880d0f464e841f188c510562544463865f060e2532462c2a9157a231242ac637104600ac0148b94907b240c8f789009047203488c441190aa2194411883d093e2f2c32785d3062a3e5c40d881910421e8c77887070e16205c208860b0c6e0b9c0fa88968823048c97f84bb219653ec18a93e3123a10445e686f911551046016802908ae104444b4bcda59e0b3419881710a312f2e423887d012e20d626a90709047208c5778139179620d44178637004e00ac01680290b7e458c407880d0eca1e8c3b68207041a09c4139858d0c2a1844166832708224f8c22b8097259e433a5e5c02b112e230431c8eef101a1db489d917711b525968f7942b12c92f0e31b84a5173242ac89f4bc1896621d25dac31723d514ce29991cd23e114ce2da8532975b0c5c7cb4baba8ce4b9a5d4c0c726bd2e9e3d583e5223e0a9421448a5894a2e62446c02b005250f2442c02b00522214452888d0c7a092ca1d8b9a8a6700ac016855b0a652e6e015802d0c7a14d25ccc3e727412e5e138904504192e563d1876d274218541384b938b76412c7fd8b91805600b431a8534971b0a848a64007800e4b525bbc00719252dc6003951e8ef3001c3bc4b6d800e46225aec0071e052c760039342962f001c8684b0d800e453a577c00723a12b7e00394568407001c1014ad9800e4e1a569c00726512afe00394269577001c9ca4ab7800e487a55ac00728612ace00393d29553001c7c44aa7800e4caa1b6c00706d9192e003864a8277001c09d4a97800e4c9224bc007092d2a1e0038cf094ff001c98249b9800e4b624dac00725d526be00392e09357001c96049a7800e48724d1c0072465267e003920a933b001c8af4999800e44da4c8c0071cb1262e00390269313001c7c14987800e41624c1c007201525ee0038baa8ff3001c3fc4977800e3f8a4b9c0071db525be0038fc292cf001c7ce4961800e3e124adc0071ef5008e003802280cf001c03349578df2520a4a9ccef040a37c24a6c007192622ea49cc6a1282924b62ea8f7f28c11fd628d863d04921fd2493c62d0c4a18ac30e94429243161c2c694d90d652476a6c95028b031a5c2c0490f8d3642ea395c5bf0e55243612b8aa88c4f18c4313490b8c6a45aa482c63b29e123e631c944a91e318dc90448ef8c6e532a475c5bd263523a635290cc8a5f07d429748e18b764c6246fc639199d1d4e362875291af149ca8748d389ba3a1a468c63721a50dee3228f2a81bb03f406e404986f6012220ac3ab0829210e18e8842838f071c8d547b189be1ec2466c5251ec123261f9944687c313841f0426184c24d4216ac64505a922f632290d89177191486448af8c8a4a02456c645239122a632291d4851b191414648a789be546a451c5c523f5227e2e29484913718dc8e548938d3643e21c5c66b0715223e9218f369113191479348878c7a494a441c5b923d121fe6df8d9490ef0c5c99940818b52020242fc64523d9037605e80dc90b71c1c778824b2346161c17348498ca25142067c2cb0586033c99c483f8b963ce241cc6411ee11b0e32086c2906f011401f82c890630c2c91a47898f12128c25089468f1324e4253897c834f00fc02281a705930e7c97341af8a7226e20d3c8830592218c422885d034e20c443d85bb106e21cc0d7886b1072214c3c4884c90730e8c0228043002a013c02892f121e2165c8ac48378592069c1d1801500a217148ac4733881202f407e87328c33186430e84509063069c00a80510746172c8ac42c990ba0b240d383a30b924ec4962884d094e053474842c990620b2443d483190ba069c026804b008a010c42284c710f642740be883109da214c7608dcd1d6e13e41ab8ebd10d61a0c338855490634274022804107e2197c22886830c8e004c00a804f00a241f40d192f48593171c16447c9829a4ec23b9c41d1d79069e275877310ba21640d38ec1094221323b9c4eb132e260449984bf1d8212844a74749a0e60f64979878a8e8f53147b194a48e5707d4a8086ac8c4752547d9839f0bba1494291862300024ab41a383d707b623cc10c9011096a4592394c007292a3ecc0f585dd073e41441eb93df01663cbc30d862d0c4611ac82a844e8e4717141cf83bf068e00047d84291857618ca061c17f018504ae322829080e301c405287290e561c8c39f87471a4604ac25f81768e6302c47924447822a))) (q (q (ReplayFast.packedGroup 6 0x501a386c1f520461c3444145898b124fda58fc5b723b12c760fa85bf23860b9a58dc4c129ba194c3fa88188cd71bbc72545238c8a148c33591d28efb07d43be427b8c8a09ea588c4c50d9d2c3e0c281a2821f0424086810f1a31021e0148086961b03f48ad40bd817a4942424d1bd2419118620e80bd08c120ae08f847081974af489d825d03fa0c8c33385e905860b2c115823301960454059882b20e91dee1258639109114fe7f5833101fe043421245218a4214fc3bd801d030e45ba57bc5eb15ed2c2e0c481c2960b419c13383749607166435e4ac5849609345624aff8ca6193c3288b0e95fb02cc033497f929a25fc52e4af58a6e478255ec39f0bc60f6a54ec04100860b023e0c7c109f926862f189349337061c0d4490989e224224ccc63b0c7e2baa4bfd41d1491259631d853092a33a2469c84071d311f3e03a87cf1dd90d7656e8a9f06ba2cda4a6c94d14a612f4523494d898a130451d49499a1e0a3c67b49438b3e165c7f842a78ca60a9a49ec55b057d24d632e8569279d249648a8a2914ba130c5234915a476131c2628a1a84cf007c010826692131d4c2608a1c8e532c041248ad08d53161430486a908f1188e394862327bd240e31c93f2920307048d048fda3423cfc45948db84b20692469c64505ae1a32468c24b05cd1de61d68778918f0c7c82348c5803a0fea460c05b05c122ce12a82d702550e0612583809157156c40248a5829622f244bc3170ca6093443b917d100e1ac2446c63f04965412432c5e503fa0c740e0913b108636a403d823290ab092c387483d867a0d4a3b4c3f11dea13743b488d2905b1bac80b45898b161624a1c482ba54a03d2414c13916391b1e0218183092d193629086430c6511f689d864f0c9a04e4526847d14d2183e1858efc88fb193c51981230ca22904303860f11a2129440c86af104a201c52b8fab08fa119c25a880308fe12ec511839328e6435c3a4464d8ca2193c12e864d06223f34363864114820c2c4cc46c78d8e193c89d89cf0c9e29a430390bd100e3eac0918139149a2b5451948258982014c36786d10f7644b2369c11b25511aee32980530f76130434c84a107ce11e42c5858f0da6527440c40538982207c36784c1103e014c36842ef8c861a32029c4c1103e533417780530ca627fc260881f104a5334177805314ce175c328883c85df207c40884c1094644a2029c81f09821b441778053103e13042eb86cf0fca1944432457f8c8a1a32177c2ef00a6130440f88250fca2c6a177c4c1103e3e9c17780530982207c412903716f10bbe177829700a6207c260857f0ad644cc588457f85de014c260881f175e1b3a177c0530982207c4128fdb14d1014e01982ef0afe014c35d86b70982207c412878522d2379c5c542ef85de130440f882880a715fc17784c1103e014c414c825299a299c7d386cf0fca2d7c3288b0b1f522e02413c61505d115fe24f84c1103e53344088827105220ac7d386cf0da2181c2bf86b310ca20b45be482b8982207c89948298982207c3f248278982207c368849f103e2044260857f104e449c36748278982207c4128a6885df127c260881f104a20441f3882710aa3e9c36786d10fca19442c5847905de219441494ff105521962b58b111fb640dc58242ef90aa0bbc0294855903e1304a66882514ce3e9c36787e50ca227fc41eca431f522892416cb1f1f522ec2413d49b0afe2a72177c83d079620448b982ef0246130440f88250f0a45a436787e50ca2215441384c1104a0e7c416913b297e2c6c35b8cbc90ab0f2c26094cd104a299c4168854907b20448b984c1103e53343c2883d10ca45a488d486589822094a66882d14cd20f6408917305de048c260881f104a1e148b48fa70d9e1f943288827105a44ec5814827907a2842177c4c1103e2044177882722e6219435284c1299a20940fe882d14ce171444692dd073e2246a728000911b20b4260882506160f9c24f8b79226a47ac3298b1a905b1304a668fa70fca0c2c4164865903e209450894cd1f4e1b3c3f2865110aa20f62b5903715e920ae4128a11299a1f9441e482785de207c4158826907b2d5c81b8afe90571304a668fa70d9e1b443f286510afe20ac41e886516762cac7d48afe90cb014c42acb2915fa3ea459c483d905a4af402989fe905b148c352913503fa2c1496e8b1e904f130440f882505de284435288270afe173c2eb8a6700a620ac4d68b7903fa2ddc96e482b89825062414d1351635209e26086d0904b174c97d42ef8982207c3c282ef0982207c36847d583ea173c11d941126951f469cf84cd14d51cae25d936f0e551f1e0f581dd201d1da633585e30aae2c32395c4c1097a29ac3958fa9148d1cae25f84c114511c1601d8705038d1c8e31e819328f63274667832b27fa1daa2b9ceff07b515262e085710bfd14ce0478ade88c70e841a244118ce22ea2139c1f5041903865e0841110ca038413985490ab214cc231864f0ae642cc391457388c6174c32785730e472e4c49e4573805a242c1598925121212d439144638ae61cac07684628ae70e5c2b987691292479449a4769805618dc25283e717321e943d08c511f564cbc23c89a10976196c742472b922a2f0c44845738056202c3ea8f8b0f8e0c04997893c8a67038413985328a93038413989570a67266c2dd86351722) (ReplayFast.packedGroup 6 0x236c6a8826d1ca1009e3438c170d0619c433d86eb18321b6c608803b093e0c4478c91ad0d4201ac03e809f04424dbc88682230036006403488f3253a3c1c0d291ad0bda3c641228165061e09a401380a901fa115c46d8bc1181a2e640388bf318161c7c11d8089032d01c607e89071e221d02035cc170d0e19c43758c1101fa3c642f691ad048a0594886830f04d203740358d771a4e33fc0388e40832b167c0ca40dd81ba346a606ca271432286c6468a0480d708ec196806a91e74c1c873403b983219ec01d80f5008f4c1c479403b982e1a0c34386eb18321b6c6088f190bda46b41228c1b230600ec97f873918422d9c0238e391a4e102471f4739814e303201dcf190bda46b412286a1260e0ecc85483bb09324f0410f81c900761ce4610c23b065a2a4c7344c1f8792006c1d292c28e8335cc6e68dc70e82352a60dcf19278a059a60cd4a1182f141c36e86871e324f142f691ad048a1c9a60ac63300420fea145c3b902c643f41454c13874a020a46dc9f9140227c44fa891913e518be1938d8e85170a2c79e40b1816208bc91885af21c10a2e46d828a81ab18bc31680d498233c649e2408781523cec68d808719b5303e2f093c126fa46bc94e822307b9040601c8100981b346c6e5890708123712605c1c917a21c4a604c38d067a4bd2603d32703a530161bc887f0656397a5f9c32d1cda0e0c7324197832e33a22afc55f0ac2297a24ecbf30c5e168424e82f5261d2fce350863313360be49ae930e8a4b14942d48bf2980707ac57e4bdd97ba36ba5ebc9fd0ab627ea5c0cbd71cad03f65c080fc86ef0e241bb40f5822e03d25ffcbff064e0cb46e04bff9c6e0ca46cb4bfb83d64d121c7c5cf071d2e365c693c0801f4a5c007813c97f317a41164bf792ce0f6a5f3c31f22892e3621891ae970f149c142864c8e73390c71d8e0516f22e32393d203170e0cb41958e5a807700ec68d8dcf1b42371c67d8739014e3624014810706fe151439347399b9a33ec1e68dc68187030c68d403b807a00ec01b8cfc815700645f3402d8b8e4d02013c029005a009c66a40a9815202aa080c03d0e7103f607e8d11020234625fad48f05d92fce1ba94b4832f335c66f819719e902a605680a8815702a40558cda97e300a4015802719a5074e00d8f3083a3074c0e881d91bf914be4eb89fd13de26fc4fd855b0a5d2c366e38d1b1b8a352c5868dca97cf007409e4be58b3e53a24adc0ff0216357206ac0d512b52c1629293968daf1a84115937d0dae2c125f0c23b1395241e4838d1a818736246d08d730186360a5eecbdd1ca1241e6c6890697a300e45e84b67815a2d9a5efc04f15b1029e0538b66970304145c0404796f2349c0238d7693371a8436b82f10c65149e4cd81a90a4e18ca5eec32d1c4d2f5e6db8e2c84db34cc6b2826d1c15065e0858cf319b233840cb80c1054246cc3a842d386fe0b4a5c6c54514ad09b61368b8c920f3cec4838d4a97a300f401d8d5483a737b40e98e7483bb010c0ee8066979b1f2c18785e903ba07f4190823297971894947415f82be04f2404c10f10112f0e6a48d9f171a361a07ec107020a03f46a34071817e01c41274b999732349a57ec03f15f9000e675800319cd2f064e58a5b141a29544a589f8976318d4a444baf9e6645725ccce191aae2e347024b959d960dfc75c4b939c86076470c4b919a02461467240a99b2202a46714b8b92ce3c5206ec0dd19f52e1e70c83291c61234e33088d281bb336c6a5828f232e03725c0c10b01fe344a5bec10525092de671f84f51c8102be01f80af00cd02960528d0e96cf459c67f41e383c607a40954b6382f205ec03348b18b6e16e44584b3b807e49f41ea8b3a86db096412d89af068a0dac1b684e68aaf17942ab4b139cde0cb46e84109820a0422053c0a719f5249e6ae832d1a9503d635080f50dae46f23dfcec309f23afa39ac0430e691d5610289cc8e7300dc67c4735935e008c0c18f2c8213042407e8d4c8e2303fc0868d14800700f400145a384762d9a2b2c7af01e9057e03f822c822717147e240bd89e2159408980bd196e13dc2d18caf1826057c0a58389023611c45fd8c2f082e10e42fe8c230e3e030439c9250817b1a8c35084f1017a25fc65b40bd8226159465b841709ee168c6578439184602f439b8fff190e058c0a88bfb0bfa30ba089c11318750b4e01c80290e061cd416984708acb044c65b85651876168e27a8cb28acb168c2788113197e30ec652892716261efc5b185650e2207643aa4b6381522fec0b18c868f7f042c388c68718f1159601e86a10d3e1c443df86fb05221a0c34385ed197631e42b283290a8a325c10a8c58962700a40138c1302be2fea493c37f0eab1a0c65d46218bda1bea2d1c5ad0b460f5c315862109e2112c5b18cb685231a842d1859b0d3e1bec34185fe83ab166c7fb41cd968e0c4c5894113996e1a8c350862b0c4216b42d184f1129a044c227811f039a13c4930411389e2044c9308cb70d461a842d685a309e207361ee89090d7e28a20e5c29101e507260e581cd03ae072470441cd8396380c0e68e208397072c0ec81d51c0d0f7e21f892686bf10743aa83df06bd2ade12e8ab696ef09943134b5780424d02148c42f05211c56083871480d733a40358d0296770d144d74b3989721bac83c495392a638ba594c5e709c6)) (q (ReplayFast.packedGroup 6 0x2d8461f42e180b2022c26a931f05ea11b4280865b0d4207268ca8c1f0279053e17c83b48243123c9a4405980b217b41c884710d1220ac0038ed3004d01660458059029e46b407a808b00b201dc608865b000e1a842f6804705c2123c1bb91ad2a2e1a348ca81c90242008c82b847085c33c648d680591822022c00385ed09ce0b841bbc6810f9605346dc42e18bce196c3508376814f196c17040598cb6022c00386a101ea029c8d68e9502a20bd41e283c9008e172c3ee830f0c8a01621dac275061d0dde6ed837680b3016434643778d1a02040908b6d07b652ac181ccbd23290b862f486e283931a343198121236d029ea1686e3090e1e2a045c08b09aa136c284850103920ed436f80070d4211b402380a7230604bc33f855f175104be0238443025d029e00380a70d42011c236811b0cc60b8433f856f175225ec048855e85c31a849e08371003e0d0407286450779029e35080470bda0ddc05382e10cfe07ac5d487cb0abd0b8611a811101c21a84023846d023613c400385ed088604bc05b815d03ba15f4122868d038a187c32288af058e2f94181852f05c202960808b950a4a02943a542e19b56353c1508d8a825f0f240b583530386007c9af40a782220ddc0808007014e0b84097455f818e0f240b5827d0c66119619e83fa825f0384350804708da044427880071ba204bc0ae8091088615f4232855f170115f63408677050e2ea41fd82dd002a25ea232c11b0d1a256c322874b26be071494b44438c8617248c880c70e7a1a32097cdd11afa05ac67b81c3025e2ea4340895a876b09b40454387939227845058a4b127a2932102cb8725e90726003808b0a1214040e484b30cb617b40b482050f960ed498481eb0afd081604585010a12136c0e484b309e2460c05380071bb616ac134820485c31a240134283939223c44e142059afa37449168d448393022c280850902cd03d61d190de8117196c78c91ad000e1a849e28ddb0ffe17a43719091011632f407a868902421a046e88d7d08e22db41c69099178207242578ec51d2a05746a28eb916fa3ac20e4c4e7040a0b2406a822123723b1207acf19235a17b40458245011e17a432d9517000e1a8407a84e121962acc8c1861d07ee0fe42cf85c90d1a008c5fc8391037a15f207ac007235a3c642f6808b048a32f4848865b0bd21b8c3ff8ddb278a139c0e483d5044603d42e48ab90d1a1914127c30f1d29072684882c91b72058c18786450d1a461c2218be50459022e003865b0bd21b8c3ff8f19278a46b433884af09ce072434481210d0211c45b682e121320b241348219044637446be8cf70bfa01b438f872d049e351423282831be2383c4a9808a83933c649e28671095e139c24f80072122196c2f486e306221ffc8718ddb235a17b41228cbd01521b541ea822301ea2f442e48ab91ba235f467b81c912b62e541c346d587962e4411d89c513a6271c4df8c8d13811b0678083c927620fdc1c690d48b0318dc2c0467187921b4c0b345ab861e05a2292c0ff0216357a286c15d079111262cb86c0814f2d9c053417f82fe1c121dec68d018e0a1a1dad141061d0eae1e9821c84db17a498f41c38c8a0a04346415f8c820c345d440f58d420f4c3ff8bae818702cc202402796263912003c0c30222046c01385ed01ea031407280070de2046c2f38471280a0ea40e140078c8a057c2f384e109b61b7436a84712a2e46b434390a50712091400394ab01020f6a003c6450bce001a07ac0c30236009c2f38c1701ea38740e1c11b0bce1a8437886710cf611c4a8b94050b520e9c1d580c7175226bc8b740c38186305c01385e70d4209b407a868300c619c433d930f221a070c03d822326fa14948ca84af027909b60618c17004e179c34186710cf64c3c8868c070386088c9be94b307ae0ea404041c3889202041ee40d5894e128452840c3982e030c9b790e281871bc40af86eb182e009c2f386a10bda1a0c3439517235a4f14338867b261e09140e180f500c63ebc1cf91a907ae4dbc04e8223044203549be86d7252646e48ab906704d200840d28a8701862f045cc832d047639ac4e384bd1391070e01385e7182e17b4375930f02be46b4122867b0ce24f143438683038638741cf91a9251a50149b7822304424df436b929522ae09a45e0820504da0a2e6108b7884db346c6e584091785081651b8a2b145a281c4f98bb11461070e60b8fae800f1a84003813117ce07f411581c3161630520cbc6dd0e4d057e3788f1881eb1434238839f2809030e66d8d91018608146c140dd879246c41cf838d111e0ce41eb4071873e01ae2e583c4804f1bc401340698c8a0c3a01dc23b1389009e8d68f19004e1a1c2f682450076054c0ae8bdc807746b478c802702361b4c34385ed048a05f41e4816117b9009e34385ed1e3246b41228027278a44bc01d814d17b900ee78c802718324f1436d867b0dd61a1c33886830bda46b41229517182e1a8483a803b02de12bc034808103a6303c9b7806b16164934319919507f501ae116815f0b564652034c321183100ee0a882f5061e0f246039307071a0d4c8ca8c1f0c95009e78c85ed235a091433d86871832304401d802701ea4c1c3bb88b4804f00ec60b86830d0e19ec3758c190db646b4a8b86a1004e0ee41da83bd1e0e023c0b1828b01aa06ac2d8821f26de) (ReplayFast.packedGroup 6 0x2362d08000805313ac76493e5121215fc046400180020524014808f87e23c02014c00102ba00040148155187e11a432f800102920554014808f0d4204bc2af842b20e1023e000802902aa30fc32f8001005210440aa8469011e04a473b83c901ba075408d8525152614dc66e82611c9904a632f8469085614340ea855f0235023e32f8001005210442b940298bda0004148800f82ba0e341e44001801e0534014800f02b2000409690790251011e7628dd11d9235f427a92a28053003c0a685ed00521bec148846b0d06000400781590cbe11a4023808f254a46a42f3839f015e0f5c9448223085a16ac13d81ee811f17b401486fb08d6003c0ac8001025a11a409e83e3011e02440ce819b1f5e16aa0cdc631033604aa0cec845116221ec42c91d910b9066e4c8819b00cd04f602385ed00521bec148867b08d61a0c000800f02b224e409e867100d216aa09ec65f2a26460c2f686fb025a1154047813d05e209944d5936d261d04f62d588a904b626bc3258bc106720a2c39c4029805210b41f9862d0dd6069c2358683001e0564000812d052219ec0428469061a0c2c04780911322019c09e8f6703de06dc0da413d825a06740c192f1036900a6000802908724a34007867b0052460c148846b0cbe011c31991bd200e0aec15e82288053003c0ac865f00021154375846b0d060a4433d8469008e00a41b481a70616023c5ae83250e4d00a60d3830d0616023c04880670c6604f429380290e4d04f683e8f67069e3d2c11389351e661c9a000c00f08560004040c14d1e01000600080808253166c73b4081a0f2166c7624001801e056400085ed032e1bea000c00f000205342158f00800310c400786eb02b21ad414884eb073e0efc16480010e4d01561ec83bb07ba01144dc40299f8e0c92007c65f0bda105c02381d5079200a436093b1242e506c2e584350df6441c0a1830f056e003c192812880531e2c2348081254200a41cf83c107b500a6040814325421e2c32f802900aa10d421c86e1017635f47628ec908ea4f944848b6a80d344948034055805206a41e4865f00aa110c292868d0a6e04f202ac0290102050c32f864d1f2606a4034865f00520204218842b097606a4235817d00960f240ea8469183e011c20b8d99061e003c4d7833b284a015411d89cd13a627244e18905138900a60d481d50f16011c23585ed0cf61bec01481d3086a486c80341d3810200a40d485ed0df6050c7d781a90bda1bec014865f17ce020433d846b0d0605f402e92a108d2074a014c1a90bda1bec33d846b0d0602040be804b079207542348c1f008e197c1878671005214942e4864b23220fd413d40298bda19ec0d486fb008e0c3c2358683010205f402e92a108d2197c21584310dba22a401441d388621b7401441a981024a8483c86410b960c34341822c81030f248d881d50f1611a42f68081073e4b244478b290b96172401086fb02ce074c18381a9027b3b146fb8a9281030f240ea8469183e1e2c023865f0bda02040b38221027a190c9b58dd11d8a074c17a86e309d63b24130c4f527c904f62f680470f1611a460f81d50102059c11083c90cbe105c3469195027a0c1c17a839115ea10bc09442218cbe19ec37d9195027a0bd417c8d99261d020632f86410b960f14185808102cd04a609480559bca0f3402a8e22836b197c23584690da6013c110826116ba2b64011842f036a0b1a110c32524d608841c3837917c208ec26089d486f335d41bc46d3a536019c42087d5106519de2a288f68ce31a842359007085e22a2326c42b1e0213aa30dc2af0451168634390788b372a4c2bfc23b1c8900de01e80371a15081658282048afb355c6938e3b05a6390a208c4110c362c0a208c69f02bd0e361c692430d0619ec208828904fa0c0c60489388abf19fc2af45739ea610bc322828904fa18cc6668c011525157e8a4827d175114be7fa85fc834348bc97a81a1061d14969b5922f07e6115226dc7891276264c252896c845b11a41e491b10f160f1419d92f5245208b2224cd41229635b2221c65f0c3a3b9422a43cd9ab6452c69443bd8aa60dca1ddc3d9205a16a42d083dc87231a94882437789422f22046caab09422a7a014c229215e421c7aa8f510892008497a40038ff600a439b873b1ffe08f411d832d011a000a06ed2c90f16166c06e4353a1220c3a181c30d0df50beea1b8aba844f2f7c856422197fe387c730832b1b4d00061a38001044e08841dd42ef9ede3dcc1ff42e185f60c920e1cabd038507268df85f2838b16d42dc89cc83870e7c3c585730791016602c8eb48237070c221935f003e0d4a05dd51d1d9102963ce891a801f09ec19e800e811716dc7ba9502801f4dac8c782ee800f003c003907080b30f34686400f8116003c0a3808b001e052c062811b01ca016436983c880b3196c26a846d0792307c02387dd117604f2007c08b2522001c350865b00b213c426a84db0a121404236846f039201dc1bb81d3027a4a7405d80d301a219349b582e1008e02448a48b0d00ee04f400e814d115a06a4653800f038a460c05242e18d020c0a0e4c05908da140426a865b01161a84170868106ee011c0e44377800e376a170c5e900b21424280816f0116016426a931f05ea074c28082e10c864dac1e442e180b21404284816f000e016428485ed05c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1294102434f8d32193c84b8fca8677170c30042d3a9f60c54260882529fe206423c87070a210b26164856b05a50bd62e282e916e62da459384a522320c544038ee11f2e0bd45b743038b8a13040298b2b2182193c50882f58bb215ac2ff4053894213041f3831529fe014c41284790f4e20642c983931de20b9ca75860b12e10ba67d98683057902362e2857116e2024404641d78c6e45cc18a81d685a70b242ec85fe8593131c9dc8f0f29fe193c50842bd8b8a4fd215dc4a706ed009e2508026851f0b74033422787ce3df49dc422186d2053a102cf8d0d5e201c7d58ee11005077618a92ed1de62092099c65f08d200040ee867b0d061bec18186870d6e1a7c18585cb04420fc455783a3271a048c0a68133048e0f1c1028a6f14260c541748fdd10423e5c8cf8a668443000422b822114b2293c53784c1044e448c533851d0c9e3f2c40d8a1313d2092c4874227894213ac7248e73065a3c445124221973a2e2459a8a9b15b60c549768fdd10423e5c7d38a6722462d7a10bce73065a0c9c10b41dd800242440ee9107043329b451a8a6f14b245cc4038fab149e1304a4f8ad50ca6048c89d89fe842f13f4384805284270c5c35d41dda12200040ee8105155e12ec0918a6d14de1dfc50941dda122000451a81cb94da07745368a4f14de284c52c83150982072a0eec4a5094e2ee20ebc9211d05072e3558197903220920afc5bb1399047e2608a4e81bb15c49728b7081672cc45938a8b0b7e0032043c5bf11e101f6253942e80030004007c5a90b322242000c00f00021a7c06e86b500fa1a5403e82192a1601f60078001010e02cc06e86b50d3e01f410e40878bda000400780dd0d061ad435b8469010e02e40ac92f91ece023611383c4810f003c06e86eb0d6a1adc04384eb0f921932043c00f01ba1ad434f865f0c820c2c0438105032e4dc2043c08d001e037435b85ed00021bac0d38ed30d061ad434f865f02be11a41858167016e4c340ee8f670a4a2f94a75936d28b20e841198087064a4cc44c8408d801e037435b86eb034e1a1c341869f0cbe1904234842f0f5e047c319808d03aa3aa46e683291cd503f69558725051d0376848800e818700fc061400f801e037426e843103964a942f686fb0002088407e8217042605442f68bfb03ad084e0008221039617b400792a50df6037421980b3042600fc00085ed1da611a415e84048443003c06e821988620b2206ec00f043205340a880dc8433003c0e592a50bda1bec77a80471d8a003c2f681cb254a1bec10c85eb000202cc01f839f07ae10dc15d4219aa16003a0e5c001001e072c21882190591072e00780010432542a0dac39f29d5047e21d81ca815302cc7e490771806077400d945f06e60c3c0da87fc810f154c314400f800217b420b8087001e0fc4a0d83a3242e126c37d8435029a41dc0a480a8801f021c000811f0bda105c17a86fb0d4217a4007822105a6059c21a9183179a09a40238448844317b423486fb0d42053460f822085a7115c0008235008e0bd42f686830df617a4987821528be0b4a17ac087008e3b1208fc11f1fbd021e24f84af05ea021a17cc8f114910bd62f686fb0d06000411a845705ea2e3416942f58bda1bec11a821526fa0b4e16985cd0ba2288a169c0eb146e03ac5138a51004e296a043c16302c2000420b80870cca41b42f484350dc608640544087895e13ac04342bd8c3e191498542bb88d611a420282918c3e19146f5422787424e0a10dc3f1281908467628dd109ea3b220ebcec51d72385433b8eca832f16942cb93ea820b0fc41d1940c81ff084410d85b081fb085c7ca40eb8b6e3dd432440038b9e17345354001983a00040ad8002815335144a48b191ae1009e25f87b28007009c001408783aa3b22013c6890d06009a001c00102b6000c6e88003010e10e4000816102c62e546a2810519ee02a47658e4503ae3ae401e85a2810f00040a880030002021c0b18cf6810f374420b8d7d1ae203fc060852f01d5000e000815b044e1a8433d846b000610d49b790068007089c34381970002058c0b0868708d611a420b808701fa02a41488927047a000c68d8dc705a6373a148cb930af9000e07e8927065a000c6954087844e000435b86870cf605840b182910d42197c20b842d13360c3c134827b2562149407e82bd124e08ec11e82bb0072021a15ecd572296349a15dc927065a452c69542918cbe3e92145d421157d098650584bf140908b644094c310d1089e00086b70c4107be56c82c48397045c8de81ca83ab1afc9f289091451074e2e7891c819f18c40674129895604a20dbc105101106d612e8b7683532b14394419d8b86379a0cdc5b728ed0626266860282bb199c5f34155820a1c420a7c5dd20e504f61d388c88277191c86e412f863a04ea096c6a3157504a63518a96823716bc53f408d87e21a8c24a8497264e169446b8189077a189a040c87b10b2213443580298c9e4302000c0010d0e023476280291df2011e06a8a5b14921294517402980021a1c65e808d0d02197c01483f1271a02040a786c0805300043438ec5197a023432f811b02b2053401480470d42548c7c983b4823700043448687197a1a0432f846b08d21e2c1e481d502361b84371842b2a460ab43e9827505e22c1497a411b80021a1c0148ec481ab035451684a3146d) (ReplayFast.packedGroup 6 0x3760eb81048167037405942179b5e13e474742159baa3b3427b8ed083970ac430b410583963732054c0a90209075e27984f51b91072e27c8ebc834313a44bf8ed0832b3e34302414f92fe13a4749413388b23af2082cdd709f23b3a06ec4f309ea36c2061c57901b902ce6da84f91d3102a627984f51ba502362bc808c810321fc6028da480a7130425083e70b1100a6014846924860ff2014c02900a641a4040405380520204051910700a5028e26f92da80a7014c517805300520c3c15b80a90c6e028c42088e727e6265a051c65f00a60204187864500520adc9c6824701520fc4351827b061204cc21880310186283405980a281872d3c55880b38b065102014c0290616014c517810508d6014c01480810cbe02cc377901125b6231c3358431253242240188fd1042a272c52b89f914aa37644f140b380a62924029808114ba041401486a5015212941bc8205100e3b8450f8fdb14ae3f2c25d92d28153014c52d40a3939a2a1455683171645015632983170492226a014c053020a020401486410dea2174235865f08d2075a014c08100a60414235865f08d200a442e86ef016500a60298a2f00a6015425d8081086200c452e8a0d062a00a45dd8aa5176e18dc7ec402994b600a452b405580a6197c040810508d611a402a86410dea21740eb405580a621745178047010211a42358105061e191405180550d0617dc0da814f01524142051c46908d6041402980810cbe4b6c05187c7079902a611081a115f9028e05180a9062a065431b93f32232201c7708f131f2e45a45db8b6f0fa22c5202ac5dd197e11ac32f8469061e19140618054832b2eec1f38bd32a522dca059c30f0c8a075a054cb3f01662d32051cb4f177a2f6c5ea8b75156207d42df938b227d02061dd805381020c2c029408180a6441c0518053077a014c05181cb0cf6020405481950cbe090a0cac4eb1212011c76040a98146072c029867b0cbe28e412182168103014c0e5867b0482028c08285f7060e11ac32f8469048613ac05481d5043202040b18151060e197ca7e92f706121494a758195060a18c4a8989768103058c0a885f70bea19ec18386a50cbe0bc417986330b62304c21683b1006214e40408fd1132208540c542438d4a4b74a8a82f713150906352846b085e01a210cca39042f07545298a7113aa021c51441cb80a6028c0e5821708561a9496e949505ee452210bc0a30396014c08286a525a5072e082846908d6028c2e28de70482090c03381d501024a6a051c0530616014c88380530002028c94483a71469028e02980010431014e02981cb0dda014c32f81cb0dde4044082846b25b6176c18893d90d4211a418786451b32091c120824300ce210426d884d10f6028c41941cb80a62ce4029865f0396137c45381328397014c00083031469014e0e588d500a5075e121840480a7072c1f9865f061e014c35183f1056e09ec18482bb0cbe072c1f9830f0c8a014c9c68247056e075c2539173100e49ac77082172882225c4df4217908227bc45b813283af21ec09984dd042d014e17a845700a6129c1da82d303ad0ed68b9880d0f4618dc2538a0b07ce081420585c5076a2812029ca37142a29442e2805287e7072c082846b08d20904121929a87bb09041e6c24300cd0ed61a381b48397000451a81cb076a12c42e587c9155d0ed60e5800108ae29bc2e58a1300a6293a0e5c001146a000453681cb0c6e0ed450993f313fe0adc18743b5800229ba174c4a305a504ce1f882e9061d041609983b5020a0eee0008a58820b0414185810502660eec1dec6ef1bb50eee082813300020ef41dd8a34877b197c1f884df27ba19ec24e43bb820a04cc0009289074f0cec5368a4f144a41047ac83788677293c25f8a24820b04cc082833b074e000451a43a78266041437592b9026604141d3833b8dd6176c19d43a78266041432f882d0dd600045098a4f0bd21b8c1888a2527720c343de89e913a23f7498941058266000408283a7076a28d2082c13309be04121d3c133074e0ed62ed86ef29190e9e099800106050e8619191c086072d145369173100e3eac509830313fe4dbc2718a252772293a181d173100e2034527824d1f5618dc1f393b921d6289453390170d06448a174c77904350b2631b93aa8577281c51b89f311c228c210bca15144e0c542638fa710323bc455781230fe6274a099c217026617141d184af27d22aba10bc13305920aec10b830b145a28bc51b838705d2286210bc2c9061604cc16482bb042e0c0c5244379a232458c549430388d611a45289173100e3b841818a1d0bba3f6c5268fcb1f2e0c4418b89f703fa3d94115809b0372037a181c7531f965374526886f13ed085e09982c90576085c18182e9143d085e1bc82e9094213ac5138217293e194c89a89f086f312841f383cb070e0de42758a01226a085a15dca3906160aea164c13307420b2446a8a2f05eb28b40238a0705a628da164c3a1026623541648a4905ea0c0e023820514b50b2616481d783ae294450e8a0b22e63f6c18a8807102a29320ebc5d70ea6011c52881d714150b26164845705d20c0a164c5c505910e8651c813311aa04cc15dc2bb05d228a215dca5d0576294c9dc87bb10224464538438d8d621aa43574387894608121bcc6531769085e22b84c11c923b44343821686ef)) (q (ReplayFast.packedGroup 6 0x4dac16383bf04ba09543c5830f10dd1cce06f89570af61be404882bf896a261a06fc0b512ae15e42bd85710b8a05045b184b502f2054c0ac913b0082005402280df22561ccc00a8559255e0efc1e6820f1132230c49f88ff06220afa399c509255e3a2474d8d6b1a721ccc746442d805252ba0f0c1e124561a42215c42d085641ca44dcf2303063d549774891894e271243fc467000d21bea0b849102d121a682a879490bf031c39e853a90ab16fc85e931504112126020902883974ed40e59092905b3f2c2a384bb213d20ae2158006811f4bfc257808e904f197c3bc448182c204aa172c2e5090120562dc823b0ff71d943e687fa81fb38bc9a287cb1a0e03f467748098b9e3daa3e8c8090c160b9a07dc0fb019a1f422d0c3e70982168230ec6450a7a1984583861d2225202625e83ed1f3e1164250914d081d200e18b89be8997194481a84cb07da3c723efc5d10fbd1ff69d48a108ff7220c0c6813a8fc3127c78080468fbb132c4ef47d39ebe168a3d7c313191908c633086450f2a47020c4c2310f5e08c40c484cb1435180607f86008fa343b49008f3c8f9309242c047c792ce501c011457d862a15f23e0c31713ed1efe18388bc8f67132447841bf8bc642fc8fe836f037e0fd44b345c38c72277220dc69f0b8e10da20cc41b0832170a3d7c1891439189e2668a26801f003c313444f801e113a310c00f0c4103de00780f6817b003c05e43ab801e0eaa1fec00f07f91e9e00794c8874f003c1d34303801e0c0a3cec00f244103fe00780fe8723003c1c84069801e01a23cac00f253d159600785648f27003c424478b801e2ea2223c00f088d1e2600788e88f0f003ca5f477d801e24e215bc00f056d1de6007938c8eef003c8034755801e4dc23a9c00f1f611d2e00791528e83003c77d473b801e4b7239cc00f11750876007821c8e5b003c9414729801e465213bc00f04ed0ab600782ac850f003c1434725801e3d12220c00f08811c4600791bc8e0b003c42f433f801e0cfa376c00f11511b8600791248dbf003c8dc40c7801e031a36bc00f1e9910f6007843c8b63003c2d84633801e18ca36ac65f0afd1b4e2e982b28d8327c412489da821703c408546bf900e3b8440787d91db2157221cc64504ae10e22aecf9710020c442ae46bb9ec653321e9c00f0bba167c2d783d307b51ad61d4928a8d53225ca6a4695948a132c5284681949a21944fb467b862a282a2a9c5a5075e26d42a94677875246620e5c00f039519c604b8b848cd34cf44f8464d938e133c4e1462f812e28e2256caff1ed911262248fb4832b128c0ca42278942089a145c631051502e631280b8819f189406743b1895a0ec230ec61d18110db6318836c85f748c417d409f9676027a299c69b16350df632c8ba6825f0ee429940b987f204ba058c0b901610d7e1be835e8c5b16fc3be446186fa11820bfc02b02fd00a62338028801f003c64246298bd62eaa313c66d060610fc7a143d387a6177410e8600811f13ac04784ec8c431a940fe85f70b61180e07a83da8bff17149d845d98002001a27bc5db0bba13aa24ac66d058d113e5878f69035510e64c5830486e7197c9678450836f3a3c27b8e92821f1134227866906e5040e0aa810282171134022899c82134c2421c87ca8207042424a81031a21041e0db810f1b46041c0858d1c89ef13dc6d745c39d3210746b5405d80ba23022d5d08b246116a60c985bd0419168e32a87868b4342d43e0419d8dea06722bac3ed097a224a20fc6430aea426220cc419083e359a005c6590015166e3ca8f80886f190c21b45998bca4bba17ac651062a518417a8818869f14741a74589862a22322c1d17f010a0e4c1e2457f8c8a088434740f7822a03da2bec31715f115760d691a08a4b3b5c2928e1a8a4f53ec18a855d102e3d6429345738ab2234a20dce8d1d16106c6b1455f8c6e18d4599452f847603aa293c82727091496073915480e302140384521875e0eb410780228a2315644b242f587ca0bd2153c24d28e20a9a286c3571b0913e682586ad0b7e273227ac65d0c86477217ac63f05e913ce18a898d0da112767ee88130c91126e28d863b1e3510ce2198e2483df2a740f7449582aa042468e44758c92446451a44699da60c3c89d908888ab3b4c2174449933e126a090c0d30241110e4e08313137d10ee0f281a2887307ac34843f387e636c221bcb570a4110ce73d8def0eaa33b2217c7e11b2636f41968e32817b02f48dc44118b3e169c2ff44059b5a18bc6ce43fd8ce619f408a929e87e739fc1948e52875717dc1d543cd879a34da1e0cd05230a33b20e1c3c103850f3669a8401080634c21ddc63904963d5a1dacd3d1d410ec62e593b0874f19e4337863285830704160437f9d4a3a9c27c8dba86f30dfc75943038c8a474a17bc7bf1b9d075e2ef812c82bf16fc0af40dd81ba075a17ac24b27ad086634e8854829f1e4c0a740b381660862169c31514250aee31b950284f7156490342158b6e173c8bd40a9815208520a7c14f162e09ea158c5d3051f16fc8bd427b842e283413d8217029e272c52e8a5b0b7e0c548bd85d7143e3874091940f145d09ee10b8a0d0976085c52d89cb14ba28f418a82439f722064120cef10e0e2c72110c2df051d086674b8db309ee3a6a10bc2171d21075e6e58ec109ee3aea082cb710d15) (ReplayFast.packedGroup 6 0x4b6c4d841af87da105c33194930f6e1eac37789a906ae19542828420832b264c96d8a2f1262263a099c41d0a020a4c43d8495035e04cc0ca93f1145d04ce2648997082e013402884710266253a0d7c495083a0a4c43d850109b6265c4b484bf0946212422b894f0c6e241411384fb134a0d1c0d744db892a1074149887b0a02136c02289590946366c4af8937006242cc327895c89b70a4c20e850110f6133402280430082212426d849f1f1a1a0c32f868725e2544c1f186311dd20b1c329864f11d9136e01f8045083a1404149849508e6136c02c4495883a0a4c43d8501008a010424a92e9008a00fc25a8059094a24da24ac41d052621ec24e93f110990a6e24f81a68527107443d884d0a020134022803f00a218dc14984f1094e01642578981098e0a6c4aa847102650a6e02280430082212432f86830d0e544c9788ec707c618c44ba8495069e14244718e110536399a149c29312da144e25781a68527216424e8045007e0f6428991ef0525144e97f812302721dfc4204501807e01141ec8844883b107428045098086151470945018dd60134025804f00a24a6a277c65d0aad107637b803f008a0f6420e89230dea24ac27786410a12545a277c03f008a0f64020844d1236529440c8ef10972172c96b8839117e225497688fa883b1bd432084ef0a021074424850980523c2a20ec045008235bc026805108e23af475b841d11391406277804b008a010402782451c82140422b844d0a1208ec4c74509847614164af845912891406025804f048a13bc720804500863af4341951704764bc4971898f128a299ca93897889df131c26784cd12b24b8c4b6449d812e253a147c5d7051d12062e885f2885712fc7c8405980b23b021ebc5e3224610aca3281171f5219fc1eb85ad0eed10ae2f1842a837f21240df446f8626475a229c637094e45cc40687a322a21eac1e9d14d1f3d0efe32289af0c650ece0fa849d05cd0e4622d87028713196c89180070d210dce2518574851b120414642ff8c7e3f9217cc5db0e81044e34f84b902261cec311922f07a50afe1cf878884fb16e40fa85830fa905b60b4816d016b02d40be41ed8626284a0d8c1b10d79079e111808282f31bac37341598b264282061c5e906424c3a02bc0c300ae235452c40578186015c59c8a5c80af056402b8a0d062a173c7b6881d0f9a20244e5415982b22974061864f14ae067452c8057141a272c035c1f50faa16e48bf8085072612e403541599672030e52d8a2f0c6e015c50680c313c6092c0ac89cb03ea16fc9d589f9064605e48238a59217a2f844068855223e064c52b83c314a905e69b784bb147a4b1ca0582f882b3015c50680c313c6092c52d8a2f0c6e29749f393f30ef64c044fc8a3d0c9e295c81b92cb1f52296452a81d3214e12ec9f2815382464bfa061c057141a296c5178637018629749f389cb27e627e42df862d205e173c52b903714b1030e52d8a2f0c6e015c50680c30ffe054a061ca5b145e18dc02b8a0d0186295c06f815393f24eac4e540df86462402061ca5b145e1bbc52c82bb101e1f342e680c314aa47c44e540c380ae283452d8a2f0dde296415d88071e26203c3e686a10c6e272c5f081f520463e0442a89f90ab2063430e405780ae2ce40a980c3077a296202bca5d00ae296430780de80af171402b815314b605648da885d02361d4a0acc1391492297451786a7094a296c517813914924fc451e813502621a9442e9119040a201c50f8fab0e7617740ac820109761f1a0a9ca5b145e18dc42e83071396054c52e80df14b2458c40688070eda3eac0bc81e702a204e40ac814d27a24f920f3c9cb13c607b41848a550326079a0f6c9e3031a079e8bb913b13f105e6352849f008e04e44b9873b011d054e0a9849f008e04e41d1934f2271054e32d89cb060e278c52d8a2f0c6e1a5c89f880d0eda054c4fc8249059e45dc47c818d14aa4d84321830914ae296428e8657228e447c155890f07c628f41888a49072249ea0a9ca5b139628bc89f88071f56196c18f913b024604e40ac8a4909764de49478a1e8187037c52e8a5b145e18dc42e80c32892201c7d58153269a0bfc25d815882a7296c19086372892201c7d5815314ae46bc25d8b6502b3048c09c910f1491054e4fc86571f5a2d949e184bb0272278c3e48a4881bf173c52d8a2f0c6e4b444e540c3893e2c5c02340af8882114a052c3890a02466a00ac27d0c650046052801512ae15e42bd86f90022189432f8675096a42040a0851316c652f4a8a84ee8023005400889570af215ec2b886f9015e030c8408b6302f20104009804506e611440f381ed0c622222061c4b5015e029400a89570af215ec2e286f90a32144c05a8b6302f2545427780c329d902be00a89570b8a11bc05794ed0122030a057c01512ae15ec057809112f502be052801512ae15ec2bc846f015e119c37c951509de211402280ba814b005400889570af615c437c84b30cb6176c96d91e5298203b4a4684bb016e037c15f887b02be3e4c052884d11e2216206fc65b29ea1be42ed948d002a4b6c65f85c512ae15e42bd85050a122d8c0a9815901fe0ecc1e6884c814b236448f88fb014a245a008c011002b255c2b886f9096a227a008c66112ae15c42e284b30df232fc06f8733008200540088043096a4204a2e86890cfe))) (q (q (ReplayFast.packedGroup 6 0x3f477e86fa83570c3c25c81ab03d200048d641e99c8e3f446fc41ab835609146f141b383d214a44cc847315e22b0464d8bed136e26cc12585bd03ea1c8c1c085cb0972156406d8209193a1d8c3b382cd0f321db438484b30c821b0c776827117b210b42038575081213f206dc38103ea092c1f3851b0d3608dc11c83a50f9e01d41a583490ede1dac0c087651e261c6406d85a920460bb42f185db024a1c7c3ac81b30e010e9611c8237070216f419382d1262606043c1834b257d07a629489990b761294359880f0eca07a45788ac11936092c0fa88f9012a07ae193820883d3129417186a7061e07a425a80971d3907a625282e30a5226642dd86b3101a1e8c353830f07ce1bec9b180fd8a52391407e8fd103d607a46f88e9f0a56102c22b869286bb1e1c46681fd2276177c18e83a50262507c011429f87360e7437e426f86ba2e7a0d9c1b30e2d06060fa824b032616f41f3863d0e261c0c38f87570bc60364301820d0ec61d7c3cc876d04323c4c13782ed2626049c14f81b30a6a06041a486fc8367150c0d946038bb602222f1c1f50496064c2de863d110e2e5c09380888bb701b41ce85da8bbb12843f7435d8c1e0d722edc3e703ea092c44382ed0f061e1462887bb1dda102423f45ad946621944f945a38fba278208fc4bf023e2ee225fc4c100ad041625f80630209166e31b8a068b07478c02b438d89460e32028c4b529da4ec41a8809100a115fe7d4897e8af74ee492f84808583467c34282c08573095432281110f2a0ae479e45798f56168a2bac4f117462f1c25e8bb28acb0c1c23045578646411a2a2c0310cba15ac32288e50d1a10c48d68f1905be2db20cac5cf032914660fa88548a2717342cd8b7a8a1317a4191931e8a0f182c30391de837f135c0df84d707af0dbc1eb4505831a220a280d355225e0fe4a3544fb8052045e08b856489df093417344db847612021dfc0c72759004e00983be8993004c36a4439802610e225fc0130afd12760098bf68893004c22441d78026075a082c013020908860098220829f004c0a743dd80260f72046c01301190a2e009828a85f7004c17d449780262d8a1b6c01306d904be009812e892b004c414446180262c5a22ec01315dd114e0098ade8407004c101444d80262b62225c01315a504b6009812c883b004c55b43e180262ad21ecc01315510df60098aa686af004c32540b9802602e2094c01302510a8600984968237004c08d429b8026269a149c0131345083e009899e8393004c48641af802626420d3c013131505ce009898882a7004c4c1413380261fe205ec01312e5019e009896e80b3004c4b040238026008a028c01300cd013605e80dc8097012c59c8a0080971a9c2f380ed00ae196c028804d261e41bc02580bb00b227d205dc0131f2a448c1b78223037a1a0c22583f5171501660768057009a16dc2f386a700a24c3c19089ef0d62201c789831100b212f44fb80bb02a60baa02cc0ed00ae01342f386a700a24c3c19089ef0622016405dc1f5137d01662db86b1100e3c4c17395070c22114c4f9405189c227dc27189f5140203b402b804d137e08ec3f688071f561fbc2c580ea809f11740b984fc809b129c4f9404b937e08ec4fe85cd01d501162ed85b08087173c0e440418b6a51d201fc5cb04f90096a1987e88027004c01288730096013c1228e45047620ca012c02500263aac823804d0096013c028929b041e250c3a98315108100960098025212221ea012c025009a012c02780512536004c2ed8ff9007e218c31a87ff10764eac419403f86422102012c013008a00fc01280bb0a01009636280132122004401286c50022144c14d8311008a00c425d95150082010c40c8fcb1f4e24a2021c70700861fb444c40438e0e18dc3559083114101064c08933129e021c45c401380b2004c02080430d4e1bec25d81a7093e0114018804d0096013c028929b10d63f2c40c87070fda20ca021c04100260164022803f00860f8426f86ef10e6015c422885312322132021c0590db2010400986ef0086011401f884509c6180a021c8730b6e015c42c88ef1099010643d80130dd612e40d34025928e26ec0228031135a193c4c99515125e3c3c289897c802701640d782930a0e1bdc37c887310f616dc25d8fcb10321c1c40e87cd0fb2174c00985f1130a009440584bb11322274268837c804b225411a8045008600fc314401389763f2c40c8707002620dc1ab40138ab6156425d8fcb10321c1c8d28045008204cc150861909a252bc1668013160e16dc1be88dd004a22621bec63711e242f44504357922e458c44a42a1926e458c44e41338ab615647e588190e0e46940098b071f9620743ec85d506ae2064383881b06fa04cc46e8899054200921bec63706fa42f444540138026013c46586430b92068c29d42938de212720d7c4ef10d5065636687e7130904ce0258041009e2264122823b1aad016609986f1007e01141ec88450266016402b8663008a216443588a710a6130c1ab8eb680b3016425f805680b304cc331841d008a065402c8ebd1d6e009c34189410a123b1a02cc41d026606bc0ca80450082115c22680590dde257a02cc045007e10740208457089a258c25180591ade16dc75b88f108c2350c0b08e92835f01140208d6f082e06bc00387731d6d06be0ca81af0946) (ReplayFast.packedGroup 6 0x3daa021c4b3019e04b40d884ed0b3a0c2c3208827048e1a7c188926b0cda13d40bc84b1258a00cc0918043062a29bc51489d50ba207d45fa8f6a808712cc02b84ed0976285c50989c1047616e4021864f1422061c0f441b186221904375865b096206c2185c0cf025a12cc27682b724d505e632093f8819f033c188812d0b3a05e493584b105421b0c00c81bb03f6165c6d44179862205e20f6c1ed13fd033e34f812d062219042598179061649ac33084f500ae130c18a8a05098e503431883f1019e0e2c50481ad0a1a2842261c4b300ae190434f831102f20c2c9358661025a13d451c940d145218c41f880cf0716291c0d68a6b098611643e985d489eb16bc2d283af075a507c226852107f218ca237d26b238249a221ecac11542223454d43ff8b9a2f521d8c315138e22344e2412d8bd60ea425886410b963c2c1d8814d025907362be81cc878b19843518645056e21a48e042efa57a27f20f4c30b087a07a41e2406f847616e42e781f50faa06543c6917f23ee4c8c0378563065e1c8419941e98966173c32081e905de07d48fb9323061a275a177c9ef26420c344ec41e9847616e48cf8559032a0ffc17787eb0fce19443cc8ee114122014a668fa9098e07a221ec30b078a08ec2dc86c5062a0c3493589d9233e15641ff91cd100907a6362843d164e2b1c15b81e8887b1d2c14843c5878a01ac95e8a0f0b9e1b343f3880881171904785806b80d608ec2e7808b0c6e28c21e2c9fb0be64cf2035ca63061627340358a0e871f0e3c3078b52871f0b8c097c353167200b459c8a64805b08ec0fa824b0d6e0e3c2e685a90f061e4446882ed0622048c93582690c82172c34f8661087a0e9401686d7025e01641e2443d8cc2107c166868502a6217c19a809127950e3e13483c314d501c635b87650b524d2c038838e86a719041348353209910ee167846e886331449d48804830f197c320869f0ad215547b3843d0862061c21d84f48aab15a42aa92291ecd0c6618c90011de61f92305c6991dc2436c38c46038c1e2cda19ac23b066900ee01d8a348c0315640ca45f98bbe180204bc0970de228e22f9c5cf103a178e3e68f6a8bb74af44e0452387ce1ed21acc31506b102be12a85231dae070405780ce8b6b00fc56645a98b721fea2bfc6eb15c515d6528862714e115861888494889704f401140d18c62097c068844a8aa317447b545438bd23d9228bc4051c9e0cac70b45158a2a1a1c28b40158c8a0052295c145180d09d632282750c6513f62f4926a850f12042fc9476818b031414342b9856e0ae226dc3af00450bf6182814d05f9132e87d8f2c89530b7c07188bc88a7084428b805686a3196c3778f20817302e4370433f901a206c85c407787521a8c25485c91f0e3f9c7e28749078a4c9c03b80d306a20cfc0fd845288131e843d18ee1101a42e21d2c25f28510dbe08e8822823304649bd40458d4201121a5d40914dd0d1634a8a7085f7083c39c410b802e0074336810a81f70ae407d41a9873e06a2044d4e101120832168c6531eda20743e685f28153116432884c11e2e132c3d4858b28fd000600080a8854f0fdc1a24095849a02520d5c6a3035504163228104852b194c72e42918afe0752028c5c900a108de329823683b7076c44d423987ae47f20e1c39f038508de18c82a684131ae414840538d36014a0f9c6a305f5027e318809e80d31a9403440f9826a008a079c00b14c9033607980f907ea03343be41e989822c920f1c65f00521a3a0d9c1e30489003e16b800e83570fc48ff844708a106a62f585b08303164c40a41138b920afa07ec46722c1036e1fc8022801700140088529000a002c06d86f50225036e002800b01b228e4294899913da21f44408a71142e275403981f501b6215206cc5c5073e1d4a005ca2901fa28e400280d908e607540058f9881fb235400240d9893e1294250803317b501ce4f6819313a9002e3dd8811218629c2002c0050c1e001434f89ed01fa14a451c899916b22a3403981f109662d3c9ac8a11107e2cb400593c880e7064c44187630f321db4455880522ee2d52005c5b50f9a136a002c9ed01fa28e40d58b59000a2d6c25285b507ce1a6c54690f7109e0a5440685590ab60e5c5088b2d233e448c580800b167900165ad84a516b216d4489891107ce14a44cc851b0d362a340c990f7109e25ac40688070ab2156c1a4876d142219742f2919f0aa22c040d4800b04e22cf406c836f165a060403981f3000906ae53881ab13da28e40f4812304122b040d98a908413048c25285bb21ee0a544078593072e1d9482e823b16fd07a64f68a3914e227542948999094a064c2dd86b3101a1db489d9177140506ce25293790f7620448d241ab94e206ac4f68a3907ce14a44cc869b094a275487b884f101e20342ac8c51036622ac8a38b208367280c535800b2246291a0d5c2bf0b6627b42948a39133244ec09181ab094a1acc14a880f0b261d944ea8a6f0326220a0d5c84313da14a45f68ac318be20143cc87eb17da210c5f585cd18be3e0456141818d360e5c3ef40fd947206cc9b189ed13aa092c51c81b30b6a0b8c1f385291332064c47587230702327438687630ece15842ad856305a21e643d1876d0e122e6c77682710812101c0d580fd014206044ca88f50e5613f20d5c4b5012e37fa07ec5290356)) (q (ReplayFast.packedGroup 6 0x92ca7f89bf069e4ee44e78fa9138500b64ea8005a5ae00140178b390c060b8c353826f15ba191c46a8353173a00b4785402f800a00bc01e92d7007e00945168315009a3f744108825093e00cc51a404da5da235456d403f8c1e235459a402f800a12cc5178005005e183c503402f805e0c54037808a805f07d42e786cd032a1d7c2ac802e807b00142598a2e800b424425980570c1e4b5c25c86f50dd60094002803f15c600f4029403f8b960094505827d149d00163208f0b0c1e4b5c25c86f50dd6001425086f5007e27a40ee8a12807f130425083e70b9616e413e823b13b215ec502803f0276022a01fc6eb134228447e5881d1032056403840058c823c2c30792d7000a27b450b812f14dd00f6026803c805f14147b3400b91aa1904030802f019e2ce40968269007e0fb434d860f1e1606040058190833b146c0d84191871e27320c0cac116b22f8c12581f50702146c31e855927262c848cf8be90caa1d6c38c87630f021dac82e9313064e01d2096c269007e0fb434d84170c8e4bf43079389083e3c2c09682f503220d1c5ce8b5917d2128431f94cf049606020c8c41704d2107c3239389025a0dd417a83470322180c0168a9e8323105c01284b308b2128431f94cf044e1e943d08fab0bba164c1c9858b102a2bdc5484181a6fe1e82074c5052229033e25c80e9213a4b5c3239389005e105c59c841f025a2bb417a8add068e033a096c9a10cba0dc42aa40cf897203a484e806108b200bc01f883125ae2b442508a8103ea033c91a83ed097a19542e688150f061e943d690230fb61032074d2d7005e03a459c8aea81d34b5c017803f1672002a067d2d7097200bc59c803315e100fe012803f25ae014c59c8ae280a712e4012860f212200cc3758bc715562efc5a3935926460e045e293a9039900fe01e803f009b0b8c3238529004a3c2c80686eb15561bd40978bc6807f191c01292d70afe403201ec647004a12e480688310dd62d1a017c061004a00bc96b803d007e12e44188a0a807f191c20b803f0972403441882f5068e281c1f68651098a128431f90b50f42533a01fc8d50c8e183c785900d159e29cc56485cf294a128440e8181267500f696b802f00c20c5401e83ed007e16240d1403f8c8e40349c484b90ca2131418a86cf10323bc436284170d3e00fc97688d103e2235417a841f087a04b454785eb111d00fe53b88d5007e2b6a01ec025145a018496b80250b12013446a8ae0805f183c01780610ca2131401e8053294a1b3c7e58a11033a0b4a029d2d7103a1f343208a73159a12e47858033159e47c4067403d805e018432884c50d3e0c54367881d10362064410879f0f9a1eac778870b00a60fb42e584b925ae00cc29f821901d200f47e99023271e07c42c68593110a29f4168823f032206a453a419187a20f3c14392b2807b00f42e789e881d327342da8ae8807b0c5432884c50d9e20647788f8b07da164434c881b103a1f340f487f704220bac10c861308ee0e6c1cb812704a2094c0d187ab10421c2c29f803d103e1c243b28c5103222024442829f0dfe1e5c3cd873701d23f04214845b069a47141ad419187360fb401e88cf14fa0a7c37f94b90e361cdc04480e903220e447e04219838a51a453e42118b260b920f4c5071379068e32884c50d9e20647788f8b10361eac3d185dd0b26162c8fb87d080a719040d1804d004a4b5c570404d8ca2131418a86cf103a1f34012880925ae29e2017c0610ca2131434c8025009a00bc12583150c1a1b3c40c8ef125da273438783ed145900be03081e90972013430783ed0066014c2998211005e20743e68219038a3dac02085ef0ffa2a0a10cc0331669084601985cf1669014e4e6808b16a1013632884c50d8a105c01284b308b20f9431f85890b9612e40f484a100a6168485a81710f42533c8a8834704d62f941e48fc526da139402682110d0e39ca0f4c4b90b96009430780330d862a245a08b4302774d64067c1e9142101862598641145e4b5c59c80610276033c0d1c6f52019033e0d185cb019d068e25980250c1e16245a48b3f15162d2c1859359287e2844218881c827700942598bbd00162f3a030cb3925ae12cc51786410b8e235484880cf1e16183c9c48061169e0f0c10c4061896628bc20b80250d3e162459f8a8b16960c2ca1f823b0b72173c3308061103a1f3409d90ad0346231431940cf89662b9c25c860f019d086631f8417096600945d0869d049616245588bd503ea147432a874d17b216e410c430b89662d3c5458acb16964c8457d42f5804a106c337907c843312cc558823b0eca1f3444194990ab215a41ff85f0836319640c3c63d241d00f601e8039085105e6202851706520cb4712412d862a131432887e310323bc440d82f511a208642c989cd23b60f0c54c40cf959629ec13e8ae480c3198403280610aee0b64348842d08e100968358024808707d434e85d104763dac2dc87e90fe23bc43b086130e161fcc173934b072a0e64199825304a23ddc2fe402582f20c34258859d008604b40198025019e2814512803f1385033e2598057025a010c2ce8179061a00942638fa710323bc406789d114264c4c4f440cf808604b42ce8179061a00942598057098e3e9c40e87cd28b63dac4e089bd049613cc1d88123155d009651489d5142e29bc4f685d1004a) (ReplayFast.packedGroup 6 0xc4c5054039865e0cc46b08e7f1af600ec11f823d0476043401c80c108be1164417907e804327fc51a806f142627440f686370129007631880ab0eaa052c79685c90349006e33e82d70db21b7437786a10a0612ec16e80190ce61ce43ce827504f2006c00e816502461d542d980571cfa008418989f7021e50644f940219416033ca0c8a06803b1f2c36f807901220ee41b6809f210d006e12c825b00b10066257801b0aca006c00e86ef05ae0c94343801b0032008400e86ef05ae49ac1bf8056803b1a1c010801b023a1a8c16f82d70cfa19cc00c87770f620b7402f86dd0db2138400e87cb230607cc0a6806680cb07ec9ff818b044619da02fc0dd00ad00fe35180db0025008600d82d70d0e00648b084d30ce647bc25a867d003a460c378856524d60c9425d86a301ee1be427882cd0c5e516c36888210e160cc40108281028e358468287431af5008600c867d0ce6006c16b86a323de03dc34384b522c200743788565064a49ac26991830976008408186f90de213c416b867d0d0e1a14166862f28b61dc401d86d100ca20644109231045242a4383870b035a076c2cc8101066214ec07080b702d2542406440218d0e19cc00d8019096a47bc37c82dd0f96458400ec6a326ca00fc1408275091e059a00cc3a30d46006c16f86730d0a05b40108019003a004c0b7813f016a05f402f83c906ae20f209fc01b02da05bc0bb82df05ba46dc0108019003a1be4285817b0932050c09f837b0e6a0614a56935682ef05b40b7801b05be0b748db82d70aca0c9437886dd03f63f7c398849917f2060c1bd416f8ce6006c01086a30032004c245848325fd05b6257801b02da0a8416f87311fbe02d42ff801b05ba0b5c08e86dd2362215a0b6c50b054105a631b84f882b31a5c8774005800a15d20aac0050689053e0028bee827700148094137800a1f82023c005008d035600280d48267001482d412f800a2d12096c00510f104860028874823b001437d4119800a291208ac005144d043e0028a00820b001452840ff800a28da067c005142903260028a68818f001418740b3800a27aa056c00513a501a60028a6280a300145038a151426281448c8a0880370014028801b061d019603280691d46100c69d4069880e100469f4065876a3ab200dc6a30cfa006c1fe811507e201a200dc13900a21a1c342913b03fa017457980650dde3ebc3d89139064217a427080ad045e08ac37981df1616006c1b88598815b00142344065800a014489d8af30cfa19cc35183bf0d0e1a1416680b30df62fbc3178d0927320194a2d831105e21e747f4859901c212b440e881910421f64383870b045a0cbc1988155015a28d44ee91a5146d02b6028806505e22bcc33e86730d460efc05693990d461e747f484f105c611cc343868502ee1d1439f80c9016e360468b84031afd02de056811723e902ce0fe87a680cb02f4a7e8449060a0eb41d782650045014602880650de212bc05b80b31e4a0a84998805c816712bc05b93270cfa19cc35183bf00ca1bc402886870d0a02cc51783cd25ea4dbc57940b78cfa019435184e10dba12bc33983bf0de21a1c09d848f0f3a019c08e92bb1fbe3c9430d805c80cf085c02b4065800a19f433986a3077e019c5f786fb00ca05a4285932c80cb001403386fb00a21a8c33e80b700be019457980c7091e134c83a879d055a0abc19b40c7a6620df205bc00500ce1bec02880cf0cfa1a1405b850b0a5605040bd813325ea054c29e926b064a10ca05bc0050232019c5f7816f000a019c37d86a30d0e02dc3ce848f22c102de00280670df618c47f380050d0e033c03386a300a21bec31890630cfa1a1433987290396342405b81370922031c22682e10209031e318906304ce49d415340b7a30619f4318868525ea099c1568153055e02dc114405183ca42b4002868700ce079407f86fb17de031c351879d091e19cc33e87290e7a1a14067877907ee0ff4363810f05b6014490a410f95e649ac19292931cfe3a046978403024103fe33986a30cfa031c39480cf01fe122c243879d26de0a1207fc0c70d460794087848f01fd043e34386f1021e02cc02b410fa6de0dba063c0670ce619f4087812d018e04bc26a813b82d204740b640c78d46031c39e412f800a1bec2858168825b043c9964121800a1064165867117062b5c59789031611043e00281e500ce1a8c5f7810f215a1e7424494a10db6113a087c1e50d46120c07fd0ad0f39033e230800500ce2fbc09c8b6480cf03fc2fb85f500ce0b6c37c86ef0d4619cc33e8687171e015c10b81b7090a120c2d8821d0f3a033c1ee810f09da0d84a37410f86c606aa07fc685021d019e37c86ef0d0e1a1407f8067021f177c0874117870a0de2087c4110e81019e57990890bea18840998115021e080c2428066821f0eb41d4848d0922124c087814e81ff1e9c34284110dde1a8c2d7859f01fe04169358e7c819f07fc22640c584aa4474088938081170d0c1fc84da80e3097c91e406f800a29b2030c435022d014e33286f109b21b92026c6f1266900fe0b5816f0242031201ec64f0d0100ce002824e805f00145288a531416225c4fb402d8e224d52012c00514e1002e32f80290209001659c8025000a002c4e34025800a27140028025139200b400284b300ae0f9c25f92d70c1e26f44e0863f0426)))) (q (q (q (ReplayFast.packedGroup 6 0x17244e282b3057e270206dc0770012270ca5b89c901b603bc4e7864f21822712077cc8b00ed036e03b815f139a18d482580db100e174c77089cf29ba3ea44df400980ee002402b91ef1392081425289c481b701dc9088653001a26fa004c6c500120e1c4e44077938e01dc06d89c880ef1b1400484af00ae03bc4de845d138203dc25d864d1c3a01dc09190a7139903de362800900ae03bc4de845d13820c5425783a3138e1dfc7dc812310321c1c4e28169057617240eb89d081df1b140048057138e1dec4e094d31386175c36280db1392002402b8651002227442db89c50c6e4844a7193ed097615844e040dba7e22712006c00d139e193c06d89c901de27044e290b3293e270c02b84670bb603c689a913b028651ca077c5d30c9e0acc4e240db8d8a00248f78056801b198406d8467001a272435182b707e2134468484ab06fa0aa479480c702164c9c74a80ef04be0e9c2a9400d81b600444e885b7037e270c00689c481b71b1402b800913920ba41c389c11086270a004c9d5001226fc40180db137a271448189c1049218e432984a722da0f8c86740db93aa00244df93a71382224444b400989e22754078811d13a23a5400484bb098e13144e189c70752086a004c9c50c6e036c2538009062a193c4e08865139d03c64ea80f728a612ec07840f793aa271c26280f1a06e273c7e588190e0e45cc4e240dd939203c406e855713a103764e280f7138e03c406e8919138613849b740f7a81603c607b945301e103de26f80f1937e039406e89c1138e271425387ae81cb04e4070c65b0bd2443489d832109c2028206ec5e90b05007645e82dd0039036e35d94c4819b1a8c16a82b881974a9405040a58d5e1ac430390b680bb1b742cf805d0c6243ca02ec59f0db21b7432d8739076e054409a803721ea489c04f80a500ba49dc2d540a5a1ea187c0a8922701963b4c052869117f6153411940cb82a2489c87a8f65096e49dc2a6805b014a4ed2009c0131149018e031805b08d6132205bc4a52231007e777880f101a201c3b2876d1e26007c98940b583261e643b688051dda01d413881d907061c52058c4e11796531a050d047007502067c58707071901464ff806f146a290c0f68c8c807709b402b930f097602c405a84af01624c741368057016e481400c8007019600ec08a8a1b14321a5c22c865907ca18dc25394c51ce23ab4660880705321c6201dd31d261e02c405b801904da015c90280cb007602b42a887e91de2408c050403ba40a12ec13680570b6e0204423884b007612043f48707234a277488480510626010c4e240818b6e129ca62880f10221f34384848109fe08d40b88080819727cc4f889f51232043a05bc0b1261e12ec13680b6817f04840968043015902de02b80b5816a045407f8105015a16e411d857a816b035405a8a19143a270ca6288071f563b9c2c5852e816b16dc06a85d10a5e272447789c481634c3c25d89ff00de289451a80b1149e021c4e840b180de09b402b8a35094e481452187af0143014410790ce802b059c0b5801501c9027e318826508c6008a01bc6a1063e09743ff81fd226a44ec06582fd026a04c40dd8023006e05743ce833d079100de89d87ff257a0c7c12e814326de1a8404f803724da1c9a01bd13b257a05240a186a10ffe02640fe936f013e4a44083813101960c7c12e82fd278648a45f881b9027244d42f4829705c61b1482f82451da6028439292b70cf2015c023837f05ee00dc0e8831b022e143a055cf53001e044204fc67d088d026632d86f11f2502567d0913880f71f342c58f6a80930f2c40787d918a2105c7d48a110ab647142a38801265e01243ae81c680f316fc31b820d29c214d403692a706923dda033c6430ae2185a00fc1f50b7e07ac46f4017803e005c07881ee80bf0cec02b4039817e40e49d1402788b2009a010c1f505d9007631883fb25be3cb2009c50305ae0064339867d0d0e1a14009811d09d613a427b8021212a00e402c83250039016639c8257034e4cfa01cc07b07aa114431583f5035e1cec10094aa8043140c009811d003213ac27482d70ce619f434386850a5a10e4935802107aa00e4228862b07560af201ccc97088d008627584f709d210e400ec2d724d60f2c2e282bd073e0f6c1b483650442024491192f504fe0f02009c50305be0b5c00c86730cfa1a1c35086ef0dba1b64066801b0e62056c0a290e905be05f47ef84bb05ae127c1668057002609dc1f180388027056c0ab87051e5a18c412c80b1003a0ce404c8012803b114424e84e6803719f436e86a105ba006433986850036007418386311e8e43a491381c90b3e1ca40a5846509950076377867d05ae1a1434386730032140c36e86d90036007416684bb04fe04bc1f1849f00ae464c01081c500be4a94025805900ce093403c80ff015a046403490230cb2126a03cc24d076627143d789c680cf033c4e0855f0555016602c8313019e281c50486ab08b219643d484250546160202fc02100ce017c02c8079140a0c4c4f84079963e15ec07f4067807608ec14180ac80bf0cbc3c8878f0f9a1c1c2408475022900761f182df05ae033435084bb05ba127c1668057003a00e60108039019e02b408781f504760c4c9bb4039804216dc23a880f100e204c3e68fab0e1600e4221823b00b24c5c23c405993ee) (ReplayFast.packedGroup 6 0xc8c007936e81b3045450c863701b2281204dc115143218dc02a8a29140a026c06cc9f12756270a04dca19022a012402b84a70aae289404d8a230b9a14bc006409ba33e4b2c2ac8a210702270a03bc7ff038211141604055940a0c5408a804900ae2864000917314362454403865124c9012608a804913e201545028077145201ac9f94077809227c402a8a05049a0454378826d29023ccc50d906f0cb2478c25d8a1d0b02286202aca19009227c408a8011144a18dca8188071dc24cf404c8a28809304540088a250b6e012402a8a2928b6219489d847d143200bc31b921102720622035c6371431015618f826c809301242848a28809300445128115140a08544e1403d9dc23c4c7e594db14462194502402f800200bc8f7803d009201544f98317143201dca684055800200bc8f7803d0092129405b8205100e27c47d58ee110ee0c5c02a86531eda28144ed858b29be2a8a024c9f7145a287431b8295139100f6000802f23de012401e89f701ee28b440c86370e0e4fcc3568a0b0b660afa01ec049000200bc01e806b13e62eb403bc011001328d42f9800880d7193c28e86c50d3218dc25283e7016e203c40688070fb21fdc7d58ee1048e3e5c5d6831124d617ac0fe8305024611fc1c980d9057e20b44ff85c917ad012687f8000807b00bc4fe8a33062e194c31b93ed27e6299c06c8a10805f00bc0358001037e0a5c01e8a67009244d489d807705dd01262e7802f00d600040df83cb01360c5431689ce807b0044000402f805e012401e8a2306ee28ca01ec049005e0a5c06e92cb0079037610280ef094a16b204dca11037e2812035c001005e1a6428e864f00d60374503863707ce02dc407880d100e1f643fb8ee1048e3e5c18885eb09ae19b4827907301360d541b2854b035a054c16140dd800244ec95e913500ef050c2339472809300bc02482050a82000450c80dd016e203c4038fab2276048c5518011144a01ec0044049805e01ac2e9864f094a281c00485bf0092286426692110c7242344ee4049805e01ac2528a0702260122035c5d3062a18b4004403d805e0004035803d146201dc078403d80d60c54591803c80d701240358a04807b000407e81bf009200f451940fda096203c62886350b7600bc14b80011432288c03584a5140a149c09381250382467c76b8559121614c41a4817f096a317470680c70c8a095422082d7270100f601780b7100e3b8418a8f97000206fc0048215007903c651081bf14bd037606e80ef840a1294503828f001103765028a19144601de32786d280d700bc00088650022516c23e806b209616ec31a880f24221f342668a25144647c4004406b946242cc5104049800201245078011257a00240358a608093000414b904b0c6a01dc0248011142501de00081bf2096201c770825d00ee0c4423380f11cf101de23e80011f2e3dbc01ec01114cd00be03b802f0cf600f425d800101de037452540ef80ee28b431b802f0cf6000400892cb149e293432793ec81bb2c8c526919f0ada15bc24b80fc80ef47bc000403d800247bc0008a2d0cf618dc0e980dc805f0a5c000802f00ee28b431b803d01bb0044527403d8b9e16dc01e921080ef0aa4000402f800212ec89d92bd028603f2000c6c500ae00bc35280ef008e02944038ee100ee0a5c06e8101020612ec0fe913b226a4af40a1873b00ae04740008a4e82073f2c340410180ae00bc0778047014a201c7d58077098238d43e240dd852e24247e585ad0d024304432847c80ef015c0778047014a201c7708fab005e01dc4848fcb29ba53dc2d6407780ae03bc02380a5100e3b847d5802f0202002408184c101ba3f2ca6e85ad13fa01dc4ff863704f6448a081c7c113ee48645274101814a201c77081011fb603da080c0a5100e3b842608fcb29ba3f6c4fe40f7949a2eb44fb40efa20e00ba052d1730fda2712017c057005e2064778870701ee45cc503831505d2205c516812307e20adc09b889713e500be02b86c50202011c077802f05223ea405288071e26536c5058205140900be362926b104a00ba080c0570d8a04049358315056e03dc3f48103296e2812081c4c71f9628448cf90370ab2066c50941019f2e518c080863722e6129c4038f13020628149f989f1056e276c97689c282070fc426e8ef50472048c50886a9227a27f415b89e6820328cc3b48a1881ef1c1c8b98a0713ba0c5442d40ef81de28b433d8a4d1f3645ca077c4c101020ba440c951881bb02040cb40db82e20cd2048c865148101de2c585d30d923b9c2d6404d8d424b6c37790470b8a03d42fc400d801a271200dc17509fd003600d800d138e00244ea80dd094a18dc0af86b3100e3eac18089c310221c240768057097a3c2200dc00913aa03742528637001a271c23986a10b92196c335864313a216dc00395030f6620344e187a301da015c25e8fd722a2533c0b880d7068e06d410b93cd086e489474a89510036024412286dd02f1003600489d5001a16dc0af866b13a1003600489d5001a013402b400d938a00244ea80dd09461ac440686650d2e18dc1f388ef1386405c27192a5001a26fc03b80bb139d01de87580c3049a2702006c00926de2752004c0770012270ca5b89c901b612fc87f89cf01de2734591800d100503be03b8009138652dc4e480db097e43fc4e785d30c9e)) (q (ReplayFast.packedGroup 6 0x38f42a0835e803b0afc0fe8151041243d40b183b729fa099420a8055003a008a03bc481000100ee072803b01da011a00aced302123f7c00a403b81320c8406184e7006e4a942f4803a80bb18e49d9401d87aa0dac03b400d96ca17a432d86c5004e1b8c374800d093e017401285b70c92010c407823b0f9a1204009c2bf0001003609c865b0dd2004c13686c5004e4af4012806109ce011c0068e81012a012c11d8d691c560a7476990891ca9004e913865b0d4a191439c81c91e8e43a439481730b3e169c03f86e30dd2008c17d833d00260f1c0a391c70039028e0758024813f1284054409d8c8a02ba00bc66d002d01d618384a880df0344145406b8642150a02fc65f0175014628d81868093092403a4027946a01bc04f84a7014a201c789880d10da21c401382e30c6e1a5c02881ed13fe4394277824d03ee07e40248a6721d60f9c1f583e92621012602f80490bd20144030806f013e129c05288071e2627fc01382e303da13bc2c390e50246027400088ef292e293a030d2a500750146024805f00de027c25380a5100e3eaca058323149e4a941f3842b0001012602f806f013e129c052880d0f56009c1718a4300a20f9422c939f0ffe0c8c02489e90496447c5338ed705820d54073842280934dbc3ff86a107420184024405f80de027c25380a5100e3c4c770802709e229bc017834b29b5009e013812300be01ac0708a1280d7284c02f8027024601bc89d91391f5e0c842f48a4f048e12ec2c089ff014219649448a4280bf01bc04f84a70c6e1abc40688070146027c278806b00bd028e38e806f013e129c31b86af100e203402fc7ab014629ba013c05f0e3a01bc04f84a7142611d440688070f56028c537865b064217a49ff8026814701bc31b802f14860f94051405f949e01bc04f84a709e2284c23a88071f56491c56a8a4300be4a2403540bf863a44d475740a39dc219440378fb90c1653747e58311048e27fc2928a66813f015c05186f1013e4cd4521409f813e028c04c8a130de2105c3ff80508147027c037863714de00bc88c8a43100e4fc43288ee11e26293c7bc84ab000204a4a6993990b66284c16981232846538a04fc06f0c6e127c2528a4f23de0e8c52180a30132027ca698a6f0622516c006865127c5028e03784a5149e028c37888348147284c03784a5149e47bc521849f0c6e29bc32882d3001a4f8ca07939b28b5027e09c8448813b138c76f4095a89e025202fc71d00bd026e19590c68127179c76a407783c208ca035c11f14dd019602b8a39094e009202ac263013d011604e844a804b00840124043801a02b2010c02104da1bc404c83230bd23eec067810f008a01bc00380ad18de05c484040218042046402180cf00aa043c126869d0cca011403780650002405c27194b7254a02ec08280ad019203fc811870d0a3a173432b83e70f061e040c687f70f9a18ec7c093af00d1019602a810f0042046402180cf0626011405f806e80ab008408c8043019e015c022806f26de502c19184e3020a00041cb85d100ee032428e80ff27721ee42ca80ac808717a402283212512009e01b803a8043009c08280ad008a01bc090812d095e039406780210c62189402a810f06261c34021818d0002138403282a080ab009c082805701fe116407283a3008a01bc20b80070bd21ffc191804900a900860138105015a039406784af0bd2432ca588123008a01bc0008121025a010c2a883110fd200ec77886ed0042092c059402780ae11cc20b80ff008e1164035810f004e000404980ad0166026c3de8fdd20464f0c067409b808a01bc0138001015a08ec2dc809301660fb43f792470b16163c091939d019e1c349c99023031a18ec3c180690f9a4cdc8c9409387da1a6c022806f015a08ec0ce843b00d2044c067406b808a01bc00385e926de1ffc19180f5009200dc02ac0b3008a01bc056823b0d42033c0638e291da63f7c6d883f30e460b643428069089e464a024c3230cb61a8432282d7074208c43c98454808b0114008804c808b4b6c2718001077a033c0228105002219ac3778069009202cc2ab810f049a1a6c02b80ff0a8a0f9c9dc863b0e9e0322024d2db09c6000402281050022015c07f93b90f6e1db42ab83bd019e092c3358069021e0b3c03a80ac808b0ef4377801100ae03fc051811908b2033c3ff80ad021e1cbc81192db06a203243c084bb0af2000201ec1fb03fe00fa000c00100aa28a2000c1150092015c0228a19298a201c7708001122a00f43344055943201142f680550092015c0498a1b000e116401b806b060e539c50e84e7097a3a62035ca1907ca01ac4e1409380aa024c26f80c28127286450e83e71386015402285ed006e4f0c035c9f1022a012402b804514325314406876d094e01ac4ed86c1059e45dc47c8159031a28849b08a22808b01540248057022a28940498a19094e00bc0528a29100e028c82386ef25b63eac50e8e9509763b9c17983930b8a0112049ca25143628641f2804900ae116404d8a290ca224540358115094e0cfc3d5842106aa1024a6783470a7200c451080931445026e0248055208e1bbc96d8e9509ce0bcc17c406b80d6045202ac1150092015c50c9173101a1eac3d184a70c6e015451486a10136276c32280d9052e0c8c9b780af0976288c06e8a1b22a219541e940dd8d42) (ReplayFast.packedGroup 6 0x45cc40787cd0eca18dc9d5801b03ea3a5401580e900a900ae00285bf00aa08ec0258076804b001431b93ab00360b8c1f1861507ce0f94376944113ee27d427e83112409006e010801b13ba0b8c02b8033018e015400286372756275c3339173101a1e8c40787cd0eca129c0fa85bf04764d2c240808500020c8c9b792a527fe12ec4ef89e128323f5c9dd915080370b8c002802100ae00cc0fa85bf0c723bbc00f824b0776064c9d5880f101a201c40881230f9a3c4c38493130622009402a823b0902000404992a5016212ec023801b005a00ac52592cb006d00ae00285bf03ea0eec777880f0eca08ec9a5806d100e3eac00f802b0326063c0928ee700624a9c1cd88611eed00dea43800480630014777880f100e3eac3e6801f031a3b9c2c593af1f0100b60028a2b145a28c41b983c30caa28ca012c31105c613f4050804b00a90086008802104da0c4437882e3000a08ec3ff80330482014c322878f000e0cbc1668206804307d40028025002208ec10a8a6b004228e404b863722c639149d5880f14061d940df919f1dae4d2c25a80d906ce02140e14021802200042e880050022085401040258022001415885410006008604b82e3000a00cc51c86372756481c2b98a02802700140178096800b00c41718021018e008401880050d46004c01282b705ae02b401683c52382468415a84fb1e7e2c1c3008066805b00140128031062a00b42578036805b00c405681f50026198400280ff0d460c0c1fb82d7056e1914091829305d64cc4038819f0f060634016806918a22c1c2de8510806f001400986610d460c0c1fb803d04aa0b5c15b8021006e010409593310222022c01f81e7058d0106351830307ee00f41fc8255056e0a240b3920d058e01c4111808b010600fa01bc031015a001401280850faa02ba010c031000a1a8c0098661004a008405982b705ae095418180cd222a0b1c1fb8f43031a01c4149803f0622022c06280c9044a088c10f8f970b62020c40e85b3010a1d9413980ac80433a5401b802100620014012806b23de04642c480fe806f00c40098025013203241ac80428063033c00281392276004a002c025000a00440998013013203247e5881f0e1220647788f8b103a1d9462885d3009202b402b8105025a048401880cf062a07d428392ed239e1fcc0598615048e094c128812705ae011c2158001073e11e42c2829f29721c6c3a892a70112082c0c681cf033208d414680ba806300ec15f80ee800b013401285cf0042041400980ad00620c5401b80cf000a219423e913b0d9603fc0918522806302b40188105004a010400085f329a101360188105072e000405680370083004c0128fa9019217cc7cb40378026009418a80cf10ca0afc06485c900d247c49ac855b0fd61f9c05987d71dc21572018c025020a046401080312952000407f803700ae027c1aa839f15ed00de0568025020a04640188011287e529c03d881c806304640828025008e0044030943e8027043c026803700d2146c02080ff0c76014408c83e5004a0c5c3298699007601fc40d87ab0fee004402b8459098a3d6c2128355054a00c4064892d0025014607f8041009a1a9408780510c8a095c01d807f10323e2c05a80570cbe209c0d3810501524ee400040b580820042028c0ff006e01a4026810f016601441f183e7219e0412028c0250ca61a640288042808303fc087803700d2009432983171ede206434c804101661fd4124881b0a36013448783e5020a441c08c4041804a043c32983171ede20743e6803700d2010406480b50ab2261402140b5809a4314352865d0c8a1ca412b86330bca16649b38341037a03e201bc10f004a194c18b80371ede018640e80ad0b9e178a01bc04d021e00dc03080b301a2067c05a804d060e046a03fc025062e47cc3f285d7000202d41d4807f0265018613480612452034203fc021004a0c5c3f28f9702aa001487f80c880c30124012807f0192174c943823501c101360878025062e194c0268f6f103a1f344048042809b009408780cf009a03242e99445008501360128653049a0c5c30687750022018403f865d00ae06b411b901f059a02cc3228691015a511418c85d70976131400083d7023100362f6800c801317b40044027809a009a033c067004d016602c802681df0d74013400b8016009a076c5ed029d03ae2ab802681cf17b40d940e58bda04ea070c549004d03763d38026811b023401340d98bda2fea068c309004d030e7c78026806300c401340c18cd6009a05dc8a3004d00460088026816b1d4c01340af87c2009a054c73b004d026681b8026812b14e4013407fa092009a035c5ed023901862b5802680ab1bbc01340498bbe009a01dc5c5004d00de2e08026803b17b47694015827217b40068a530b6e048c51c84a5152a12d44038fab15aa4de455184bb00020e4c3a482bf26e617240a08147029a03cc8b084530d0e22f2006c5e9278600dc19080c30976039404c803b0d8a009c0128057014201840218649057e012c4068807102217243b68fab0e12006c0068123002a491c23d910f10a228fc4ef86090c2a0fbc05a401593c2292c1678048801b196c19085e90186026400680270bb200dc050801d008608ec0308095079600ec352913929fa187c3188265002a01ac25b8d791c8e35641ea81e10182))) (q (q (ReplayFast.packedGroup 6 0x164c2c5888320ba481c0c693af141d00260028007001e27648d288071dc200244f7933d142e1bc40194009800a001c00789d9234a201c77086390cc2002425a846d10fe119c5038a1714124fc43288f792946282c9f68001097638740379327062217ac77b850101a62e942b381bb0bf6008a004c00f0a12285c3308005000e27648d288071dc200245078643259628447e584bb00864694409870b101e1f344c285590d22458416680da80130014003800f13b2469440787cd008647c42188a10800f003c004800b005a285c00386ed05ae006402b86f110fe4b3a00cc00f0012001c16b802d142e1bb412a865b0d42002c32283a126de0c8c388872d24fe10fc50380ab241a016c504845901ce10ba003c043000a003c0048037141e412c40787cd005a285c005802b0c8a47c450885e1007a15649779367000e015c378887f0a9d001e0078009005a285c01b8a0f00160014825880f0f9a47c450885e126ce4bbc11d85b70c8a1204000851f0712001c2a780190072128c505403d8476412c4078635272216349034039800a002c2db823b001e002401b8a0f2096203c3e68481000200b450b91f11422178440687ab0c6a27bc32292ef0a3e0e241aa8a09059a006432c901914160fb425e8893054610a201bc00f001200b450b800b000a00dc378805700721564021823b2326281c0c68637094e21542c680a28073003c0048039142215a4021800b0476003c00480052326281c0c68637240e163442a4039801e00240058005140e18dc01c4037801e00240168a170cb600140058e950b92281c31b80370ab215a4508803997fa010a01bc6450d1a09fc8c8402d8d8a002c004800f000a00b44f7926b0b364c0a016c00f0012009450486510d8a002c1348005140e18dc3a393f12a064fb4433805714160c4426786a308de027400085010d7e2842005c00f0012002c50b80050026009e0178a088027004c4038ee10022015c00784c51f965374508809913dd004e002801100ae003c8b98a06801700ac00880551d2a009c01d800b00c602340614009805a00141838e95012e004c01b93a70d4a01d407d8009145a28ec31b865127da0c448e087c0801300141838e95006e00b404b8013007202dc5158009287d00e62e788071dc240d499e92bd13e900de008802c806302444fa402d860e4e9c01580471d2100ae01893a7000a00b402b803100564f0c24f8645060e3a54052802f147203b432f83d9100e294c1f3812300b23eac0ea847a806300b402b802b001e00140188037095e282c01c9017000209840218087140d00e6007803100ae127c00280391422178406586dd014a281c40383e71f5610ac02f8000807300c402b849f000a029440787cd00aa17347b58042806f00ac016803100ae127c00780050dda0adc1f18a0b014a201c7d5842b277e0002018c00f000a00bc50b402d805600b40078005002600bc50b87ff00a500b6015830700263a52015c4b5095e00ac24f8269001e001402b802d1412282c04087c3009e0294503880d100e18dc3d18fab22a249143f7839d007100b61838e95278613a4862814b028a1efc34381b68057003c25784b500ae25fc9e18fbc804b00bc0024021800a1a5c5358a4705fe28e2007c00f0085007e01789f48037001400bc6370b85003e00780050042015c171801724d6090440c801f005e006c31b94412756184458889f4803f001451c82c91405005e00780050042015c0fa8025005e220443e8a390c6e45cc407880718a21d947d5801f056e005c52983112772510403e800104a609442f5802b031a220c28c8079046a0384532402b85ae0954322911511660a340f1842d01c601ac046401f801e001401082e3006627b4035801f032606340688a64802f001402b802f147245cc4038fab101a1e8c40787650c6e019415b8a5327720f9c0008017068e102c209845701ae2c1c459853711f9005e16b80170cda0e942f585bf027a011401181ff045e08d442a820b031a021488a88b302921052012c297001e0014010805703ea0b8c00d863722e6129c40687a30f5600941888315148e0f948a894cf08b20d1c01684bb124a253435186b506aa00ac134809d14d619548a684268057003c002802105c600cc4f6806b003e064c015402d800a015c8b9880d0f46129c31b8a47299e0d1c188809b10aa063415a803300e601ac015c09514c90096002802100ae003c00d9173101a1eac3d184a70c6e0a5c0fa85bf288201f4a8386150c22048c0128a4722a211643ed800f0042015c25d92ff129900960108057000a003c00d94410c2216fc2538637042a0ac488184c50132290200dc005147228ac18a84c50485003e012801b005600b44f986ed26de20ac007402d800a07d49d58fd30e1a18d43c1818d14621f349b08a330b9a3daa007c65b0d42095458382d706464dbc06f85590586003c51981ad0a2628aa015c00501d603044f9894b1461009601280050042015c8b988071e263eac40787cd0c6e4eac00d864504d21a840fa82e3005a00ac83880a70cb60c4417382470c660f7c018845913ea504c80b94f6806300148b9880d0f46129c31b840f229a35c2016c02d004a008400d81f5000a015c8b9880d0f46203c3b284a70c6e03ac11d888326960634459808501ae05842098347079100b6002802100ae) (ReplayFast.packedGroup 4 0x1294072825d017e0c4487a913b002a0682001c00b000e0024006801914a603cc0028a3901ca3a544f686390cda00a4321868b0ab215a4001801680334fbc004400b80120034002800b003e0a5c01780232a06201c7708019097625fc18e84948047001c00d401f800e006c002800b00ae173c2db9503006a201c770933d003d002e2e78005000e002c00d801680333f2ca518030802f481c021400b801200140058017062e006431c88670ca2193c01780308033005c18b800b0012001400389d710ca11f400c8866802f002c0038005002e074a005c009000e00940058027004619444ef4027800a16dc31c93ed260640bc3288030801700940058009000a46944038ee1062e0c4425d8027005644ec95e802d02864582016c009062e00148d288071dc20c44013802b257a44ec330825d097612d489782c502861452015c9f5287e27da013c4bb092a0022011c5cf000a16dc003800b2162006631b89dc801715640048007000a0c5c4eb919f005e279c2d1855b0172190c4f24009800a16dc003800f13b218e400480570016285c2e78035004d002e003800f13b2001432d85e9003227bc021805d001648da00cd36f0086002e007800900ae001400389d9234a201c7d5880f0f9a1d9431c85b70476120400084e109c6282c50484a30fde)) (q (ReplayFast.packedGroup 3 0x23a005c00500060024017800f142e00040fe80dc80030024003801b000600140088057001e0354052880d100e1e8c3b68fab001a285c4f68a3914a6002c35293b9012a03443218001068e0634a679177148e280c20e80a8801b0014001801100ae035405288071dc20024003801b001e00bc4bf94dd1f9600340098605020500360188a088017002400380f314a50026001800700aa00cc00180551bb5000e004800d0016000c04b806a800700140038009001a002c4f68639234a20343b68003140645dc0c682491d2a010c039823b14ca39143219361003a008484481e28007000c004800d001628e4002801914a6) (q (ReplayFast.packedGroup 1 0xc00881390d4612bc04780bd0151001600580010012001c00d8003000a004402b800f142e28e40328a4722e620343d194cf068e04e401d829b036a) (ReplayFast.packedGroup 0 0x3001e002c002800100262822000c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28612 : (runProg 6 (evenMask 217) (s28612,get4 s28612 0) p28612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h40 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28612 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R (R Z4964 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2147,(R Z6028 u64 64),Z2147,Z2147⟩,⟨(R Z2909 u104 104),(R Z7565 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4119 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1326,(R Z5087 u86 86),Z1326,Z1326⟩,⟨Z2321,(R Z6538 u30 30),Z2321,Z2321⟩,⟨(R u124 Z3094 124),(R Z7737 u30 30),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4385,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1497,Z5430,Z1497,Z1497⟩,⟨Z2481,(R Z6981 u64 64),Z2481,Z2481⟩,Z3321⟩,⟨⟨Z833,Z4648,Z833,Z833⟩,⟨(R u4 Z1833 4),(R Z5757 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),Z7393,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 Z1169 87),(R (R Z5006 u15 15) u79 79),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2210,(R (R Z6210 u40 40) u104 104),Z2210,Z2210⟩,⟨(R u121 Z2935 121),Z7641,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R Z4160 u86 86),Z334,Z334⟩,⟨Z1349,(R Z5161 u86 86),Z1349,Z1349⟩,⟨Z2349,(R Z6626 u64 64),Z2349,Z2349⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7771,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4526,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u87 Z1594 87),Z5505,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7084,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3378⟩,⟨⟨Z905,Z4689,Z905,Z905⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5789,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2742 117),(R (R Z7438 u40 40) u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4068 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1215 87),(R (R Z5024 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2230,Z6350,Z2230,Z2230⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7675 u40 40) u104 104),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4273 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R Z5189 u86 86),Z1388,Z1388⟩,⟨Z2404,Z6673,Z2404,Z2404⟩,⟨Z3207,(R (R Z7837 u40 40) u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u78 Z680 78),(R Z4572 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1700 65),Z5560,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R (R Z7159 u40 40) u104 104),Z2613,Z2613⟩,Z3445⟩,⟨⟨(R u87 Z961 87),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5828,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u117 Z2780 117),Z7458,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4099 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),(R (R Z5043 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2266 u60 60),Z6450,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7702,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4338,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1441 u96 96),Z5393,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2441,(R (R Z6812 u40 40) u104 104),Z2441,Z2441⟩,Z3258⟩,⟨⟨(R u78 Z697 78),Z4614,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1792,(R Z5716 u106 106),Z1792,Z1792⟩,⟨Z2678,(R Z7248 u30 30),Z2678,Z2678⟩,Z3528⟩,⟨⟨(R u68 Z1006 68),(R (R Z4944 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2029,Z5858,Z2029,Z2029⟩,⟨(R u117 Z2843 117),Z7507,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u30 30),(R (R Z4970 u15 15) u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2154,Z6094,Z2154,Z2154⟩,⟨(R u57 Z2917 57),Z7586,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4130 u86 86),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1331,(R Z5107 u86 86),Z1331,Z1331⟩,⟨Z2326,(R Z6550 u30 30),Z2326,Z2326⟩,⟨(R u124 Z3098 124),(R Z7745 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4397,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1533,(R Z5464 u106 106),Z1533,Z1533⟩,⟨Z2487,Z7005,Z2487,Z2487⟩,Z3337⟩,⟨⟨(R u65 Z851 65),Z4656,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),(R Z5764 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),(R (R Z7417 u40 40) u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3610⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3938,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z1176 87),(R (R Z5011 u15 15) u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2215,Z6226,Z2215,Z2215⟩,⟨(R u121 Z2939 121),(R Z7647 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4170 u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1364,(R Z5170 u86 86),Z1364,Z1364⟩,⟨(R u102 Z2376 102),Z6638,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3175,(R (R Z7784 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4536,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),Z5538,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2560,(R Z7117 u64 64),Z2560,Z2560⟩,Z3412⟩,⟨⟨(R Z915 u86 86),Z4696,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1911 117),Z5798,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),Z7442,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u57 Z1239 57),(R (R Z5029 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,(R (R Z6378 u40 40) u104 104),Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z7682,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4290,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5330 u106 106),Z1392,Z1392⟩,⟨Z2412,Z6694,Z2412,Z2412⟩,⟨Z3231,(R (R (R Z7841 u40 40) u64 64) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z684 78),(R Z4585 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1720,Z5566,Z1720,Z1720⟩,⟨Z2635,Z7194,Z2635,Z2635⟩,Z3471⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5837,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z7474 u40 40) u104 104),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩,Z3775⟩⟩,⟨⟨⟨Z175,(R (R Z4103 u15 15) u79 79),Z175,Z175⟩,⟨Z1288,(R (R Z5049 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u124 Z2276 124),Z6474,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3039 121),(R (R Z7719 u40 40) u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4346,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1470 u30 30),Z5404,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2450 u79 79),(R (R Z6833 u40 40) u104 104),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3263⟩,⟨⟨(R u78 Z701 78),Z4620,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1802,Z5725,Z1802,Z1802⟩,⟨(R u124 Z2694 124),(R Z7253 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3534⟩,⟨⟨(R u68 Z1013 68),(R (R Z4948 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2091 57),Z5865,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7514,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1157 87),(R (R Z4974 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2160,(R (R Z6146 u40 40) u104 104),Z2160,Z2160⟩,⟨(R u57 Z2922 57),Z7615,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),(R Z4145 u86 86),(R u102 (R u78 Z269 78) 102),(R u102 (R u78 Z269 78) 102)⟩,⟨Z1338,(R Z5147 u86 86),Z1338,Z1338⟩,⟨Z2336,(R Z6562 u30 30),Z2336,Z2336⟩,⟨(R u124 Z3102 124),(R (R (R Z7755 u30 30) u40 40) u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4417,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨Z2499,Z7038,Z2499,Z2499⟩,Z3352⟩,⟨⟨Z877,Z4666,Z877,Z877⟩,⟨(R u68 Z1864 68),(R Z5770 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R (R Z7428 u40 40) u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z1180 87),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2220,Z6282,Z2220,Z2220⟩,⟨(R u121 Z2944 121),(R (R Z7654 u40 40) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4184 u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1370,(R Z5177 u86 86),Z1370,Z1370⟩,⟨(R u78 Z2384 78),(R (R Z6658 u40 40) u104 104),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7807 u40 40) u64 64) u104 104),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4550,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5544 u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2582,(R Z7129 u30 30),Z2582,Z2582⟩,Z3418⟩,⟨⟨(R Z940 u23 23),Z4716,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u102 Z1955 102),Z5812,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2752 117),(R Z7448 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4087 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1253 57),(R (R Z5034 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2239,(R Z6400 u64 64),Z2239,Z2239⟩,⟨(R u57 Z3011 57),(R (R (R Z7691 u30 30) u40 40) u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4298,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1406 32),Z5339,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2428,(R Z6710 u64 64),Z2428,Z2428⟩,⟨(R Z3235 u64 64),(R Z7850 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z688 78),Z4589,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u102 Z1750 102),Z5573,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2660,(R Z7205 u30 30),Z2660,Z2660⟩,Z3488⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2001 u40 40),Z5843,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2809 53),(R (R (R Z7478 u40 40) u64 64) u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4107 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1313 u30 30),(R (R Z5056 u15 15) u79 79),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2290 u106 106),(R Z6494 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3084 124),Z7723,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z535,Z4362,Z535,Z535⟩,⟨Z1474,Z5414,Z1474,Z1474⟩,⟨Z2454,Z6852,Z2454,Z2454⟩,(R u124 Z3296 124)⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨Z1813,Z5734,Z1813,Z1813⟩,⟨(R u124 Z2703 124),(R (R (R Z7282 u40 40) u64 64) u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3570⟩,⟨⟨Z1023,(R (R Z4955 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z5958,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2881 u64 64),(R (R Z7530 u30 30) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1163 87),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2194,Z6178,Z2194,Z2194⟩,⟨(R u121 Z2930 121),(R (R Z7637 u40 40) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u87 Z310 87),(R (R Z4152 u86 86) u106 106),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1342,(R (R Z5152 u86 86) u106 106),Z1342,Z1342⟩,⟨Z2345,Z6594,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7760 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4518,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1566,Z5498,Z1566,Z1566⟩,⟨(R Z2506 u104 104),Z7071,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3359⟩,⟨⟨Z888,Z4674,Z888,Z888⟩,⟨(R u53 Z1887 53),(R Z5781 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2738 117),Z7432,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4062 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u32 Z1196 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2224,(R (R Z6326 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u57 Z2953 57),(R (R Z7661 u40 40) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4188 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1377,(R Z5182 u86 86),Z1377,Z1377⟩,⟨(R u102 (R u78 Z2394 78) 102),(R (R Z6666 u40 40) u104 104),(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨Z3203,(R (R (R Z7822 u40 40) u64 64) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z635 78),(R Z4560 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1689 65),Z5555,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R Z7134 u30 30),Z2607,Z2607⟩,Z3425⟩,⟨⟨(R u87 Z948 87),Z4720,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u102 Z1968 102),Z5819,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2757 53),(R (R Z7452 u30 30) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4092 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1270 121),(R (R Z5038 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,(R (R Z6428 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u57 Z3015 57),(R (R Z7696 u30 30) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z450,Z4328,Z450,Z450⟩,⟨(R u124 Z1429 124),(R Z5377 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2433,(R (R Z6773 u40 40) u104 104),Z2433,Z2433⟩,Z3245⟩,⟨⟨(R u78 Z692 78),Z4596,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1787,Z5583,Z1787,Z1787⟩,⟨Z2666,Z7234,Z2666,Z2666⟩,Z3501⟩,⟨⟨(R u4 Z990 4),(R (R Z4938 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2025 u104 104),Z5849,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u117 Z2833 117),Z7490,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4115 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1317,(R Z5080 u86 86),Z1317,Z1317⟩,⟨Z2316,(R (R Z6512 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u124 Z3089 124),(R Z7731 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z544 u79 79),Z4378,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1479,Z5423,Z1479,Z1479⟩,⟨Z2467,Z6910,Z2467,Z2467⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 Z797 78),Z4636,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨(R u124 Z2709 124),Z7339,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3583⟩,⟨⟨(R u53 Z1043 53),(R (R Z4959 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2128 121),(R (R Z6006 u40 40) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2903,Z7557,Z2903,Z2903⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),(R (R Z4965 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2149,Z6046,Z2149,Z2149⟩,⟨(R Z2910 u104 104),Z7567,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z225,(R (R Z4120 u15 15) u79 79),Z225,Z225⟩,⟨Z1328,(R Z5088 u86 86),Z1328,Z1328⟩,⟨Z2322,(R Z6542 u30 30),Z2322,Z2322⟩,⟨(R u124 Z3095 124),(R Z7739 u30 30),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4389,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1498,Z5459,Z1498,Z1498⟩,⟨Z2483,(R (R Z6986 u40 40) u104 104),Z2483,Z2483⟩,Z3323⟩,⟨⟨(R u65 Z840 65),Z4650,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z5759 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2723 53),(R (R Z7405 u40 40) u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3898 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1172 87),(R (R Z5007 u15 15) u79 79),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2211,(R (R Z6212 u40 40) u104 104),Z2211,Z2211⟩,⟨(R u121 Z2936 121),(R Z7642 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4162 u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1353,(R Z5164 u86 86),Z1353,Z1353⟩,⟨Z2351,(R (R Z6630 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7772,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z599,Z4528,Z599,Z599⟩,⟨(R u87 Z1597 87),Z5508,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7087,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3382⟩,⟨⟨(R Z911 u86 86),Z4690,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5792,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2743 117),Z7439,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4078 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1218 87),(R (R Z5025 u15 15) u79 79),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2232,Z6354,Z2232,Z2232⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7676 u40 40) u104 104),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4276 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R Z5192 u86 86),Z1389,Z1389⟩,⟨Z2406,Z6674,Z2406,Z2406⟩,⟨Z3209,(R (R Z7838 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z681 78),(R Z4573 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1703 65),Z5562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2622,(R (R Z7160 u40 40) u104 104),Z2622,Z2622⟩,Z3446⟩,⟨⟨Z967,(R (R (R Z4910 u15 15) u79 79) u86 86),Z967,Z967⟩,⟨(R (R u102 Z1973 102) u104 104),Z5830,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u117 Z2781 117),(R Z7460 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4100 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R (R Z5045 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u60 60),(R Z6454 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3036 121),(R Z7704 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4340,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1447,Z5396,Z1447,Z1447⟩,⟨Z2444,(R (R Z6823 u40 40) u104 104),Z2444,Z2444⟩,Z3259⟩,⟨⟨(R u78 Z698 78),Z4616,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1793,Z5717,Z1793,Z1793⟩,⟨Z2679,(R Z7250 u30 30),Z2679,Z2679⟩,Z3530⟩,⟨⟨(R u68 Z1008 68),(R (R Z4945 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R u117 Z2844 117),Z7508,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u30 30),(R (R Z4971 u15 15) u79 79),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2157,Z6114,Z2157,Z2157⟩,⟨(R u57 Z2918 57),(R (R (R Z7591 u30 30) u40 40) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),(R Z4132 u86 86),(R (R Z253 u14 14) u38 38),(R (R Z253 u14 14) u38 38)⟩,⟨Z1335,(R Z5108 u86 86),Z1335,Z1335⟩,⟨Z2328,(R Z6554 u30 30),Z2328,Z2328⟩,⟨(R u124 Z3099 124),(R Z7749 u30 30),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4398,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1536 78),(R Z5469 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2490,Z7018,Z2490,Z2490⟩,Z3339⟩,⟨⟨Z859,Z4657,Z859,Z859⟩,⟨(R u68 Z1854 68),(R Z5767 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R Z7422 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3942,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z1177 87),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2216,Z6238,Z2216,Z2216⟩,⟨(R u121 Z2940 121),(R Z7648 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4173 u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1366,(R Z5171 u86 86),Z1366,Z1366⟩,⟨(R u78 Z2378 78),(R Z6650 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3179 u64 64),(R (R (R Z7786 u40 40) u64 64) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4540,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1614 32),Z5540,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2576,(R (R Z7122 u40 40) u104 104),Z2576,Z2576⟩,Z3413⟩,⟨⟨(R Z916 u86 86),Z4702,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1913 117),Z5801,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),(R Z7443 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1242 57),(R (R Z5030 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z6386,Z2236,Z2236⟩,⟨(R u121 Z2981 121),(R Z7684 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4292,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z5333,Z1393,Z1393⟩,⟨Z2413,(R Z6698 u64 64),Z2413,Z2413⟩,⟨(R Z3232 u64 64),(R (R (R Z7842 u40 40) u64 64) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4586 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1726,Z5568,Z1726,Z1726⟩,⟨Z2639,(R (R Z7196 u40 40) u104 104),Z2639,Z2639⟩,Z3472⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨(R u117 (R u102 Z2787 102) 117),(R (R Z7475 u40 40) u104 104),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4104 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1291,(R (R Z5050 u15 15) u79 79),Z1291,Z1291⟩,⟨(R u124 Z2278 124),Z6486,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3040 121),(R (R Z7720 u40 40) u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4350,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1471 u30 30),Z5407,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2451 u79 79),Z6837,(R Z2451 u79 79),(R Z2451 u79 79)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u78 Z702 78),Z4622,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1803,Z5731,Z1803,Z1803⟩,⟨(R u124 Z2697 124),(R Z7254 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3563⟩,⟨⟨(R u68 Z1015 68),(R (R Z4950 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2093 57),Z5868,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7515,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1158 87),(R (R Z4975 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2161,(R (R Z6148 u40 40) u104 104),Z2161,Z2161⟩,⟨(R u57 Z2927 57),(R (R Z7620 u40 40) u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z281,(R Z4146 u86 86),Z281,Z281⟩,⟨Z1339,(R (R Z5149 u86 86) u106 106),Z1339,Z1339⟩,⟨Z2339,(R (R Z6566 u30 30) u64 64),Z2339,Z2339⟩,⟨(R u124 Z3103 124),(R (R (R Z7756 u30 30) u40 40) u104 104),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4419,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1554 32),Z5487,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2501 u104 104),Z7042,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3353⟩,⟨⟨Z882,Z4668,Z882,Z882⟩,⟨Z1871,(R Z5775 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z7429,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z1181 87),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2221,Z6286,Z2221,Z2221⟩,⟨(R u121 Z2945 121),Z7655,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4185 u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1373,(R Z5178 u86 86),Z1373,Z1373⟩,⟨(R u102 Z2388 102),(R (R Z6660 u40 40) u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3183 u30 30),(R (R Z7818 u40 40) u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z632 78),Z4552,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5545 u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2583,(R (R (R Z7131 u30 30) u40 40) u104 104),Z2583,Z2583⟩,Z3420⟩,⟨⟨(R Z942 u23 23),Z4717,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u102 Z1957 102),Z5813,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2753,(R Z7449 u30 30),Z2753,Z2753⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4088 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1254 57),(R (R Z5035 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2240,(R Z6410 u30 30),Z2240,Z2240⟩,⟨(R u57 Z3012 57),(R Z7692 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1418 u60 60),Z5368,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2429,Z6734,Z2429,Z2429⟩,Z3237⟩,⟨⟨(R u78 Z689 78),Z4590,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1762 u106 106),Z5576,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,(R Z7214 u64 64),Z2661,Z2661⟩,Z3489⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2018,Z5845,Z2018,Z2018⟩,⟨(R u53 Z2817 53),(R Z7482 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z4108 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R Z1314 u30 30),(R Z5074 u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2295,Z6498,Z2295,Z2295⟩,⟨(R u124 Z3085 124),Z7727,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z540 u79 79),Z4366,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1475,Z5417,Z1475,Z1475⟩,⟨Z2455,(R (R Z6857 u40 40) u104 104),Z2455,Z2455⟩,Z3298⟩,⟨⟨(R u32 Z777 32),Z4630,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1814,Z5736,Z1814,Z1814⟩,⟨Z2704,(R (R Z7301 u40 40) u104 104),Z2704,Z2704⟩,Z3574⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u121 Z2123 121),Z5970,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7545 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1164 87),(R (R Z5003 u15 15) u79 79),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2196,Z6182,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z7638,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4154 u86 86),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1343,(R (R Z5153 u86 86) u106 106),Z1343,Z1343⟩,⟨Z2346,(R (R Z6606 u40 40) u104 104),Z2346,Z2346⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7763 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4520,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5501,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7076 u40 40) u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3372⟩,⟨⟨Z892,Z4677,Z892,Z892⟩,⟨(R u53 Z1888 53),(R Z5782 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2739 117),(R Z7433 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4064 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1197 32),(R (R Z5021 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2225,(R (R Z6328 u40 40) u104 104),Z2225,Z2225⟩,⟨(R u57 Z2954 57),(R (R Z7667 u40 40) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z387,Z4254,Z387,Z387⟩,⟨Z1379,(R Z5185 u86 86),Z1379,Z1379⟩,⟨Z2401,(R (R Z6668 u40 40) u104 104),Z2401,Z2401⟩,⟨Z3204,(R (R Z7833 u40 40) u104 104),Z3204,Z3204⟩⟩,⟨⟨Z645,(R Z4564 u106 106),Z645,Z645⟩,⟨(R u65 Z1692 65),Z5557,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,Z7137,Z2608,Z2608⟩,Z3427⟩,⟨⟨(R u87 Z954 87),Z4732,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u102 Z1969 102),Z5821,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2758 53),(R (R Z7455 u40 40) u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4094 u15 15) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1271 121),(R (R Z5040 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2247,Z6430,Z2247,Z2247⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z7699 u40 40) u104 104),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z456,(R Z4329 u106 106),Z456,Z456⟩,⟨(R u124 Z1430 124),(R Z5378 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2435,(R (R Z6787 u40 40) u104 104),Z2435,Z2435⟩,Z3246⟩,⟨⟨(R u78 Z694 78),Z4598,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1788,Z5586,Z1788,Z1788⟩,⟨Z2667,(R Z7237 u64 64),Z2667,Z2667⟩,Z3505⟩,⟨⟨(R u68 Z999 68),(R (R Z4941 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2026 u104 104),Z5852,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2834 117),(R Z7491 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4116 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1319,(R Z5081 u86 86),Z1319,Z1319⟩,⟨Z2318,Z6526,Z2318,Z2318⟩,⟨(R u124 Z3090 124),(R Z7733 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z545 u79 79),Z4380,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1485,Z5424,Z1485,Z1485⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6940 u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u78 Z799 78),Z4642,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1822 4),Z5746,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2710 124),(R Z7353 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3586⟩,⟨⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4960 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z2131 u106 106),(R (R Z6008 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2906 u104 104),(R Z7560 u64 64),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R (R Z4968 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2150,(R (R Z6078 u40 40) u104 104),Z2150,Z2150⟩,⟨(R Z2911 u104 104),(R (R Z7572 u40 40) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z228,(R Z4125 u86 86),Z228,Z228⟩,⟨Z1329,(R Z5095 u86 86),Z1329,Z1329⟩,⟨Z2323,(R (R (R Z6546 u30 30) u40 40) u104 104),Z2323,Z2323⟩,⟨(R u124 Z3096 124),(R Z7743 u30 30),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z557 4),Z4390,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1499,Z5462,Z1499,Z1499⟩,⟨Z2484,(R Z6992 u30 30),Z2484,Z2484⟩,Z3325⟩,⟨⟨(R u65 Z843 65),Z4651,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R Z5760 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),(R Z7410 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩⟩,⟨⟨⟨Z35,(R Z3902 u86 86),Z35,Z35⟩,⟨(R u87 Z1173 87),(R (R Z5008 u15 15) u79 79),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2212,Z6214,Z2212,Z2212⟩,⟨(R u121 Z2937 121),(R Z7643 u30 30),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4165 u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1355,(R Z5165 u86 86),Z1355,Z1355⟩,⟨Z2354,(R (R Z6632 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7782 u40 40) u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z618,Z4529,Z618,Z618⟩,⟨(R (R Z1602 u79 79) u96 96),Z5534,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7094 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3384⟩,⟨⟨(R Z913 u86 86),Z4692,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5795,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2744 117),Z7440,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4080 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5027 u15 15) u79 79),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2233,Z6358,Z2233,Z2233⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R (R Z7677 u40 40) u64 64) u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4277,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z5326,Z1390,Z1390⟩,⟨Z2407,Z6682,Z2407,Z2407⟩,⟨Z3211,(R (R (R Z7839 u40 40) u64 64) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z682 78),(R Z4576 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1706,Z5564,Z1706,Z1706⟩,⟨Z2623,(R (R (R Z7162 u40 40) u64 64) u104 104),Z2623,Z2623⟩,Z3469⟩,⟨⟨Z970,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z970,Z970⟩,⟨(R (R u102 Z1974 102) u104 104),Z5831,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7462 u40 40) u104 104),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4101 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),(R (R Z5046 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2268 u60 60),Z6462,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 Z3037 121),(R (R Z7706 u40 40) u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4342,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1464,Z5399,Z1464,Z1464⟩,⟨Z2448,(R Z6828 u64 64),Z2448,Z2448⟩,Z3260⟩,⟨⟨(R u78 Z699 78),Z4617,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1796,Z5718,Z1796,Z1796⟩,⟨(R Z2691 u60 60),(R (R (R Z7251 u30 30) u40 40) u104 104),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3531⟩,⟨⟨(R u68 Z1010 68),(R (R Z4946 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2086 57),Z5862,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7511 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1101 u30 30),(R (R Z4972 u15 15) u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2158,Z6122,Z2158,Z2158⟩,⟨(R u57 Z2920 57),(R Z7593 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),(R Z4133 u86 86),(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1336,(R Z5114 u86 86),Z1336,Z1336⟩,⟨Z2330,(R Z6556 u30 30),Z2330,Z2330⟩,⟨(R u124 Z3100 124),(R Z7751 u30 30),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4406,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1545 78),(R Z5472 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2492,(R (R Z7023 u40 40) u104 104),Z2492,Z2492⟩,Z3341⟩,⟨⟨Z864,Z4659,Z864,Z864⟩,⟨(R u68 Z1859 68),(R Z5768 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),Z7423,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3970,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z1178 87),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2217,(R (R Z6270 u40 40) u104 104),Z2217,Z2217⟩,⟨(R u121 Z2942 121),(R Z7650 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4174 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1368,(R Z5173 u86 86),Z1368,Z1368⟩,⟨(R u102 Z2382 102),(R (R Z6654 u40 40) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7787,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4546,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1623 32),Z5541,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2580,Z7123,Z2580,Z2580⟩,Z3415⟩,⟨⟨Z917,Z4704,Z917,Z917⟩,⟨(R u117 Z1914 117),Z5806,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),(R Z7444 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1248 57),(R (R Z5031 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2237,Z6394,Z2237,Z2237⟩,⟨Z2999,(R Z7686 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z427 65),Z4294,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5334,Z1394,Z1394⟩,⟨Z2415,(R Z6700 u64 64),Z2415,Z2415⟩,⟨(R Z3233 u64 64),(R Z7845 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4587 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1734 u38 38),Z5570,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2649,Z7197,Z2649,Z2649⟩,Z3477⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,Z5841,Z1995,Z1995⟩,⟨(R u53 Z2807 53),(R (R Z7476 u40 40) u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4105 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1302,(R (R Z5052 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u124 Z2285 124),(R Z6490 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3041 121),(R (R Z7721 u40 40) u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z517,Z4352,Z517,Z517⟩,⟨(R Z1472 u30 30),Z5411,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2452 u79 79),(R Z6839 u30 30),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3292⟩,⟨⟨(R u78 Z703 78),Z4624,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1805,Z5732,Z1805,Z1805⟩,⟨(R u124 Z2700 124),(R (R Z7279 u40 40) u104 104),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3566⟩,⟨⟨(R u68 Z1016 68),(R (R Z4951 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2095 57),Z5871,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,Z7518,Z2859,Z2859⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1160 87),(R (R Z4977 u15 15) u79 79),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2162,Z6150,Z2162,Z2162⟩,⟨(R u57 Z2928 57),(R (R (R Z7622 u40 40) u64 64) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4148 u86 86),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1340,(R (R Z5150 u86 86) u106 106),Z1340,Z1340⟩,⟨Z2342,(R (R Z6578 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u124 Z3104 124),(R (R (R (R Z7758 u30 30) u40 40) u64 64) u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4513 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1557 32),Z5489,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2502 u104 104),Z7048,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3355⟩,⟨⟨Z885,Z4671,Z885,Z885⟩,⟨(R u53 Z1883 53),(R Z5778 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2736 53),Z7430,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4057 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨Z2222,Z6294,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z7656,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4186 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1374,(R Z5179 u86 86),Z1374,Z1374⟩,⟨(R u102 (R u78 Z2389 78) 102),(R (R Z6662 u40 40) u104 104),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨Z3199,(R (R Z7819 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z633 78),(R Z4553 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5547 u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2585,(R Z7132 u30 30),Z2585,Z2585⟩,Z3422⟩,⟨⟨Z945,Z4718,Z945,Z945⟩,⟨(R u102 Z1959 102),Z5817,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u53 Z2754 53),(R Z7450 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4089 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1265 121),(R (R Z5036 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z6422,Z2241,Z2241⟩,⟨(R u57 Z3013 57),(R Z7693 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z436,Z4310,Z436,Z436⟩,⟨Z1423,Z5372,Z1423,Z1423⟩,⟨Z2430,Z6740,Z2430,Z2430⟩,Z3243⟩,⟨⟨(R u78 Z690 78),Z4592,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1765,Z5580,Z1765,Z1765⟩,⟨Z2663,Z7220,Z2663,Z2663⟩,Z3495⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4920 u15 15) u79 79) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2021,Z5846,Z2021,Z2021⟩,⟨(R u53 Z2818 53),(R Z7485 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4113 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1315,(R Z5077 u86 86),Z1315,Z1315⟩,⟨Z2299,Z6502,Z2299,Z2299⟩,⟨(R u124 Z3086 124),Z7728,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z541 u79 79),Z4367,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1476,Z5420,Z1476,Z1476⟩,⟨Z2458,(R (R Z6872 u40 40) u104 104),Z2458,Z2458⟩,(R u124 Z3301 124)⟩,⟨⟨(R u32 Z778 32),Z4632,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1815,Z5737,Z1815,Z1815⟩,⟨(R u124 Z2706 124),Z7334,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3575⟩,⟨⟨(R u53 Z1032 53),(R (R Z4957 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2125 121),Z5974,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2894,(R Z7551 u64 64),Z2894,Z2894⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1165 87),(R (R Z5004 u15 15) u79 79),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2198,(R Z6194 u30 30),Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7639,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4156 u86 86),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1347,(R (R Z5155 u86 86) u106 106),Z1347,Z1347⟩,⟨Z2347,Z6614,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7765 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4522,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u87 Z1590 87),Z5502,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7077,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3373⟩,⟨⟨Z894,Z4678,Z894,Z894⟩,⟨(R u53 Z1891 53),(R Z5785 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),(R Z7434 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4065 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1200 32),(R (R Z5022 u15 15) u79 79),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2226,Z6342,Z2226,Z2226⟩,⟨(R u57 Z2955 57),Z7669,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5186 u86 86),Z1381,Z1381⟩,⟨Z2402,(R (R (R Z6670 u40 40) u64 64) u104 104),Z2402,Z2402⟩,⟨Z3205,(R (R Z7834 u40 40) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z651 u79 79),(R Z4565 u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),Z5558,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z7140,Z2610,Z2610⟩,Z3430⟩,⟨⟨(R u87 Z956 87),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u102 Z1970 102),Z5822,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2760 53),Z7456,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4096 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1274 121),(R (R Z5041 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2249,Z6436,Z2249,Z2249⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7700,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4332 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1435 124),(R Z5381 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2438,(R Z6792 u64 64),Z2438,Z2438⟩,Z3247⟩,⟨⟨(R u78 Z695 78),Z4604,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1789,(R Z5712 u106 106),Z1789,Z1789⟩,⟨Z2670,(R (R Z7242 u40 40) u104 104),Z2670,Z2670⟩,Z3506⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2027 u104 104),Z5853,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2835 117),(R Z7502 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4117 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1320,(R Z5084 u86 86),Z1320,Z1320⟩,⟨Z2319,(R Z6530 u64 64),Z2319,Z2319⟩,⟨(R u124 Z3091 124),(R (R (R Z7735 u30 30) u40 40) u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4381 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,Z5427,Z1495,Z1495⟩,⟨(R Z2477 u64 64),Z6964,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3317⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4644,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1827 4),Z5748,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2715,(R (R (R Z7387 u40 40) u64 64) u104 104),Z2715,Z2715⟩,Z3589⟩,⟨⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4961 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2138,Z6022,Z2138,Z2138⟩,⟨Z2907,Z7562,Z2907,Z2907⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2151,Z6090,Z2151,Z2151⟩,⟨(R u57 Z2914 57),Z7576,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4126 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1330,(R Z5101 u86 86),Z1330,Z1330⟩,⟨Z2325,(R (R (R Z6548 u30 30) u40 40) u104 104),Z2325,Z2325⟩,⟨(R u124 Z3097 124),(R Z7744 u30 30),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4394,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u78 Z1532 78),Z5463,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2486,(R (R Z7000 u30 30) u64 64),Z2486,Z2486⟩,Z3331⟩,⟨⟨(R u65 Z845 65),Z4655,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),(R Z5763 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z7415,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3934 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z1175 87),(R (R Z5010 u15 15) u79 79),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2213,Z6218,Z2213,Z2213⟩,⟨(R u121 Z2938 121),(R (R (R Z7646 u30 30) u40 40) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4166 u86 86),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1363,(R Z5167 u86 86),Z1363,Z1363⟩,⟨Z2360,Z6634,Z2360,Z2360⟩,⟨Z3158,(R (R Z7783 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨Z619,Z4530,Z619,Z619⟩,⟨(R u32 Z1611 32),Z5535,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7112 u40 40) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3385⟩,⟨⟨Z914,Z4694,Z914,Z914⟩,⟨(R u117 Z1909 117),Z5797,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),Z7441,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1235,(R (R Z5028 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2234,(R Z6362 u30 30),Z2234,Z2234⟩,⟨(R u121 Z2977 121),Z7678,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4281,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,Z5329,Z1391,Z1391⟩,⟨Z2409,(R Z6686 u64 64),Z2409,Z2409⟩,⟨Z3230,(R (R Z7840 u40 40) u104 104),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z683 78),(R Z4584 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1712,Z5565,Z1712,Z1712⟩,⟨Z2634,Z7191,Z2634,Z2634⟩,Z3470⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4912 u15 15) u79 79) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1975 102),Z5834,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u117 Z2784 117),(R (R Z7468 u40 40) u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4102 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1282,(R (R Z5047 u15 15) u79 79),Z1282,Z1282⟩,⟨(R u124 Z2274 124),(R (R Z6470 u40 40) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3038 121),Z7715,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z493,Z4344,Z493,Z493⟩,⟨(R Z1469 u30 30),Z5402,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2449 u79 79),Z6832,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3261⟩,⟨⟨(R u78 Z700 78),Z4618,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1797,Z5724,Z1797,Z1797⟩,⟨(R Z2692 u60 60),(R Z7252 u30 30),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3533⟩,⟨⟨(R u68 Z1012 68),(R (R Z4947 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2089 57),Z5864,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2846 117),(R Z7512 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1102 u30 30),(R (R Z4973 u15 15) u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2159,(R Z6130 u30 30),Z2159,Z2159⟩,⟨(R u57 Z2921 57),(R (R Z7596 u30 30) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),(R Z4134 u86 86),(R u102 (R u78 Z263 78) 102),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1337,(R (R Z5138 u86 86) u106 106),Z1337,Z1337⟩,⟨Z2334,(R Z6558 u30 30),Z2334,Z2334⟩,⟨(R u124 Z3101 124),(R (R (R Z7754 u30 30) u40 40) u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4414,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5476,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2496,(R (R (R Z7026 u40 40) u64 64) u104 104),Z2496,Z2496⟩,Z3351⟩,⟨⟨Z869,Z4660,Z869,Z869⟩,⟨(R u68 Z1860 68),(R Z5769 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2731 53),(R Z7424 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4049 u15 15) u79 79) u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1179 87),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2219,(R (R Z6272 u40 40) u104 104),Z2219,Z2219⟩,⟨(R u121 Z2943 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4182 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1369,(R Z5176 u86 86),Z1369,Z1369⟩,⟨(R u102 (R u78 Z2383 78) 102),(R (R Z6656 u40 40) u104 104),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7793 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4548,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5542 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2581,(R Z7128 u30 30),Z2581,Z2581⟩,Z3417⟩,⟨⟨(R Z938 u23 23),Z4714,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u117 Z1917 117),Z5809,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2751 117),(R (R (R Z7447 u30 30) u40 40) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4086 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1250 57),(R (R Z5032 u15 15) u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2238,(R Z6398 u64 64),Z2238,Z2238⟩,⟨(R u57 Z3010 57),(R Z7688 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4297,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),Z5336,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2418,Z6702,Z2418,Z2418⟩,⟨(R Z3234 u64 64),(R Z7847 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4588 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u102 Z1744 102),Z5571,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2659,(R Z7201 u64 64),Z2659,Z2659⟩,Z3481⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4916 u15 15) u79 79) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1998 u40 40),Z5842,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2808 53),(R (R Z7477 u40 40) u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z4106 u15 15) u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1310 u30 30),(R (R Z5053 u15 15) u79 79),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2287 124),(R Z6492 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3083 124),(R (R (R Z7722 u40 40) u64 64) u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z529,Z4354,Z529,Z529⟩,⟨Z1473,Z5413,Z1473,Z1473⟩,⟨(R Z2453 u79 79),(R (R Z6847 u30 30) u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 Z704 78),Z4626,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1808,Z5733,Z1808,Z1808⟩,⟨(R u124 Z2701 124),(R (R Z7280 u40 40) u104 104),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3568⟩,⟨⟨Z1018,(R (R Z4952 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u57 Z2102 57),(R Z5915 u30 30),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7522 u30 30),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1161 87),(R (R Z4978 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨(R u57 Z2929 57),(R Z7633 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4149 u86 86) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1341,(R (R Z5151 u86 86) u106 106),Z1341,Z1341⟩,⟨Z2344,(R (R Z6580 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7759 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4516 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1560 32),Z5493,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2504 u104 104),Z7066,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3357⟩,⟨⟨Z887,Z4672,Z887,Z887⟩,⟨(R u53 Z1885 53),(R Z5779 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z7431,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4058 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u32 Z1193 32),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2223,(R Z6310 u30 30),Z2223,Z2223⟩,⟨(R u57 Z2952 57),Z7657,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4187 u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,(R Z5181 u86 86),Z1375,Z1375⟩,⟨(R u78 Z2390 78),(R (R Z6664 u40 40) u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3200,(R (R Z7820 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z634 78),(R Z4556 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u1 Z1663 1),(R Z5550 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z7133 u30 30),Z2602,Z2602⟩,Z3424⟩,⟨⟨Z947,Z4719,Z947,Z947⟩,⟨(R u102 Z1967 102),Z5818,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u53 Z2755 53),(R Z7451 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4090 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),(R (R Z5037 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,(R (R Z6426 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u57 Z3014 57),(R Z7695 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z440,Z4326,Z440,Z440⟩,⟨(R u124 Z1424 124),(R Z5373 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2432,(R (R Z6758 u40 40) u104 104),Z2432,Z2432⟩,Z3244⟩,⟨⟨(R u78 Z691 78),Z4594,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1782,Z5582,Z1782,Z1782⟩,⟨Z2665,(R (R Z7232 u40 40) u104 104),Z2665,Z2665⟩,Z3498⟩,⟨⟨(R u4 Z989 4),(R (R Z4937 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2024 u104 104),Z5848,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2820 53),(R Z7487 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4114 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1316,(R (R Z5078 u86 86) u106 106),Z1316,Z1316⟩,⟨Z2304,(R (R Z6510 u40 40) u104 104),Z2304,Z2304⟩,⟨(R u124 Z3088 124),(R Z7729 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z543,Z4368,Z543,Z543⟩,⟨Z1478,Z5422,Z1478,Z1478⟩,⟨Z2461,(R (R (R Z6873 u40 40) u64 64) u104 104),Z2461,Z2461⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4634,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1816,Z5742,Z1816,Z1816⟩,⟨(R u124 Z2707 124),(R (R Z7337 u40 40) u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3581⟩,⟨⟨(R u53 Z1041 53),(R (R Z4958 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2126 121),Z5986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2900,(R (R (R Z7556 u40 40) u64 64) u104 104),Z2900,Z2900⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1166 87),(R (R Z5005 u15 15) u79 79),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7640,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4158 u86 86),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1348,(R (R Z5156 u86 86) u106 106),Z1348,Z1348⟩,⟨Z2348,Z6622,Z2348,Z2348⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7768 u30 30) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4524,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1592,Z5504,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7083,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3375⟩,⟨⟨Z899,Z4686,Z899,Z899⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5788 u106 106),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2741 117),Z7436,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4066 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1202 32),(R (R Z5023 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2228,(R Z6346 u64 64),Z2228,Z2228⟩,⟨(R u57 Z2956 57),(R (R Z7674 u40 40) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4272,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5188 u86 86),Z1384,Z1384⟩,⟨Z2403,(R (R (R Z6672 u40 40) u64 64) u104 104),Z2403,Z2403⟩,⟨Z3206,(R (R Z7835 u40 40) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u78 Z679 78),(R Z4568 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1698 65),Z5559,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z7141,Z2611,Z2611⟩,Z3441⟩,⟨⟨Z958,(R (R (R Z4906 u15 15) u79 79) u86 86),Z958,Z958⟩,⟨(R (R u102 Z1971 102) u104 104),Z5827,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u53 Z2762 53),Z7457,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4098 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1276 121),(R (R Z5042 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,Z6442,Z2253,Z2253⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7701,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4334,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1436 124),Z5392,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2439,(R (R Z6800 u40 40) u104 104),Z2439,Z2439⟩,Z3256⟩,⟨⟨(R u78 Z696 78),Z4608,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1790,(R Z5713 u106 106),Z1790,Z1790⟩,⟨Z2672,(R Z7247 u64 64),Z2672,Z2672⟩,Z3527⟩,⟨⟨(R u68 Z1004 68),(R (R Z4943 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2028 u104 104),Z5856,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7504,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4118 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1325,(R Z5086 u86 86),Z1325,Z1325⟩,⟨Z2320,(R Z6534 u30 30),Z2320,Z2320⟩,⟨(R u124 Z3092 124),(R Z7736 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4384 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1496,Z5429,Z1496,Z1496⟩,⟨(R (R Z2478 u40 40) u64 64),(R (R Z6976 u40 40) u104 104),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3319⟩,⟨⟨(R u1 Z814 1),Z4645,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5749,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),Z7390,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3591⟩,⟨⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4962 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2145,(R Z6026 u64 64),Z2145,Z2145⟩,⟨(R Z2908 u104 104),(R Z7563 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28612 ok28612)
