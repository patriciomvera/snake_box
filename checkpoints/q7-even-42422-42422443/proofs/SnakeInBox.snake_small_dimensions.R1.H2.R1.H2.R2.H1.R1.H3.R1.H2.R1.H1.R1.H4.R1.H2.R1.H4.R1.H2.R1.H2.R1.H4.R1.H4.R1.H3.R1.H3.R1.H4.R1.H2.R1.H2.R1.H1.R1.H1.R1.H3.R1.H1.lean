import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38940 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 8117288049742616723476) (lf 90117)) (node (lf 86441664369572614550798350) (lf 7822194193255813709854) (lf 8191246185913173721150) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 981896874993221686) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 846766896543399972) (lf 8523604047) (lf 8523604047))) (node (node (lf 10403029131) (lf 3490135) (lf 6936723451720333836310) (lf 10403029131)) (node (lf 1368103) (lf 981871587702292510) (lf 1368103) (lf 1368103)) (node (lf 6107537483) (lf 9371873843126332932172) (lf 6107537483) (lf 6107537483)) (node (lf 1892581) (lf 1022439174357893188) (lf 1892581) (lf 1892581))) (node (node (lf 10134659219) (lf 86870478733342) (lf 8117423161029972967450) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 963864885774172204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131406606508239) (lf 1135026961187209306) (lf 131406606508239) (lf 131406606508239)) (node (lf 17114718415) (lf 7231916387398939181068) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550660251) (lf 1135009369739460666) (lf 936838887815708708) (lf 12550660251)) (node (lf 93696104730988573316399126) (lf 126451354222638) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248573974) (lf 137998641856532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1148555359906676926) (lf 7674584203072756809742) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597575) (lf 3408183) (lf 7305703368091958116372) (lf 1597575)) (node (lf 122606218076303) (lf 1134993975837835294) (lf 122606218076303) (lf 122606218076303)) (node (lf 4765294659) (lf 138546787516470) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612367) (lf 1022424878693253158) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 112711552835723) (lf 3506533) (lf 999881586957025302) (lf 112711552835723)) (node (lf 2751782949) (lf 94565516558380) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 9371972922318135263308) (lf 1679437) (lf 1679437)) (node (lf 614443) (lf 6493893502061884063756) (lf 614443) (lf 614443))) (node (node (lf 12147925139) (lf 1135001673023848492) (lf 6494001599448057430048) (lf 12147925139)) (node (lf 26941189365777) (lf 98959670804526) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436465229) (lf 1022399588180606988) (lf 5436465229) (lf 5436465229)) (node (lf 111830139851395718072385586) (lf 8191291194421656813580) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797005) (lf 113258758275150) (lf 846767993437749286) (lf 10805797005)) (node (lf 105016045559979) (lf 8043618184630142189620) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909840411) (lf 1022420479572934678) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 846754799298215950) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3277117) (lf 8191237155624174780436) (lf 1613957)) (node (lf 10805829777) (lf 86868935229470) (lf 10805829777) (lf 10805829777)) (node (lf 117111747289283) (lf 9298086856935755857978) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376005665) (lf 1130525564072607792) (lf 6376005665) (lf 6376005665))) (node (node (lf 711647915559436422) (lf 3441009) (lf 8191291199919214952470) (lf 711647915559436422)) (node (lf 3959808043) (lf 981879282806997036) (lf 3959808043) (lf 3959808043)) (node (lf 121510062301381) (lf 1035941171509903438) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023323630321834) (lf 5682272791614206427148) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517546408279848181766) (lf 139647037456430) (lf 855771894291824672) (lf 84023517546408279848181766)) (node (lf 12550824099) (lf 954865381221548078) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1130524462145044492) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 675618013189423118) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832279693) (lf 1035947769988956250) (lf 999895880608186416) (lf 14832279693)) (node (lf 1423205656064065580) (lf 9298086853637220974644) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 9224362949183415074970) (lf 846761398985261082) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 7674737325460087685134) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760605869320014184452) (lf 3391821) (lf 6125039690877872898070) (lf 79791760605869320014184452)) (node (lf 88253503491431971867082756) (lf 9298077834343338311710) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 981886980865081402) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13134604257418382426180) (lf 891816086956720188) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 9731956877) (lf 3391869) (lf 8191093043734633545754) (lf 9731956877)) (node (lf 90673421238057828838834188) (lf 8043699245025388494892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 1144030862041284692) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 6051252709085342334988) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253527) (lf 139647037456438) (lf 8117450185926272122912) (lf 1253527)) (node (lf 99517816152213) (lf 113257214492718) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 1022420479036063758) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389501021) (lf 7674539167076483022862) (lf 8389501021) (lf 8389501021))) (node (node (lf 52229017165847) (lf 1135033558861054054) (lf 999902477677985848) (lf 52229017165847)) (node (lf 12685058221) (lf 9298185932829023305780) (lf 12685058221) (lf 12685058221)) (node (lf 139103053766861) (lf 137999447162912) (lf 139103053766861) (lf 139103053766861)) (node (lf 3440927) (lf 5903651739295679725588) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 6936714443421567451156) (lf 155659)) (node (lf 88521357615247) (lf 9297933719155262193694) (lf 7674737355146901635140) (lf 88521357615247)) (node (lf 139650796044446) (lf 1144026463994478646) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364451415) (lf 1022425978070679588) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476787339) (lf 3440987) (lf 8191102048734865047574) (lf 11476787339)) (node (lf 56628003266595) (lf 9298185920734395400222) (lf 56628003266595) (lf 56628003266595)) (node (lf 6107521091) (lf 9371900864724097204300) (lf 6107521091) (lf 6107521091)) (node (lf 15436906664) (lf 1022439174492110918) (lf 15436906664) (lf 15436906664))) (node (node (lf 10403111059) (lf 86870344990750) (lf 7674737332057157451802) (lf 10403111059)) (node (lf 26941189349415) (lf 981879284283686956) (lf 26941189349415) (lf 26941189349415)) (node (lf 113813078204559) (lf 9298194966416557129828) (lf 113813078204559) (lf 113813078204559)) (node (lf 7583965233) (lf 8191147079233580695564) (lf 7583965233) (lf 7583965233))) (node (node (lf 12550627467) (lf 112159112429644) (lf 7674701308757696561188) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 1144052852273938478) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430134423) (lf 1022425976996937748) (lf 14430134423) (lf 14430134423)) (node (lf 1024113) (lf 7305658328797149446158) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1335443) (lf 3178809) (lf 846758097833099284) (lf 1335443)) (node (lf 122608365592727) (lf 7527082316872943042590) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 7896125300132025040954) (lf 13624729795) (lf 13624729795)) (node (lf 122609976598687) (lf 1022439172344627238) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7674692293861860409366) (lf 7527046280383705464964)) (node (lf 3825541157) (lf 6862999537914772619308) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140365) (lf 1135019264605814860) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056429) (lf 5534689831825006821388) (lf 2056429) (lf 2056429))) (node (node (lf 14295441557) (lf 9060139054) (lf 7231871362397781671968) (lf 14295441557)) (node (lf 11215841098488869093392) (lf 963869282075574318) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7583965261) (lf 1130491476795719692) (lf 7583965261) (lf 7583965261)) (node (lf 1859795) (lf 5903624714399380570126) (lf 1859795) (lf 1859795))) (node (node (lf 12684845205) (lf 981901276059746388) (lf 8191201136722760400934) (lf 12684845205)) (node (lf 102816351084699) (lf 9371783757939645825076) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 1022424877619511318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 990869989521555470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3547567) (lf 5903651740395191353366) (lf 581639)) (node (lf 1335331) (lf 7600896314765679738910) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 8412670162993851039802) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 761889) (lf 124807723647032) (lf 761889) (lf 761889))) (node (node (lf 927828394254614662) (lf 3359091) (lf 6493974574551758274586) (lf 927828394254614662)) (node (lf 11611234443) (lf 1144008871808253996) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 9372081009808703979598) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584194637) (lf 675616913677795340) (lf 7584194637) (lf 7584194637))) (node (node (lf 963853893275631750) (lf 98964972896308) (lf 999887084515164192) (lf 963853893275631750)) (node (lf 33538661834773) (lf 1135009369000722478) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698602707) (lf 1022399588314824718) (lf 14698602707) (lf 14698602707)) (node (lf 13798732086115580952630) (lf 7305586271203111387150) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 990879889287708812) (lf 1135026961791287386) (lf 8117423173124600873008) (lf 990879889287708812)) (node (lf 16980091067) (lf 954862084565925940) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 1022425977399590938) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 8191291195521168441358) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187973) (lf 3408207) (lf 7010483406417541988374) (lf 1187973)) (node (lf 95119098552483) (lf 8043708244528061857822) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044291) (lf 1026922977138868282) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676901) (lf 1130517868296405052) (lf 15906676901) (lf 15906676901))) (node (node (lf 10805715085) (lf 3506557) (lf 7010555466210603302938) (lf 10805715085)) (node (lf 95119232770189) (lf 9371864818334892130348) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104534031) (lf 1026938370301657174) (lf 52232104534031) (lf 52232104534031)) (node (lf 7584211047) (lf 6936696424625011425292) (lf 7584211047) (lf 7584211047))) (node (node (lf 1269787) (lf 927843786880041018) (lf 8191246169420499304480) (lf 1269787)) (node (lf 99517749035156) (lf 116555749425198) (lf 99517749035156) (lf 99517749035156)) (node (lf 14295916693) (lf 1022431474152505358) (lf 14295916693) (lf 14295916693)) (node (lf 139104127525053) (lf 6125039686479826386958) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 17044242358287) (lf 138547391594608) (lf 990906273405468728) (lf 17044242358287)) (node (lf 34638576148527) (lf 9371981916323250487348) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 1130511269347491872) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 7674539170375017906196) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 8191093040436098662420) (lf 77978150488493595035746308)) (node (lf 122606352326807) (lf 918821190502826014) (lf 8191291226307494019142) (lf 122606352326807)) (node (lf 12685025441) (lf 1144030862041055286) (lf 12685025441) (lf 12685025441)) (node (lf 69825364451359) (lf 1022439172210409508) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 7231916392896497319958) (lf 7453250302387237781643)) (node (lf 88859811120682653817520134) (lf 1134993975838375966) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698520779) (lf 9371909871923351961676) (lf 14698520779) (lf 14698520779)) (node (lf 892971) (lf 1022439175163199568) (lf 892971) (lf 892971))) (node (node (lf 14161240211) (lf 1144001175831429150) (lf 8191345245313766752282) (lf 14161240211)) (node (lf 34637904994319) (lf 1026915280557473836) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491791) (lf 9372081021903331885156) (lf 131406606491791) (lf 131406606491791)) (node (lf 958547) (lf 999876089398886412) (lf 958547) (lf 958547))) (node (node (lf 120407194820755) (lf 1144026463994478597) (lf 8191237164420267802660) (lf 120407194820755)) (node (lf 34638710399003) (lf 981883680853508148) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917328870719638) (lf 1022439171136667668) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227907) (lf 792711603501269006) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3309881) (lf 7305757411287486660628) (lf 1089541)) (node (lf 8191210140627843104918) (lf 810734801861902366) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 918836586081779770) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 1022424879364341808) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 43433863667727) (lf 3391851) (lf 7674701301061115166742) (lf 43433863667727)) (node (lf 1384615) (lf 7896017206044386557996) (lf 1384615) (lf 1384615)) (node (lf 100344827939109294114947084) (lf 9298113889528636407886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056431) (lf 6124985642184786214924) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 117656804573230) (lf 8191102054232423186464) (lf 1237015)) (node (lf 97318323159184) (lf 1144013269854748718) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912791199888) (lf 124803965452300) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389566565) (lf 7305577264003856629774) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832607387) (lf 116557293158484) (lf 7674737338654227218470) (lf 14832607387)) (node (lf 9224218816401005428890) (lf 8043699249423435006004) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610379350171) (lf 1022438071759241238) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 8117414147233648443406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3260741) (lf 6936669408524805292054) (lf 1630343)) (node (lf 12013838499) (lf 8486340030305348829214) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276964839556) (lf 9371900854828492554298) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 843875) (lf 124809334456376) (lf 843875) (lf 843875))) (node (node (lf 3288473615) (lf 3506547) (lf 7231844337501482516506) (lf 3288473615)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 981901274516242516) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 7674521151578461880332) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910037) (lf 116557292929078) (lf 8117414157129253093408) (lf 1677910037)) (node (lf 31339638464533) (lf 981896874993221678) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 1022405085873045518) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 5903651735997144842254) (lf 1007675) (lf 1007675))) (node (node (lf 990895282853150860) (lf 1035953267547095140) (lf 7674737344151785357360) (lf 990895282853150860)) (node (lf 12685107373) (lf 963869283820683316) (lf 12685107373) (lf 12685107373)) (node (lf 68725718605901) (lf 1022438072027676698) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211543) (lf 6051207677487115059220) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3375445) (lf 8117288050842128351254) (lf 1384593)) (node (lf 99517413531813) (lf 8043735266125826129950) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 9371981919621785370682) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130525564877914172) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 3408255) (lf 8191147086930162090010) (lf 14027071633)) (node (lf 130304007577765) (lf 9298086849239174463532) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 9372081014206750490710) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 8117288045344570212364) (lf 8523735143) (lf 8523735143))) (node (node (lf 50029859659787) (lf 963872583899070522) (lf 6936723459416915230756) (lf 50029859659787)) (node (lf 34638441930791) (lf 1135024762163740718) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295802005) (lf 1022439170734014478) (lf 14295802005) (lf 14295802005)) (node (lf 1139548160517701820) (lf 7010483402019495477262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52228882915343) (lf 1144052852273938437) (lf 8117450201319434911804) (lf 52228882915343)) (node (lf 69823216705583) (lf 918836583665713206) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 1130517866417356832) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 6125039689778361270292) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 8117315071340380995604) (lf 1597573)) (node (lf 87421577519247) (lf 981871586225537054) (lf 87421577519247) (lf 87421577519247)) (node (lf 104466222547104) (lf 1144034160575987766) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825364353055) (lf 124805710282790) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 8191147084731138834454) (lf 81000834017446539126980612)) (node (lf 1035920284480454790) (lf 918828887084220460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 9371927886321861476428) (lf 13893197963) (lf 13893197963)) (node (lf 909355) (lf 5460875833932270125068) (lf 909355) (lf 909355))) (node (node (lf 10182981044251920580612) (lf 94567060127788) (lf 6936714450018637217824) (lf 10182981044251920580612)) (node (lf 91277957943850287122169870) (lf 9371981911925203976236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125297806) (lf 1144052852273938544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974899) (lf 8117423153333391573004) (lf 974899) (lf 974899))) (node (node (lf 120409073868947) (lf 954876379760590926) (lf 7010555472807673069606) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 1144013269854765108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1745049) (lf 1130491477466808342) (lf 1745049) (lf 1745049)) (node (lf 3416479) (lf 7305703364793423233038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3473723) (lf 7674701299961603538964) (lf 565253)) (node (lf 1318945) (lf 927828389891850270) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 8043708259921224646714) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376104017) (lf 936845487771353136) (lf 6376104017) (lf 6376104017))) (node (node (lf 81605370723245044590043142) (lf 3539307) (lf 8117450180428713984022) (lf 81605370723245044590043142)) (node (lf 1400875) (lf 9297969755648862617644) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9371909873022863589454) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 7231790286609372577804) (lf 1859755) (lf 1859755))) (node (node (lf 47832447049751) (lf 9060614190) (lf 7674638256163890004000) (lf 47832447049751)) (node (lf 3959873587) (lf 138546787041326) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1022425976460066828) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 5682272792713718054926) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894349) (lf 117656670568534) (lf 846773490995888176) (lf 12684894349)) (node (lf 68723570860085) (lf 9371864822732938641460) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245001371) (lf 1022405086678351898) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 8191210130727875624974) (lf 3211535) (lf 3211535)))) (node (node (node (lf 335889) (lf 3211591) (lf 7674539171474529533974) (lf 335889)) (node (lf 8338730055520019054755) (lf 7600977379558972555294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 963872582355566650) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892579) (lf 855787289937690684) (lf 1892579) (lf 1892579))) (node (node (lf 5435957261) (lf 3449251) (lf 8191075029336124031002) (lf 5435957261)) (node (lf 33538124849165) (lf 9371783753541599313964) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707800064226900869260) (lf 9371972926716181774420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 6493947545257412608012) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410069) (lf 7516635143) (lf 8117423164328507850784) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 1144026463994478638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 1022413881966198798) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056379) (lf 6936669404126758780942) (lf 2056379) (lf 2056379))) (node (node (lf 34636831121435) (lf 1135032459483644004) (lf 8191291214212866113584) (lf 34636831121435)) (node (lf 1548469) (lf 981883682330198068) (lf 1548469) (lf 1548469)) (node (lf 68725718556749) (lf 1022408385615937568) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326231) (lf 6936651393026784149524) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1006739467) (lf 3490133) (lf 6936714444521079078934) (lf 1006739467)) (node (lf 8412490009117514285188) (lf 8043744273325080887326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 7822347340931912024140) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 1022425980218163268) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1543675923) (lf 3539327) (lf 999883785980280858) (lf 1543675923)) (node (lf 130304812884133) (lf 9298113870836938735660) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 9371972930014716657754) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735087) (lf 8191093036038052151308) (lf 8523735087) (lf 8523735087))) (node (node (lf 10404369013426501148690) (lf 102263507779642) (lf 7674638258362913259556) (lf 10404369013426501148690)) (node (lf 65424767508519) (lf 1144034160575987758) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641372183) (lf 1022407285298987028) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 8117288046444081840142) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52231030431767) (lf 774706000413687838) (lf 8191291220809935880252) (lf 52231030431767)) (node (lf 69823216672799) (lf 1135009369000722486) (lf 69823216672799) (lf 69823216672799)) (node (lf 6376087583) (lf 1130525562998865952) (lf 6376087583) (lf 6376087583)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3391789) (lf 8191075026037589147668) (lf 90119)) (node (lf 86441664369572614550765582) (lf 8043555122140730982430) (lf 8117504245614475083838) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 1026932871938015286) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1022420480512458788) (lf 6375989279) (lf 6375989279))) (node (node (lf 11476770955) (lf 3539287) (lf 7305658333195195957270) (lf 11476770955)) (node (lf 30239724216359) (lf 9298140884738121613342) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167996939) (lf 8043735291414593568844) (lf 5167996939) (lf 5167996939)) (node (lf 15504023721) (lf 1130525565414785092) (lf 15504023721) (lf 15504023721))) (node (node (lf 10403094675) (lf 837756401169678366) (lf 8191210137324945391642) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 9298122878036193493036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 1144034160576168026) (lf 122609573945487) (lf 122609573945487)) (node (lf 139654017630414) (lf 7305703363693911605260) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14698143899) (lf 1144016568994218042) (lf 999889283538419748) (lf 14698143899)) (node (lf 31339772813353) (lf 1135033558256893998) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 846758100450377748) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523849841) (lf 6494001589552452780046) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1204363) (lf 3424567) (lf 7674638249566820237332) (lf 1204363)) (node (lf 122608365592731) (lf 1144001175226794014) (lf 122608365592731) (lf 122608365592731)) (node (lf 13356277955) (lf 139646433361974) (lf 13356277955) (lf 13356277955)) (node (lf 122610245034143) (lf 1022431475763118118) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 11611021453) (lf 3359079) (lf 7010609507207108591638) (lf 11611021453)) (node (lf 3288670247) (lf 1135001672419229740) (lf 3288670247) (lf 3288670247)) (node (lf 51132458688581) (lf 1035940071998275660) (lf 51132458688581) (lf 51132458688581)) (node (lf 109412288176133264657432618) (lf 639588116658765836) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14295408787) (lf 1144008872278605868) (lf 747685502832132128) (lf 14295408787)) (node (lf 62125695688749) (lf 837768490630152238) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1130485979237498892) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056419) (lf 8191345237617185357836) (lf 2056419) (lf 2056419))) (node (node (lf 12684894363) (lf 1135020364721520718) (lf 936839987327336486) (lf 12684894363)) (node (lf 103916399648923) (lf 8412553066105004310580) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357961290) (lf 846759201572618262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 855761998687174670) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3162431) (lf 8117504222524730900500) (lf 122887)) (node (lf 1319071) (lf 1134993975837900830) (lf 1319071) (lf 1319071)) (node (lf 125907840311491) (lf 9371873833230728282170) (lf 125907840311491) (lf 125907840311491)) (node (lf 778273) (lf 103360737280056) (lf 778273) (lf 778273))) (node (node (lf 7600770206283894702214) (lf 3457393) (lf 8191345243114743496726) (lf 7600770206283894702214)) (node (lf 3154468875) (lf 1026915279751790636) (lf 3154468875) (lf 3154468875)) (node (lf 130306155323589) (lf 9298194954321929224270) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 5903633720499123699724) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 98965106638900) (lf 882793492458700832) (lf 118208171532435)) (node (lf 12550824083) (lf 981886979388424238) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1022439170599796748) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 6936651389728249266190) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832607381) (lf 1035947770123173978) (lf 7674692308155511570480) (lf 14832607381)) (node (lf 12685107381) (lf 9371873829932193398836) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956382669815962) (lf 1022420479841370138) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 8117459183229922230286) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1187975) (lf 3457357) (lf 6493974572352735019030) (lf 1187975)) (node (lf 88255274378863047984037892) (lf 9371864810638310735902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 9298140900131284402234) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426148) (lf 1022425979681292348) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 10805715087) (lf 3416479) (lf 6494001596149522546714) (lf 10805715087)) (node (lf 97318390292645) (lf 8486421102795223040044) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784583) (lf 9372081013107238862932) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906480301) (lf 6125039685380314759180) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805780629) (lf 918836587491065914) (lf 8191237162221244547104) (lf 10805780629)) (node (lf 103915996881045) (lf 1135020364117164078) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 1022424877082640398) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389500989) (lf 8117261024846317568014) (lf 8389500989) (lf 8389500989))) (node (node (lf 34636831121423) (lf 1135033558995271782) (lf 936853181466918968) (lf 34636831121423)) (node (lf 16980091061) (lf 9371972909123995729972) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 846764697520144416) (lf 14832853197) (lf 14832853197)) (node (lf 3490079) (lf 6493947549655459119124) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286731) (lf 3359023) (lf 7231862348601457147924) (lf 286731)) (node (lf 122606352326811) (lf 9371720695450234617886) (lf 8191246189211708604484) (lf 122606352326811)) (node (lf 12819341489) (lf 113257214492726) (lf 12819341489) (lf 12819341489)) (node (lf 52232909938719) (lf 1022431475628900388) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 13624270987) (lf 3473755) (lf 792716001547780118) (lf 13624270987)) (node (lf 56628540203047) (lf 9371972897029367824414) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521035) (lf 8412679180088710447180) (lf 6107521035) (lf 6107521035)) (node (lf 893027) (lf 1130525565549002822) (lf 893027) (lf 893027))) (node (node (lf 12013723795) (lf 86870479208478) (lf 8191246166121964421146) (lf 12013723795)) (node (lf 26941189349391) (lf 9298140892434703007788) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609439694991) (lf 9371981942711529554020) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510795824) (lf 846753699786588172) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698111115) (lf 112159246647372) (lf 8117423166527531106340) (lf 14698111115)) (node (lf 1405154423445192728) (lf 837768490630168628) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967038151) (lf 1022431474555158548) (lf 14967038151) (lf 14967038151)) (node (lf 211114689265776) (lf 7674593210272011567118) (lf 211114689265776) (lf 211114689265776)))) (node (node (node (lf 1597587) (lf 3211577) (lf 936830091722686484) (lf 1597587)) (node (lf 122608365592719) (lf 7822230222052832739358) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 8043699252721969889338) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 124806381371440) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1171471) (lf 3506535) (lf 8117414151631694954518) (lf 1171471)) (node (lf 3825606697) (lf 7527082324569524437036) (lf 3825606697) (lf 3825606697)) (node (lf 51132458639373) (lf 1144026463994773580) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941707) (lf 5682263784414951669772) (lf 1941707) (lf 1941707))) (node (node (lf 117110136316053) (lf 102263641554990) (lf 7305658338692754096160) (lf 117110136316053)) (node (lf 11216124826914660876304) (lf 981883680853491758) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 7583965257) (lf 1022407284762116108) (lf 7583965257) (lf 7583965257)) (node (lf 1859763) (lf 6493920524759159963662) (lf 1859763) (lf 1859763))) (node (node (lf 14832328853) (lf 1035944471454072916) (lf 7305766428382346068006) (lf 14832328853)) (node (lf 9224227824150620029098) (lf 7600977391653600460852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825607806998102042) (lf 1022425977131155478) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326217) (lf 999877188910514190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3178821) (lf 6051225692985136201750) (lf 1171591)) (node (lf 2617548835) (lf 7822257243650597011486) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 8486457139288823463994) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 663585) (lf 124807857881144) (lf 663585) (lf 663585))) (node (node (lf 1187857) (lf 3391859) (lf 720660606532976666) (lf 1187857)) (node (lf 12550758563) (lf 7527109346167288709164) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 963886876006727764) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194605) (lf 6936651388628737638412) (lf 7584194605) (lf 7584194605))) (node (node (lf 963857191877664902) (lf 1135006071070359604) (lf 7010609512704666730528) (lf 963857191877664902)) (node (lf 33538930286629) (lf 1144016568389681198) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134467) (lf 1130485979371716622) (lf 14430134467) (lf 14430134467)) (node (lf 1024123) (lf 7674521152677973508110) (lf 1024123) (lf 1024123))) (node (node (lf 990895282853200020) (lf 1135026961925505114) (lf 8191210149419573297200) (lf 990895282853200020)) (node (lf 103916399665325) (lf 9298113875234985246772) (lf 103916399665325) (lf 103916399665325)) (node (lf 8389369947) (lf 1130512368456482842) (lf 8389369947) (lf 8389369947)) (node (lf 3293461) (lf 8191345238716696985614) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253509) (lf 3440975) (lf 7231844335302459260950) (lf 1253509)) (node (lf 99517413499043) (lf 927828392173748254) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 9371972912422530613306) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 990895278759051324) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879456909) (lf 3539325) (lf 7231916395095520575514) (lf 11879456909)) (node (lf 103915460059277) (lf 8043708252224643252268) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232104501263) (lf 1035945569556414550) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 7231844329804901122060) (lf 8523751535) (lf 8523751535))) (node (node (lf 32437673615379) (lf 954865384510095418) (lf 8117504229121800667168) (lf 32437673615379)) (node (lf 846776247694688404) (lf 1135023662652096558) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 117112149942421) (lf 1130517865209397262) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105000063196) (lf 6493974567954688507918) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 34636696870935) (lf 138547525812336) (lf 999913472794427448) (lf 34636696870935)) (node (lf 34638576148511) (lf 1135006070466281524) (lf 34638576148511) (lf 34638576148511)) (node (lf 16980353237) (lf 1022425977802244128) (lf 16980353237) (lf 16980353237)) (node (lf 3244321) (lf 8117261028144852451348) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138821) (lf 3506479) (lf 6494001592850987663380) (lf 1138821)) (node (lf 105014166282383) (lf 927828389891784734) (lf 8191345269503022563398) (lf 105014166282383)) (node (lf 104466222547104) (lf 117655261069366) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825364418639) (lf 1130525563267301412) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1155085) (lf 3440993) (lf 7305703369191469744150) (lf 1155085)) (node (lf 127004935774371) (lf 1144001175227334686) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980235) (lf 8412697194487219961932) (lf 13758980235) (lf 13758980235)) (node (lf 909411) (lf 1130525566220091472) (lf 909411) (lf 909411))) (node (node (lf 7748434236364146507923) (lf 810742499852582956) (lf 6125057710773940551712) (lf 7748434236364146507923)) (node (lf 25841409253391) (lf 9298185928430976794668) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 1135033558256975974) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958515) (lf 7674692288364302270476) (lf 958515) (lf 958515))) (node (node (lf 102815008776331) (lf 1144026464464650316) (lf 8117504231320823922724) (lf 102815008776331)) (node (lf 33539064422427) (lf 1026919677798301748) (lf 33539064422427) (lf 33539064422427)) (node (lf 1761493) (lf 1130525562193559572) (lf 1761493) (lf 1761493)) (node (lf 3260675) (lf 6936768483318561112078) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3359035) (lf 7674692292762348781588) (lf 106501)) (node (lf 8191210140627843104910) (lf 9297969747952281223198) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412161093) (lf 9298077849736501100602) (lf 46734412161093) (lf 46734412161093)) (node (lf 1144036915530088606) (lf 1022425978875985968) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 81604190059559036492267526) (lf 3441003) (lf 8117423158830949711894) (lf 81604190059559036492267526)) (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939107644646129676) (lf 8043744299713359953998) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 6493920523659648335884) (lf 1958091) (lf 1958091))) (node (node (lf 30238650343447) (lf 119855827861550) (lf 792721499105919008) (lf 30238650343447)) (node (lf 1466419) (lf 102258474139694) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 846753702403866636) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389566549) (lf 7674512145478718750734) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805747853) (lf 1135023663390621780) (lf 8117504232420335550502) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 8412634130898297126964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 1130524462816133142) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260685) (lf 8191201123528620867598) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598023) (lf 3293509) (lf 7010456384819777716246) (lf 598023)) (node (lf 11476983971) (lf 837756399626174494) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8043744288718243676218) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 138003473989688) (lf 811075) (lf 811075))) (node (node (lf 5435957263) (lf 3539315) (lf 7305631313796454940698) (lf 5435957263)) (node (lf 33538393350181) (lf 8412553061706957799468) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629901) (lf 9298140914424935563348) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 8117243009348296425484) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214797335) (lf 119855827861558) (lf 8191201133424225517600) (lf 2214797335)) (node (lf 64325255864341) (lf 1026932871938015278) (lf 64325255864341) (lf 64325255864341)) (node (lf 8043744303020015894674) (lf 1130491476929937422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2072827) (lf 6051225688587089690638) (lf 2072827) (lf 2072827))) (node (node (lf 1302559) (lf 125353251962980) (lf 8117459201921619902512) (lf 1302559)) (node (lf 139100906021037) (lf 9298122882434240004148) (lf 139100906021037) (lf 139100906021037)) (node (lf 6241820749) (lf 1130524463084568602) (lf 6241820749) (lf 6241820749)) (node (lf 3227927) (lf 6124994653782087483412) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384601) (lf 3391829) (lf 8191075027137100775446) (lf 1384601)) (node (lf 125905692598437) (lf 8412670147600688250910) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575865442438) (lf 1135009369001164858) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 65427854647335) (lf 1022424880303865918) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14027202705) (lf 3441023) (lf 846761396367982618) (lf 14027202705)) (node (lf 103915728511117) (lf 8043735273822407524396) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644899552838074382) (lf 8486529214475047567450) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449927759) (lf 8191075021639542636556) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738740763) (lf 981886982408585274) (lf 792723698129174564) (lf 50031738740763)) (node (lf 34638441930775) (lf 1026940568519524398) (lf 34638441930775) (lf 34638441930775)) (node (lf 990909030104334484) (lf 1130525561790906382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1139548160517701820) (lf 7231844330904412749838) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52231030431771) (lf 1144052852743716988) (lf 8191237177614407335996) (lf 52231030431771)) (node (lf 69823216705567) (lf 954865381221548086) (lf 69823216705567) (lf 69823216705567)) (node (lf 6376087639) (lf 1022438072430329888) (lf 6376087639) (lf 6376087639)) (node (lf 3227941) (lf 6493974571253223391252) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 792714902036152340) (lf 1138823)) (node (lf 105014032031895) (lf 1026907583170330654) (lf 105014032031895) (lf 105014032031895)) (node (lf 12752126112) (lf 125351842578486) (lf 12752126112) (lf 12752126112)) (node (lf 122610245099727) (lf 846767996055027750) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 846759197344727062) (lf 9887797121270329483268)) (node (lf 126455112851590) (lf 954857684640055340) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698504387) (lf 8486529206778466173004) (lf 14698504387) (lf 14698504387)) (node (lf 811083) (lf 5534662810227242549260) (lf 811083) (lf 811083))) (node (node (lf 83418980840614172431630340) (lf 837764097751072812) (lf 7010501426313609642016) (lf 83418980840614172431630340)) (node (lf 91277957943850287122137102) (lf 1135001672419770412) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125265038) (lf 138001326563388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 811091) (lf 8117450174931155845132) (lf 811091) (lf 811091))) (node (node (lf 120409073868939) (lf 981897977524863054) (lf 7674638259462424887334) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 7527109350565335220276) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14363033752) (lf 1022408384944848918) (lf 14363033752) (lf 14363033752)) (node (lf 3514795) (lf 7674638246268285353998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 3506491) (lf 8117423157731438084116) (lf 1155205)) (node (lf 2214846489) (lf 963857187447685150) (lf 2214846489) (lf 2214846489)) (node (lf 97926681115941660810297348) (lf 8412643141396086767674) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778333) (lf 1022438073504071728) (lf 778333) (lf 778333))) (node (node (lf 113809185431691) (lf 3285391) (lf 8191237156723686408214) (lf 113809185431691)) (node (lf 3154485291) (lf 9371756731943835041836) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849541) (lf 981897975981359182) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056395) (lf 7674512144379207122956) (lf 2056395) (lf 2056395))) (node (node (lf 84022336846697872777953286) (lf 138547391594542) (lf 8117360113933724549152) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 139646432886830) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1022431474018287628) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 5903633721598635327502) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832377997) (lf 117656804786262) (lf 882802288551723056) (lf 14832377997)) (node (lf 68723570860077) (lf 7896134304032744914996) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675210) (lf 1130491477735243802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303)))) (node (node (node (lf 598033) (lf 3260743) (lf 8117261029244364079126) (lf 598033)) (node (lf 1351717) (lf 8043699237328807100446) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9298122885732774887482) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 1022421581634715708) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 3187075) (lf 6936714446720102334490) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 7600977387255553949740) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 1035944470044786772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 693631312187310092) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 9060614198) (lf 8191210140623480274976) (lf 3825475609)) (node (lf 93091568025196665124454420) (lf 963883575726948398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879364) (lf 1130500273023090702) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072701) (lf 7010456380421731205134) (lf 2072701) (lf 2072701))) (node (node (lf 52229017165851) (lf 1144039658604183652) (lf 8191345257408394657840) (lf 52229017165851)) (node (lf 16980091061) (lf 9298140896832749518900) (lf 16980091061) (lf 16980091061)) (node (lf 121510733455565) (lf 1022413883174158368) (lf 121510733455565) (lf 121510733455565)) (node (lf 3162395) (lf 7305586274501646270484) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1812045835) (lf 3408215) (lf 7674584207470803320854) (lf 1812045835)) (node (lf 8412526037914533249156) (lf 963857189192777758) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 8412643151291691417676) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1022431477776384068) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 3211649) (lf 7010609509406131847194) (lf 1812111379)) (node (lf 130303739076749) (lf 9371900847131911159852) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945543) (lf 1035947768579670106) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449731119) (lf 6494001588452941152268) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404369013426501148682) (lf 102262098051079) (lf 8117360116132747804708) (lf 10404369013426501148682)) (node (lf 34638307581975) (lf 125351842578478) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 1022408384810631188) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204511707358) (lf 8191075022739054264334) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 52231030431759) (lf 6641602572536254922782) (lf 8191345264005464424508) (lf 52231030431759)) (node (lf 69823216607263) (lf 1144016568389681206) (lf 69823216607263) (lf 69823216607263)) (node (lf 6376054863) (lf 1022408385884373028) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 7231844334202947633172) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3440941) (lf 6493992585651732906004) (lf 155655)) (node (lf 86441664369572064459407374) (lf 8412490003615593103390) (lf 8191291221909447508030) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 112157702848566) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 1022421580024102948) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624254603) (lf 3359067) (lf 7674593214670058078230) (lf 13624254603)) (node (lf 56628003282983) (lf 9371927861033094037534) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107553867) (lf 954875278705459276) (lf 6107553867) (lf 6107553867)) (node (lf 1892521) (lf 1022431477910601798) (lf 1892521) (lf 1892521))) (node (node (lf 12013707411) (lf 927828389891653637) (lf 7674728324857902694426) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 8412697176895033917484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 9372081016405773746266) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210993) (lf 7674638245168773726220) (lf 7584210993) (lf 7584210993))) (node (node (lf 12550627475) (lf 927853682484691020) (lf 7674692301558441803812) (lf 12550627475)) (node (lf 31339772813337) (lf 138546787516462) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038163) (lf 1022420479438716948) (lf 14967038163) (lf 14967038163)) (node (lf 1040509) (lf 747675607227482126) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1335435) (lf 3473719) (lf 8117360107336654782484) (lf 1335435)) (node (lf 105014031999119) (lf 810734797969588254) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624713411) (lf 1144052852273938486) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 1022438072832983078) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 13758505101) (lf 3408231) (lf 7231970436092025864214) (lf 13758505101)) (node (lf 3825541159) (lf 1144008871808188460) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 9298194953222417596492) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958125) (lf 7674485122781442850828) (lf 1958125) (lf 1958125))) (node (node (lf 117110136283283) (lf 1144008872412823596) (lf 6936723457217891975200) (lf 117110136283283)) (node (lf 62125695688745) (lf 918833285130780718) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465225) (lf 1022401787203895308) (lf 5436465225) (lf 5436465225)) (node (lf 2056403) (lf 5534689832924518449166) (lf 2056403) (lf 2056403))) (node (node (lf 14832378011) (lf 1135020364855738446) (lf 990883183661088806) (lf 14832378011)) (node (lf 105015911276699) (lf 837768494254080052) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357961242) (lf 1130506870629826582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 891790796243009550) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3309887) (lf 8191291198819703324692) (lf 188423)) (node (lf 1319065) (lf 1144001175226859550) (lf 1319065) (lf 1319065)) (node (lf 125908377182403) (lf 7896161328929044070458) (lf 125908377182403) (lf 125908377182403)) (node (lf 761937) (lf 124807186710584) (lf 761937) (lf 761937))) (node (node (lf 927820697673220230) (lf 3482023) (lf 6051252716781923729434) (lf 927820697673220230)) (node (lf 11611234467) (lf 94565516623916) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1135020364117442638) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194661) (lf 6051207673089068548108) (lf 7584194661) (lf 7584194661))) (node (node (lf 711652314142883974) (lf 927840488345157684) (lf 936836688792453152) (lf 711652314142883974)) (node (lf 837768498751226002) (lf 1026922976333217838) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7010438366023221690382) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832607373) (lf 119855693824090) (lf 8117414165925346115632) (lf 14832607373)) (node (lf 12685107373) (lf 8043735278220454035508) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 1022424877887946778) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 8191246159524894654478) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253511) (lf 3490125) (lf 720658407509721110) (lf 1253511)) (node (lf 88255274414891845003001860) (lf 7822347315643144585246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 9371927876426256826426) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076771388835266596) (lf 936852083230507068) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11879456911) (lf 3441021) (lf 792718200571035674) (lf 11879456911)) (node (lf 97318390292621) (lf 918828889500385324) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 981902374027870294) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135037413527748780) (lf 6493974566855176880140) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1253525) (lf 918836587625283642) (lf 7674737335355692335136) (lf 1253525)) (node (lf 103366241173668) (lf 1144027563506122798) (lf 103366241173668) (lf 103366241173668)) (node (lf 14832804051) (lf 1022425976594284558) (lf 14832804051) (lf 14832804051)) (node (lf 8389369917) (lf 8191048001141289992206) (lf 8389369917) (lf 8389369917))) (node (node (lf 52229017165839) (lf 1144040758115811430) (lf 990896377800671288) (lf 52229017165839)) (node (lf 16980091053) (lf 1035926877858742324) (lf 16980091053) (lf 16980091053)) (node (lf 16980353243) (lf 1022420480244023328) (lf 16980353243) (lf 16980353243)) (node (lf 3522847) (lf 6936669407425293664276) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548875) (lf 3408175) (lf 7674584206371291693076) (lf 548875)) (node (lf 88521357582479) (lf 810734797835321374) (lf 8191291225207982391364) (lf 88521357582479)) (node (lf 12819341473) (lf 1135020364117164086) (lf 12819341473) (lf 12819341473)) (node (lf 69825364451407) (lf 1130517866685792292) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11476885643) (lf 3490139) (lf 6936768487716607623190) (lf 11476885643)) (node (lf 88858040197222780681601030) (lf 1035914783230836766) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 963882477960216652) (lf 13893214411) (lf 13893214411)) (node (lf 1007725) (lf 1022438075651555408) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 1134993976442454046) (lf 8117504225823265783834) (lf 14161207443)) (node (lf 34637904994343) (lf 9371927868729675431980) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 1135032458745348196) (lf 122609439662223) (lf 122609439662223)) (node (lf 974965) (lf 936825693676175372) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 1135019265209892940) (lf 8191210142822503530532) (lf 14698373275)) (node (lf 1405154423310975000) (lf 918833285130797108) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 14967038103) (lf 1130517865612050452) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 8117315068041846112270) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3227961) (lf 990873288056438804) (lf 1597603)) (node (lf 7010483411371519295630) (lf 8043591150937750011934) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14161633475) (lf 8412634134196832010298) (lf 14161633475) (lf 14161633475)) (node (lf 140202699514015) (lf 846773493613166640) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 25840603766799) (lf 3539303) (lf 8191201127926667378710) (lf 25840603766799)) (node (lf 11342766245) (lf 7600869300864496861228) (lf 11342766245) (lf 11342766245)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941675) (lf 5903624713299868942348) (lf 1941675) (lf 1941675))) (node (node (lf 14295670933) (lf 113258757996590) (lf 7674593220167616217120) (lf 14295670933)) (node (lf 11879686313) (lf 98963563118638) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 1022408384273760268) (lf 114912858316945) (lf 114912858316945)) (node (lf 1728691) (lf 6936642382528994508814) (lf 1728691) (lf 1728691))) (node (node (lf 12684845197) (lf 1035944471588290644) (lf 7674701309857208188966) (lf 12684845197)) (node (lf 9224227824150620029082) (lf 7822338320538517733428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350227) (lf 1022431474689376278) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178765) (lf 7305757407988951777294) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3195205) (lf 6493947550754970746902) (lf 1237127)) (node (lf 11208532131) (lf 8043618172535514284062) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 954865383100809274) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1585318752055590944) (lf 124808529051704) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 1140973581) (lf 3424627) (lf 6936696432321592819738) (lf 1140973581)) (node (lf 12550758539) (lf 7600896322462261133356) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629957) (lf 9298122900026426048596) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501029) (lf 7231799293808627335180) (lf 8389501029) (lf 8389501029))) (node (node (lf 963857191810515078) (lf 102263641554998) (lf 7231970441589584003104) (lf 963857191810515078)) (node (lf 33538930286613) (lf 927853678659469358) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134419) (lf 1022401787338113038) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 8117243010447808053262) (lf 1040507) (lf 1040507))) (node (node (lf 990895282853200012) (lf 1144034161046044762) (lf 7674728336952530599984) (lf 990895282853200012)) (node (lf 12685107381) (lf 9371900851529957670964) (lf 12685107381) (lf 12685107381)) (node (lf 51133398294605) (lf 1022431474957811738) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326229) (lf 5682272796012252938260) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384581) (lf 3457359) (lf 7305631311597431685142) (lf 1384581)) (node (lf 125905692565667) (lf 9298086841542593069086) (lf 125905692565667) (lf 125905692565667)) (node (lf 963883583311200390) (lf 1035930176393625658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307497435301) (lf 1022438074309378108) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026940557) (lf 3359103) (lf 7674638252865355120666) (lf 14026940557)) (node (lf 103915728511141) (lf 8412643133699505373228) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 1135024762163953750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 7305631306099873546252) (lf 7584211023) (lf 7584211023))) (node (node (lf 50029859659795) (lf 954865384644313146) (lf 8191291205416773091360) (lf 50029859659795)) (node (lf 103366241058964) (lf 1144030862041055278) (lf 103366241058964) (lf 103366241058964)) (node (lf 14832804037) (lf 1022438071222370318) (lf 14832804037) (lf 14832804037)) (node (lf 139105000063164) (lf 720654009463209998) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 52228882915351) (lf 139646903238768) (lf 999920069864292408) (lf 52228882915351)) (node (lf 69823216705591) (lf 1144013269855240244) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 1130512368859136032) (lf 16980353229) (lf 16980353229)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 6936723450620822208532) (lf 1204357)) (node (lf 122606352326799) (lf 954849988058660894) (lf 8191345275000580702288) (lf 122606352326799)) (node (lf 12752224432) (lf 119854284357686) (lf 12752224432) (lf 12752224432)) (node (lf 52232641437727) (lf 1022413883576811558) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 7674638250666331865110) (lf 9887652990688889487364)) (node (lf 92370185240710) (lf 9372080983420424912926) (lf 92370185240710) (lf 92370185240710)) (node (lf 13893198019) (lf 981896876469731404) (lf 13893198019) (lf 13893198019)) (node (lf 1007727) (lf 1022439175968505948) (lf 1007727) (lf 1007727))) (node (node (lf 1220629) (lf 810742494416699399) (lf 6493992592248802672672) (lf 1220629)) (node (lf 34637770711055) (lf 9371972904725949218860) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 1144040757645934694) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 974947) (lf 8191201122429109239820) (lf 974947) (lf 974947))) (node (node (lf 120407194820747) (lf 1144026463994478599) (lf 8191345250811324891172) (lf 120407194820747)) (node (lf 94905178124558541550665770) (lf 98963563135028) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430150809) (lf 1022401787874983958) (lf 14430150809) (lf 14430150809)) (node (lf 3293443) (lf 7010555459613533536270) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3391803) (lf 8117414150532183326740) (lf 172037)) (node (lf 8191210140627843072142) (lf 9371756724247253647390) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 55531042086981) (lf 9371864826031473524794) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144036915530023070) (lf 936845486160740400) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 81605370651179753903570950) (lf 3457387) (lf 8191210135125922136086) (lf 81605370651179753903570950)) (node (lf 1384613) (lf 8486313016404165951532) (lf 1384613) (lf 1384613)) (node (lf 114912724082885) (lf 963883577471844430) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958059) (lf 666609714423037964) (lf 1958059) (lf 1958059))) (node (node (lf 47830836387863) (lf 126452897726510) (lf 7231916398394055458848) (lf 47830836387863)) (node (lf 3691421747) (lf 112155286749230) (lf 3691421747) (lf 3691421747)) (node (lf 14027440272) (lf 1022420478901846028) (lf 14027440272) (lf 14027440272)) (node (lf 8389566517) (lf 8117234003248553295886) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684894357) (lf 1144030862511161428) (lf 8191291208715307974694) (lf 12684894357)) (node (lf 1548349) (lf 918833287546896436) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 999881587292880918) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7674701296663068655630) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598021) (lf 3342661) (lf 7231817313704694988822) (lf 598021)) (node (lf 12013854883) (lf 9297996769550045495326) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 8412679170193105797178) (lf 47834058006599) (lf 47834058006599)) (node (lf 811043) (lf 124809468690488) (lf 811043) (lf 811043))) (node (node (lf 2214731789) (lf 3252619) (lf 7674566195271317061658) (lf 2214731789)) (node (lf 26941055082509) (lf 837764096207568940) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 9371927890719907987540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 8191029985643268849676) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825410071) (lf 7516635141) (lf 7305766425083811184672) (lf 3825410071)) (node (lf 33538661720085) (lf 112157702848558) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 1022407284896333838) (lf 1744981) (lf 1744981)) (node (lf 2089211) (lf 6493947546356924235790) (lf 2089211) (lf 2089211))) (node (node (lf 18144022454295) (lf 125353386180708) (lf 8191246178216592326704) (lf 18144022454295)) (node (lf 16980091067) (lf 8412697181293080428596) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 1130525562596212762) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 6493929535256949604372) (lf 3277079) (lf 3277079)))) (node (node (node (lf 756688309946728580) (lf 3424597) (lf 6493992586751244533782) (lf 756688309946728580)) (node (lf 125906229502117) (lf 954849989938020382) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 1144016568390123578) (lf 4899528773) (lf 4899528773)) (node (lf 13208400242012121219142) (lf 1022425979815510078) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7674638256168252850316) (lf 3473791) (lf 936833390257569818) (lf 7674638256168252850316)) (node (lf 130304007577741) (lf 8486457131592242069548) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300615) (lf 1026940569324912730) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 7674584201973245181964) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738707987) (lf 1035930177937129530) (lf 6936768495413189017636) (lf 50031738707987)) (node (lf 65425170178103) (lf 119854284357678) (lf 65425170178103) (lf 65425170178103)) (node (lf 1761367) (lf 1022405086275698708) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 7305631307199385174030) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 1144052852273938439) (lf 8117459208518689669180) (lf 34636696838159)) (node (lf 34638307647519) (lf 1026922976333217846) (lf 34638307647519) (lf 34638307647519)) (node (lf 6376087631) (lf 1130524463487221792) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 720657307998093332) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 6936768486617095995412) (lf 1204359)) (node (lf 122606218076311) (lf 1035914782559289374) (lf 122606218076311) (lf 122606218076311)) (node (lf 12617908384) (lf 1144039658134208566) (lf 12617908384) (lf 12617908384)) (node (lf 140202699612375) (lf 1022420480646676518) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11610988683) (lf 3424613) (lf 936831191234314262) (lf 11610988683)) (node (lf 126455045701766) (lf 981879282806931500) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698504331) (lf 1026932872743518284) (lf 14698504331) (lf 14698504331)) (node (lf 811051) (lf 5682236762817187397644) (lf 811051) (lf 811051))) (node (node (lf 10182981059645083369476) (lf 1035922481355735084) (lf 7674584212968361459744) (lf 10182981059645083369476)) (node (lf 91277957943849737030778894) (lf 1144008871808729132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092016033906830) (lf 1022395190134030348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811059) (lf 8117459182130410602508) (lf 811059) (lf 811059))) (node (node (lf 8043618172539877081226) (lf 1035941173053407310) (lf 8117360117232259432486) (lf 8043618172539877081226)) (node (lf 94905178124557991190806554) (lf 7600896326860307644468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 1022413882503069718) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 8117360104038119899150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3522875) (lf 8191210134026410508308) (lf 1220741)) (node (lf 1297054836638023696) (lf 981871586225602590) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 97926681115943859833552900) (lf 8486430117691059191866) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6376103969) (lf 1130524464560963632) (lf 6376103969) (lf 6376103969))) (node (node (lf 113810124972175) (lf 3375473) (lf 7674737329858134196246) (lf 113810124972175)) (node (lf 3959791659) (lf 837764092583657516) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 9298140911126400680014) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056363) (lf 8117234002149041668108) (lf 2056363) (lf 2056363))) (node (node (lf 84023517438318590189256710) (lf 138547525812270) (lf 8191147090228696973344) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 918836583665713198) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1130517865075179532) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 6124994650483552600078) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832607393) (lf 1135024762768031830) (lf 936845484885475376) (lf 14832607393)) (node (lf 68723570810925) (lf 8043708256622689763380) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 1022413882771505178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 7674728318260832927758) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3342663) (lf 8191048005539336503318) (lf 598041)) (node (lf 55528894275619) (lf 8412634118803669221406) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 8412697184591615311930) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 882808887701962812) (lf 1859747) (lf 1859747))) (node (node (lf 5436088337) (lf 3219847) (lf 7674584209669826576410) (lf 5436088337)) (node (lf 90673421184014633310388236) (lf 7822338316140471222316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 9298194957620464107604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 7674539165976971395084) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 138547391594550) (lf 7305793446681575456800) (lf 10268893333)) (node (lf 103915996995749) (lf 981897974504865838) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544200348022960848916) (lf 124804099670030) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566557) (lf 7231817309306648477710) (lf 8389566557) (lf 8389566557))) (node (node (lf 18144022421519) (lf 126452763590758) (lf 891816085010481208) (lf 18144022421519)) (node (lf 1548461) (lf 9371927873127721943092) (lf 1548461) (lf 1548461)) (node (lf 139103053766869) (lf 1130500274231050272) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244315) (lf 7674521155976508391444) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1812062219) (lf 3424599) (lf 6494001593950499291158) (lf 1812062219)) (node (lf 8412526040113556504708) (lf 9371909846634584522782) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 927853680941187148) (lf 5302231115) (lf 5302231115)) (node (lf 15503777959) (lf 1022438074846249028) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570207763) (lf 138547391594503) (lf 7674692296060883664922) (lf 5570207763)) (node (lf 6936768500368374268044) (lf 8043744281021662281772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 9298194960918998990938) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 8191102043237306908684) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671579283) (lf 102263641997370) (lf 8191147092427720228900) (lf 10671579283)) (node (lf 93696104730989123407855654) (lf 1135032458745249838) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 1022413882368851988) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204511707326) (lf 6493992582353198022670) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 86440483642843358226989070) (lf 6862963501421172195358) (lf 8117450202418946539582) (lf 86440483642843358226989070)) (node (lf 11732696719070832541726) (lf 927853678659469366) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 8523604055) (lf 1022413883442593828) (lf 8523604055) (lf 8523604055)) (node (lf 3227943) (lf 7305631310497920057364) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548871) (lf 3457325) (lf 738671706507608084) (lf 548871)) (node (lf 88521357615255) (lf 774706004842872862) (lf 8191345265104976052286) (lf 88521357615255)) (node (lf 140200551866527) (lf 1135019264605519926) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938767) (lf 1022424878559035428) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10403045515) (lf 3391835) (lf 8117315072439892623382) (lf 10403045515)) (node (lf 30239724199971) (lf 1026907583976079390) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214667) (lf 9298113888429124780108) (lf 5302214667) (lf 5302214667)) (node (lf 1876137) (lf 1022438074980466758) (lf 1876137) (lf 1876137))) (node (node (lf 14161191059) (lf 1035914784774340638) (lf 8117450182627737239578) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 8486484153190006341676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 1035953266137808996) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194609) (lf 8117360102938608271372) (lf 7584194609) (lf 7584194609))) (node (node (lf 14698111123) (lf 1035940073407561804) (lf 8191201135623248773156) (lf 14698111123)) (node (lf 11511025036863824265240) (lf 139646433361966) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430134471) (lf 1022424877485293588) (lf 14430134471) (lf 14430134471)) (node (lf 1040497) (lf 7010510423617259749390) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1597579) (lf 3522871) (lf 8191147083631627206676) (lf 1597579)) (node (lf 122606218043535) (lf 6862999530218191224862) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161584323) (lf 7600977394952135344186) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1130524463889874982) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 13758734477) (lf 3424615) (lf 7305757412386998288406) (lf 13758734477)) (node (lf 3288670245) (lf 810742494550982700) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 9371981929517390020684) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941731) (lf 8190993956846249820172) (lf 1941731) (lf 1941731))) (node (node (lf 12147957909) (lf 98965106622510) (lf 7010510433512864399392) (lf 12147957909)) (node (lf 62125695672337) (lf 954862082686615598) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583965263) (lf 1022405085738827788) (lf 7583965263) (lf 7583965263)) (node (lf 2056371) (lf 5682263785514463297550) (lf 2056371) (lf 2056371))) (node (node (lf 10403094669) (lf 1144027564110495822) (lf 8117414160427787976742) (lf 10403094669)) (node (lf 105015911211163) (lf 9297996781644673400884) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357895706) (lf 1022421579084578838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 936826793187803150) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3350935) (lf 8191345242015231868948) (lf 319495)) (node (lf 1319057) (lf 7527109338470707314718) (lf 1319057) (lf 1319057)) (node (lf 125908377247941) (lf 8043735281518988918842) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241787937) (lf 124807320944696) (lf 6241787937) (lf 6241787937))) (node (node (lf 927828394321764486) (lf 3539313) (lf 6125039693076896153626) (lf 927828394321764486)) (node (lf 12550774955) (lf 1135001672419295276) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 1144027563506401358) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389533805) (lf 6493929530858903093260) (lf 8389533805) (lf 8389533805))) (node (node (lf 7895918115861830975622) (lf 1035926879402246196) (lf 990879885126205472) (lf 7895918115861830975622)) (node (lf 1482805) (lf 102262098051118) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1022398488803180558) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 7231799294908138962958) (lf 7986667575) (lf 7986667575))) (node (node (lf 846764701211852940) (lf 119855828041818) (lf 8191201142220318539824) (lf 846764701211852940)) (node (lf 1548475) (lf 8412670159695316156468) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 1130511268944838682) (lf 6241869909) (lf 6241869909)) (node (lf 3227925) (lf 8117504219226196017166) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384583) (lf 3359055) (lf 6936696430122569564182) (lf 1384583)) (node (lf 88255274414894044227608580) (lf 7896134291938117009438) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 127007486173379) (lf 8486529196882861523002) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676933) (lf 1022431477239513148) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026940559) (lf 3473789) (lf 6936768489915630878746) (lf 14026940559)) (node (lf 103915460059301) (lf 9298077842039919706156) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784527) (lf 9371927891819419615318) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 720652909951582220) (lf 1957999) (lf 1957999))) (node (node (lf 1319065) (lf 927843786745823290) (lf 8117459193125526880288) (lf 1319065)) (node (lf 103366241173652) (lf 981901273039798318) (lf 103366241173652) (lf 103366241173652)) (node (lf 14295916741) (lf 891790799799894030) (lf 14295916741) (lf 14295916741)) (node (lf 114852565098911132447113276) (lf 6051252710184853962766) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52231030448159) (lf 1144040758250029158) (lf 999903577189630008) (lf 52231030448159)) (node (lf 1564735) (lf 9298194940028278063156) (lf 1564735) (lf 1564735)) (node (lf 139103053717709) (lf 1022424878290599968) (lf 139103053717709) (lf 139103053717709)) (node (lf 3178785) (lf 7305604288900155785236) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286739) (lf 3440943) (lf 8117306064141126238228) (lf 286739)) (node (lf 105014166282391) (lf 837756396002197534) (lf 8191345268403510935620) (lf 105014166282391)) (node (lf 12819243169) (lf 116555749425206) (lf 12819243169) (lf 12819243169)) (node (lf 52232909873183) (lf 1022438072698765348) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 13624369291) (lf 3539291) (lf 7010555464011580047382) (lf 13624369291)) (node (lf 88859811084653856798556166) (lf 9298194927933650157598) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980291) (lf 9298122895628379537484) (lf 13758980291) (lf 13758980291)) (node (lf 893003) (lf 1130524466708447312) (lf 893003) (lf 893003))) (node (node (lf 12013756563) (lf 1134993976576671774) (lf 8191291202118238208026) (lf 12013756563)) (node (lf 26941189316623) (lf 8486529189186280128556) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 1144039658134306916) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 990868890009927692) (lf 958563) (lf 958563))) (node (node (lf 102815008776339) (lf 1135019265344110668) (lf 7674728330355460833316) (lf 102815008776339)) (node (lf 1531963) (lf 954862082686631988) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 1022438071625023508) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 8191102044336818536462) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 999880487445397524) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 8412526032412612132894) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8338874188302428700867) (lf 8486421110491804434490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088654) (lf 1022420481317765168) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 25840603750411) (lf 3359083) (lf 7305766419586253045782) (lf 25840603750411)) (node (lf 11879653543) (lf 7822230229749414133804) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 954876378217087054) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 6051198665889813790732) (lf 1958115) (lf 1958115))) (node (node (lf 7822230218758660702340) (lf 116557292929070) (lf 8117315077937450762272) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 1135006070465789998) (lf 11879686289) (lf 11879686289)) (node (lf 14027440332) (lf 1022413881831981068) (lf 14027440332) (lf 14027440332)) (node (lf 137454121795762) (lf 7231790287708884205582) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14832328845) (lf 116557158940756) (lf 8117423167627042734118) (lf 14832328845)) (node (lf 9224227824150619963546) (lf 7896125296833490157620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610379350219) (lf 1130517865746268182) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 7674692289463813898254) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3227973) (lf 693636809745448982) (lf 1368199)) (node (lf 11476967587) (lf 8412553054010376405022) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 9298113878533520130106) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827491) (lf 138002668585016) (lf 827491) (lf 827491))) (node (node (lf 2214731791) (lf 3473779) (lf 7010483408616565243930) (lf 2214731791)) (node (lf 837764100167843978) (lf 7822257251347178405932) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121509793800333) (lf 8486484175180238897236) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 7305586270103599759372) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253401) (lf 113258757996598) (lf 7674692299359418548256) (lf 1253401)) (node (lf 64325524332597) (lf 954875276826345518) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698569923) (lf 1130488178395004942) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8191029986742780477454) (lf 1007707) (lf 1007707))) (node (node (lf 990895282450497676) (lf 1144034161180262490) (lf 8117450194722365145136) (lf 990895282450497676)) (node (lf 139100906021045) (lf 8043744285419708792884) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605909) (lf 1130517866014703642) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162391) (lf 5903633724897170210836) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3490127) (lf 7674566193072293806102) (lf 1253521)) (node (lf 125906229436579) (lf 9371873817837565493278) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035941177349128326) (lf 9298194943326812946490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062975421309026468) (lf 999902478013808700) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879587985) (lf 3383707) (lf 8117360110635189665818) (lf 11879587985)) (node (lf 97318390243469) (lf 927836088755142700) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1144031961552912470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 7674566187574735667212) (lf 7584210991) (lf 7584210991))) (node (node (lf 32437673615371) (lf 963872583764852794) (lf 8191345248612301635616) (lf 32437673615371)) (node (lf 31339772796967) (lf 117655261069358) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832803989) (lf 1130524462279262222) (lf 14832803989) (lf 14832803989)) (node (lf 139104999932092) (lf 6936696425724523053070) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 34636696870927) (lf 139647037456496) (lf 8191210156016643063868) (lf 34636696870927)) (node (lf 34638576082975) (lf 9372080995515052818484) (lf 34638576082975) (lf 34638576082975)) (node (lf 1135028616763703500) (lf 1022431475360464928) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 3178789) (lf 6051252713483388846100) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 7674593213570546450452) (lf 1335429)) (node (lf 122608365609119) (lf 963857187447619614) (lf 122608365609119) (lf 122608365609119)) (node (lf 12752224416) (lf 1135026961187029046) (lf 12752224416) (lf 12752224416)) (node (lf 69825364418591) (lf 792724802137096230) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 8117360108436166410262) (lf 9887797105876965343236)) (node (lf 1035920284480454790) (lf 810742494416715820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698537163) (lf 9298140910026889052236) (lf 14698537163) (lf 14698537163)) (node (lf 909387) (lf 1130525567025397852) (lf 909387) (lf 909387))) (node (node (lf 10182836929063844724740) (lf 810742499986800684) (lf 738678303577374752) (lf 10182836929063844724740)) (node (lf 91277957943850287122169894) (lf 9298194935630231552044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781587041621250719886) (lf 9372081023002843512934) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974931) (lf 7674701295563557027852) (lf 974931) (lf 974931))) (node (node (lf 120409073901723) (lf 1144026464598868044) (lf 6936768496512700645414) (lf 120409073901723)) (node (lf 94905178124558541550665754) (lf 1135006070465806388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761433) (lf 1022405086409916438) (lf 1761433) (lf 1761433)) (node (lf 3326211) (lf 7231916388498450808846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 303109) (lf 3440955) (lf 8191201126827155750932) (lf 303109)) (node (lf 8191210140077751713934) (lf 918821190502891550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 7822347331036307374138) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915261587614) (lf 1022431476434206768) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 81605370723237347941498886) (lf 3506539) (lf 7674728322658879438870) (lf 81605370723237347941498886)) (node (lf 1450153) (lf 810742498443296812) (lf 1450153) (lf 1450153)) (node (lf 121510062301387) (lf 9298122896727891165262) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859787) (lf 6936642381429482881036) (lf 1859787) (lf 1859787))) (node (node (lf 47830836371475) (lf 8926396462) (lf 7305703374689027883040) (lf 47830836371475)) (node (lf 3959857203) (lf 7516635182) (lf 3959857203) (lf 3959857203)) (node (lf 14027423888) (lf 1022424876948422668) (lf 14027423888) (lf 14027423888)) (node (lf 7852564565) (lf 8191020979543525720078) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832378005) (lf 1035945570965700694) (lf 8191345251910836518950) (lf 14832378005)) (node (lf 33539064504365) (lf 9298077846437966217268) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 1022439171270885398) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 8117423154432903200782) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204817) (lf 3162439) (lf 7305604289999667413014) (lf 204817)) (node (lf 12013887651) (lf 9371783745845017919518) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 8486466146488078221370) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 138003608223800) (lf 1876195) (lf 1876195))) (node (node (lf 3288473613) (lf 3342711) (lf 8117288053041151606810) (lf 3288473613)) (node (lf 33538393350157) (lf 9297996777246626889772) (lf 33538393350157) (lf 33538393350157)) (node (lf 8117504253868195217548) (lf 1026937270790029396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 5903651734897633214476) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797333) (lf 8926396470) (lf 7674701306558673305632) (lf 2214797333)) (node (lf 64324987297813) (lf 1135019264605519918) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995624981) (lf 1022408384407977998) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056411) (lf 693632411698937870) (lf 2056411) (lf 2056411))) (node (node (lf 18144022454287) (lf 1135032459349426276) (lf 8117504237917893689392) (lf 18144022454287)) (node (lf 12685058221) (lf 8486484157588052852788) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1022407286104293408) (lf 8389369933) (lf 8389369933)) (node (lf 3293463) (lf 675621311724306452) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138699) (lf 3473749) (lf 738672806019235862) (lf 1138699)) (node (lf 6641602578041397330052) (lf 9298113863140357341214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 9372080998813587701818) (lf 5436416071) (lf 5436416071)) (node (lf 13208400242012121219110) (lf 999903577525436478) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1204243) (lf 3506559) (lf 990876586591322138) (lf 1204243)) (node (lf 103915460010125) (lf 954857686519414828) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 9298185953719744233562) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 8117306059743079727116) (lf 8523735119) (lf 8523735119))) (node (node (lf 10404368998033136959498) (lf 102262098051077) (lf 7231916400593078714404) (lf 10404368998033136959498)) (node (lf 31339772698647) (lf 1135026961187029038) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 1130491477332590612) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457101795695841518534718) (lf 7674566188674247294990) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882882575) (lf 1144052852877934716) (lf 8117504244514963456060) (lf 52228882882575)) (node (lf 69823216672815) (lf 102262098051126) (lf 69823216672815) (lf 69823216672815)) (node (lf 8523604059) (lf 1022439171941974048) (lf 8523604059) (lf 8523604059)) (node (lf 3309861) (lf 6936696429023057936404) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 7231916391796985692180) (lf 1335431)) (node (lf 105014032031887) (lf 86868935163934) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 126451354222646) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 1022421580158320678) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 13758472331) (lf 3457381) (lf 990874387568066582) (lf 13758472331)) (node (lf 1384489) (lf 1026915279751725100) (lf 1384489) (lf 1384489)) (node (lf 8043708269824413548682) (lf 9298185946023162839116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007691) (lf 5903597691702104670220) (lf 1007691) (lf 1007691))) (node (node (lf 10182981059645284720644) (lf 94566926385196) (lf 8191093047033168429088) (lf 10182981059645284720644)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1022398488668962828) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 8117504218126684389388) (lf 679987) (lf 679987))) (node (node (lf 10805797013) (lf 113258624057422) (lf 8191147093527231856678) (lf 10805797013)) (node (lf 105016045559987) (lf 7822257255745224917044) (lf 105016045559987) (lf 105016045559987)) (node (lf 52233044189211) (lf 846759199962005526) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 8191147080333092323342) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3244349) (lf 8117450179329202356244) (lf 1351813)) (node (lf 10805829785) (lf 1035914782559354910) (lf 10805829785) (lf 10805829785)) (node (lf 97926681115943860034904068) (lf 927843785336537146) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 778321) (lf 1022439173015715888) (lf 778321) (lf 778321))) (node (node (lf 113810124955787) (lf 3408241) (lf 8117504223624242528278) (lf 113810124955787)) (node (lf 3154468899) (lf 918828887084285996) (lf 3154468899) (lf 3154468899)) (node (lf 121509793849485) (lf 9371927887421373104206) (lf 121509793849485) (lf 121509793849485)) (node (lf 1663147) (lf 8191020978444014092300) (lf 1663147) (lf 1663147))) (node (node (lf 84023517546404981246148614) (lf 139646903238702) (lf 846764694902865952) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 927843783054671918) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1022438071088152588) (lf 6107619411) (lf 6107619411)) (node (lf 8523800663) (lf 6493929531958414721038) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684796045) (lf 1135024762902249558) (lf 990888681219227696) (lf 12684796045)) (node (lf 1423171021246464044) (lf 927840486801653812) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9224371956933029609626) (lf 1130500273828397082) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 8191237152325639897102) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598057) (lf 3375437) (lf 6051252714582900473878) (lf 598057)) (node (lf 55528894341157) (lf 918821192918990878) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 8486484160886587736122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1022424880169648188) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 3375485) (lf 8117306067439661121562) (lf 5436219409)) (node (lf 90673421238059478307651596) (lf 7896125292435443646508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 1135023662652325972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 8117261023746805940236) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 138547525812278) (lf 7674728328156437577760) (lf 10805780631)) (node (lf 103915996995733) (lf 1035941170838618158) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308438262509879316) (lf 846754801915494414) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566525) (lf 7305604285601620901902) (lf 8389566525) (lf 8389566525))) (node (node (lf 34636831121431) (lf 126452897808486) (lf 936852081955274808) (lf 34636831121431)) (node (lf 2072765) (lf 1026919678603984948) (lf 2072765) (lf 2072765)) (node (lf 14832853205) (lf 124805307629600) (lf 14832853205) (lf 14832853205)) (node (lf 3408159) (lf 8191029990041315360788) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597722763) (lf 3473751) (lf 747680005273993238) (lf 9597722763)) (node (lf 8412526040113757855876) (lf 8412697169198452523038) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5167996995) (lf 9298086866831360507980) (lf 5167996995) (lf 5167996995)) (node (lf 1071983720075411622) (lf 1130524465903140932) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812127763) (lf 86870478667806) (lf 8191201130125690634266) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 8412679162496524402732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912858267791) (lf 9371981937213971415130) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 792710503989641228) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579275) (lf 1135009369605242938) (lf 846766893926121508) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 1144039658134208558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672278) (lf 124804502323220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204511576254) (lf 6936714440123032567822) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 86441664369572614550798358) (lf 7527046288075924013086) (lf 8117459209618201296958) (lf 86441664369572614550798358)) (node (lf 11732696719070564040734) (lf 963882476215304246) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6376054815) (lf 124805576065060) (lf 6376054815) (lf 6376054815)) (node (lf 3260711) (lf 7674566191972782178324) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p38940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4aa4257536b914e2364435489f918a227a3d2c8d50f4a01829b4c3d906cd49f644e88d911c925d62c5858f04691f3e46d87ce9197238c4658720928f25d41dc89468f8b23743e247af8f5e49f4195536795760ee456c5365a69e1e8a9b1c6431be94d8640d88910f7d4d7e07c813c997317cc2fa85f7197132ce6598ce70bf632fa659c5fd0c0232ca643d35f0b8e1724643535f992e174c669535d82c2051294bd2970f5d4d6e1fb8b48a68f2fe49a38c24a6b31cf43a28c24a6af0cdc19c8b969047236441153558e72233646c88cd0e411ede46d87b6a59b1cf437885190a2e17c42298777259a19d29a9d31b10714d461f48c24a56b1d0c2be92b50ce94d3e46e87aea69b0a2c5fc534b82ce03bc03a534987da4d1e1f88b38a68b03c403a5343847210729a0c7af11ba1f4299fc0450fa204f299ec3e916fd4cee91a88208fe723543f9533981ce01d299bc2bd07760e623b9c7530bd61dca99ac399107a16aa999d3110b821b042a8854f05924cc6162802ea49f0604927532f86860d04967532d8e9e0ce40b992450b4a20f641e8849111d21f699684f10c961604101887d11b21f82996c86b11b221f42c0532b8eaa1bf43be530f8e8e4c3a955c75725554ca63a985eb0ed54c9e46c887ca433150c90c53258dda148c35188b109d94c8e44b886ea64303cc03a531f909220f298ec8252637231445452b18d464ac441c52af8ea20fb495753198ea20ce41f58394a62f495c46f53158a7e17cc2d153138ea205cc2fc85a690cf23bc43352b78ca24ada988c6b70e521702987c13907014c3622d8674a617123426a53098922150c2ed85c0a60f1d6490e83b124420d041a192d2a60b1f9c3edc8db0fb54c0e3f687a78f4e018290ec7590d7e0b2c166921ca6031fac416c8d5105922c645888e310d120c64488830a5ff14fc2bf52d1916a1a8a470c7590e5a0d041a192d10b851e663cc88e0a5fb111c26a52e9a5d221f297cc6e325f14bee16383d125f3029c18152f791de221297ac759059a066c1d8476f8bd61dba979c3d50eb21b7c2f68770a5e302c47dc52ef821205322a2c5450a8e00ba976c759080e1e02975c759032e4b22974c8d911e54b9e24c8495005d4b96235851d0a26039c06046798ca219e2971c6590dfe11ac33f52d9891a4b1a14bc6590cba0a5a457d2d90d451e7e3cf88af0d454b8635183171162238c40652df8d46237c47788aea5bb48b493152db911a488c93152d9916e168c3cdc79b11194b5e0538304a5ab238c44352d3893a4b4624d802ea59f124c247802ea4ab495444352cda57a23ca965c65b0cba00ba964c5490c3e170a431c8c510c54b1e3719280a58b14f42e685a2a587095414e48158cae1b74940479d8f3a2052960c677257f203c95ec8d9114d4aee1608316a5730aec1918316a45748ac35152b788b619e295ac8a9118a21fa959c6a311164ac646288b4a55f0ce41ca430b861613ba956c2c106720e72955c5dd0ed54aa644288ef10bd4a9e44288ef11bd20464628810a54b04040974295809e0a52951cab715761e0c55c52a18716018441787a791761e9a94fc42308dd4a7601f82ad049a09ea94dc04f055e0a5294cc7c5252f23743f4417b8a9216f20bcc17b001205e294ac0d504794a4e08381050e5d4a4619d83aaa51f1614397528d8222159c2db8552a4df19f4937528b849a09e2944c0510852123423652878cae196c2255285a5021b043ab819ca2bb457423b847522bd45768b2847922b94a0e36d86888a0f141c214846ca5031d6416386c0a4ff1bfc93dc48d0d81444e15182a7222549be027927a80030a9c005800105a609849378328a4fb237440b527b853200b4238527989f614d293bc05100e949d632c92738eaa1cba938c1b303720daa937c8170fe323743f8526d855a013c12682989e1703ac07691389db73b6c87981a11e153b6e0dc81a31db549ae02782af0535215e46d8856840b0e741028835906a238c3ef52698e9620cc2d38397110a1c4c3cf88df0ecd20ce3a5883310761e7c3cd88df111a16942d387110d1e1d9a933c3ef01620802932c7530db21db2931c74d0e820fe43bb5261a4be1d9c46f879f106623241ca869d0e41497e34586910e420e5492ec8cd11b220da92dc06f0b35496643286a30f3622da0cac53b0af906460c88195005d495e4778832a4ab1e64478521ba436170a929c465005d49463ac924f858e0f141d752318c9e1ce43689230a4971d641e484010eda1ab41d5522f8ea61b841f2876c9a0f48bc3cf924b1a261d4c1ef8d06a49b1f4c46a87baa4971e1468a52498eae12442e05239825a072a917cd1524720f7c68a8885245e490a923c7530dbe1dc2921c7530edd48be3a685e519f617dc9174d078eda1b6468386df19461dbc43885c50bd6179466d8cfb0e6e14f421a855aa45f17ac9179242a48b05cc1ce52438b8a17942f68cfb194612042d1524182d204e40ff523f8eae152430d84970b7548f63ab85490c36125c2e1523b8cae111c33752398f0a344a91bc8f1246b238c41a5233866e0e52918c25f0cc948be29e8cdaa45b1a8c478922b91c622c2914c74f0a7a173c2d152278e9e05cc1cc48ed91de23b2912c12d06cd488e3cd88f6a443170439683b0a43f174c2ad521d8b82486e2a78551005d48662ee85baa42f17ec23e845b09d9) (ReplayFast.packedGroup 6 0x216a3c8c8d50f21212646a884e8ffb23543fe47d391aa1f4a3e3c8d50f8d209e42488269013212440447e590921f92440c897110121e644b887890cb225c43247e3912e1f8a44ec8c525a1224646288c2903f236440f487591b221d2423c8d911391d26423874890ab211c42a485d908e2172422c8911089206e448881a9003224440047f791221fda3c7c8dd0f1d213646e884c8f1b236c3c6484391b6210a3fcc8db0ff11d2646b87488e43234c39048b991a21c8245bc8cf0e4122ce46487208d4722e435147ab916e1a8a3d4c8b30d4501863d580608f471ea403047a18f4601823cbc7a100c100463cb80108f271e4c00847958f2a00423c8c79100211e3e3c78010a73b23e43bb48878c220fcc0b983970e3e1d341cc86a10e321a643bb88f111c6221c2d543958ea20e521cec75107390e5e3a8839687371d441cd47678e961d9a3bbc74d0eed169e3a785a68b571d3c2d545a38e9e168a2d2c74f0b4916a63a785a88cc7193c33146658c9e19929cdc05127394e66025939aa6bb01349ae52fb8dc64bea927c759249d4b0e02792c2a7270ab414a476f8ea61dba952c03d25494a7e028929ea5df013497752c98eae4b220bdc75702f54a463ac92908a0f0144283528b855a4a2a937c2b124dd3c2e0748f0a8533013c14c429d809e0a72238c05108e111be028846e88db0144236447380a211ca3bfc7550efd1df63aa877c8ef71d543bd47818eaa1e0214dc04f053509e601f82788b7f1d5c2df45bd8eae16f21d9c7590765170e3ab85c28b771d5c2dd45c18eae170290cc7572431096632e8258885f196c21740c580960312064c04b019119fe32c867e828f01340a34149809a05220a6c04d0299052e026814a818f012c06340c180960302061c04b018502a601d80a8825f00f40974145809a051213bc03f04ed09fe01f827e84f700fc13d427d807e09f2225c041089511260208448889f0104227444d80821132228c04108a10eae3ac83aa875b1d641d643af8eb20eba1d8c759076119be32b866e8ee31d4c3b8476d8ea61db23b5c7530ed54d0e3a59398a6231d2c9c953098eae4c22943c75726210a5e027829686270104943408b98420c4c0454fa58776229a458c8b10d45229e0b98833244d0c4e9d78c1f18262cdc52086ab0d521a943a186f50ca21dec3be83e706264c3433a8c0b08a6145c055888d0582228e2018bf686271a9445388d910d60c4a045cc210116228c9d74f99a5424272451c6b3183e304c3a18b370dea1944520814b0e02302c058861508b64c3445388d910d613cc347847d090a301460a88b518361a243988071053e228c9d848b58ca24ad429d8c0f0bb64bf2045cc21183e304c3a18b370dea19443a58a41011619dc45388d910d623cc1848c2306271d543be83e70ef617c437a88b5181602c422d84f30d423e92184c3fb0c2e4e42045c31300e20c243448657275e2cdc60f86f5182629043aa877d07ce22d42398c0b0162116c7d28f990572022c06448b58eaa1df41f3877b0be21bd4328874b0c42305429f85cb256a100c2298bf7058205cc7d285a50156222c28b88c508f6123445a86a30da63012184cb37183e1bd46098a4106120c3418793af1f4b1d0c32887550ef61df42f8888d1816116c98692b5114e14ec29f88d9181e30543f0886b09e613c423e864b180a08040b49308911b17c43a58621182a14fc2e5840317ee05cc2d2888d110e225c471883b0fbe4d0c91348a9878e1022189c313275d221615c82c105762fdc56283c505fd0c4e7d293b112ae01d460f8c130e862cdc37a86510e9629043aa877b0efa1a1c2f8862107ce306c60a86cd0e6214fc2e58885080602ac1898bf702e6169444588c5115222d433a86a308a611ec28b4fa592ae01d460f8b37050a052c186830f0d0e306c366873111464ebc442c7550ef622143be48a3983e304c3a18b370dea1944520895912aa11cc6058fa5018e116c9868fc11e92228c06f813511de4a8444c84790cc122162f8874b182629043108c150a7e172c2018bf702e61694442888711de238c46f87df0ece4d0e10083b526854ec659b8c13183e29042398c0b018e02c422d8f988f1b1e340084fa5966e304c60f8a4108e6302c06380b108b63e929d7c78518454eb69b9831ca7572dbc09c8a1ea7530304044808b81161b029d3c4710cb610ac39753a58e5e044c9cf53a38d720b34165872f2743152c2a6802ea73f1ae435b80912595488e8cb91b906ee4232437c74d0dee13bc3bb922310dd4e76214846ea737022c06153998e9e1d4463153978da2097c16d53958c0a17dc54153938e9e1d3468253918dea1cf43bb538f8cba1ae413d83009a13193c3288d08a71b11f429084eea7170b1c1e881a106054e2630085f71979126624c80bf01214e1e2a1872ea23f447c8018351229148067dc920509ca48028aad1551ee213948ab4f739ee641ac0f490d0a1af435c83881e91ef14e1632886f50e8a0a2c33b5383a57e0c5a9c0c64f1132198a8b8d17f20f20ddc8b84807918a201a9bfc485245148ce1609232a6fb0c7c18b486d918a21b29bdc3450e5d4de63a882c107d20e529bbc03d007e0f641b65375913a23644025373902220e292ed25d0e414b0637a874505164b0418d480b91de202a9b8c25f1c054d969b28060a6df01849b2809aa6db)) (q (ReplayFast.packedGroup 6 0x19dc913845708b20a2414283b5026a107411c81fe90d7022c28f8c1f166e1bd43288a410a6a302c07880f301ce02c49608c1308b613c443592bd11c54b063c28c230836100c5fb82c1148202c428f8593181e17549608d7126bd4b0699292c10d1e206e445886d09dd022e520881b011617c43bd87010c06302a960c6270c3a302c9d48c148ce70aac950408b8116206c59b867318424b0496b9337856e1a2296bcb370116206c3398c212582307c37a8a410b26303c34493370ef61a943b585c525ad4cde313861d1816305405885c72752222c436938d180a1b7c9c7876aa5831b643b585c524ca195c3aa8c1f0dea29042c98c0f271e1dec3bf86b30e020f9c60580b125824ea460a8549266e1cbc1cf8bf6a75314f49c8c4850b454e3e2e286270c3a302c60a80b10a7a12142d192c1911621b49c685ed180919ce045881b183e2cdc37a865112b6255c3398593181e4b0460d86cd270e2b1415d93250ef61abc9af53258e964c929c3c32f065a01d2960c593181e1d2c4ad89570cae4d7c34386270c3a01d46058c15065e12149148ac52582222a9c0c55b26df21d444448858a92170c3978591021e4d72339c74b0116206c3aa8c1f166e1bd43288a410b26303c39985d5110a195c9af86270c3a4a3c6058c15066602c429e84852452222c444879b102221b446684f30ce64dbc34886d5063a2b141f383ef082a0f145fb536f91d21d2c3d5876705820ed45fb840308294d7e3a5875514821dec3bf86b30e020f9c2018c0b17ee0b0499b8c150a7a12140b99229251a222c3b1889ca66f0b0405885490b861cbc0b48333021e0e740a288391076164443687e308a6499c99ac64b09e14cce1f3840317ee4cb61dc8767262e234a442cc1b0d9a022c40d8593181e17543a58c1f166e1bd43288a410d120ad444286a525ae1df420186270c3a2fdc6058c15058205cc29e848525661692442c593181e1d2c59b85d5110a4b5c992c6270c3a302c60a84850f561e6c91452d7853e01c459b895512b229043bd87011816031c0588fcb1f3e3f247d580df0c9614949508f7b02b206dc79b481b9482308c302881a9f5b04240a2481b9f5a022a195c7a310360caa7e2c5490b753eb659b8a4118460fec60f88d711ea227c2c98c0f116a4ebc61048b5a59a1b0c36c86df1836301439b88af886a198209bc6cd0ecd022e0458c2108fe022c6108c1f166e2904611814b25ae04da241c2c10739022e6098a41011617c430b8615058722bc61142bf8e021dea045c08b1826307c59b86f50ca2256c4ab8a41057e1a9436193af1f8a1df415b8689250601d436e8c0501ca2b1415d84030816120c5fb847318160eec22d80b11f590afe3a5808b183e304c3a18b370dea19444ad895512b2255c52093af1f8a22d460587010c420adc60a80750a7e172c06580e52442114c22b84590a2e11ec24688c9180a222c444879b0da64c6c99387ab0cee4bfc16182bf050a04d245acc1f0dea02c445a531590d64c9c2be48b5983e304c22d865111c622ac99184f308f611f42428c05182a0adc45a8688a61b256c4ab87010c421df415b8c1507ce01d42e58403065e2fdc7d28ac49f8b304c59b8c1f14821dec38084731816116c0588fc525cb039406352c18daa145615d889c86431acc28a408b92b6022c23f83209f33108c2384d67919a22242d2447f9826290423f85f10c2a22be3bd8701181511fe6098c1f166e1bd43288a4108fe1a9436186d90dbe1b843bd8689180a2b1403882bb090611cc60580c708b602c4471847d1ace48ac45244838c4230543a7853f09021724457447fa652166a190d2e5166e29046118c1f12b6022c0a5813787f6304c30b88d711ea1d3437a8651259a1aac36186df0dc2301456282bb113a120c23f847d18160aec1fd861711ae23dc3f188f5263620443a186f50ca225544ac86770cea4b04144828508ae02ac18c8321026a080c325823b1f3104d609a81370f1a1e5a972c95b01164b5e35292cca5a30f2420452cd87be1db2459c48111654b1639c938090fb180c43e52c18e9a4b3295cc6ff25c94ad6019936ea55b1d5c999528d8ea24cd2930c47d264908163a88204a4bf1d2c9304fa5857a3e92922c04b275148ce32b938ea443194495a521b87d64cb290bc75724351a36346925e91df194496048e38e864c3246ec7592441236e3a8924491b31bcc90b43098e9a0c2246bc74d272123563ab938691a71d4491948d1808a4d7a467c751266d23263a79314918b1bbc95c48c38dc64b5a45dc3e9255922ce3a792c49137161494643998ea20e62330c64f0cc1045e01a81168ceb194433a4263806e098a132c03704c9098601b8260887b00e421e4439807210e221bc039086d10ee01c843a813300cc04c40958066025204bc033012d026e019809a827f011409f413d808a04f20a0c045028104ee022813a823700d408d40b3808602ca05bc043016d02d602180b48173010c05c428f808e0a3a148c04705210a36023828c823f00d408f443f807210fa133c03704cd047601a811c823300d408c445f8092117a230c04908c11176024845c88c7012423146778ca219da401c8e310052186471886090e7238c439489791c6226a42dc8ef11651e4e45d879290a322ec42847ff91761ffa3fac8bb0fe91ece45d87b28f7b22ec3de484f9176) (q (ReplayFast.packedGroup 6 0x1d1c97f5421890a02c437d84eea83f50540ff8c3f0272189c62c541d86720e5aa0dc833072d50660b0814aa82f0fd41f58b46a82b121405885a704021f944475413890a4c4aa08c48d0c61503e352877ca81b0234a05c257005d50260378536a8070cec1b353c787a24f1a17cc2f90d814ff60af8144a7db09d49ecc6dd0cdd4f2e36d844ca71f12449ea52198dc20f943b84a41858e0eaa446c4910bc61702442c33b0e5d15de163929085870f0c948408b9482022c2bb940518461e14610875327b20b0c60a8497111a48646028c0f0ba6500c24b865908d62212161c08b0aee50146118785184229041618c0f0512164c6028c13261a223c98f938f0edd0b0e3c28c21058614f41428c051166223c98f938f27954f66a028c230f0a308460586f727da305444693d924321aac95553d9980a0b0c60793d927f9501e2138448a7db302ca028c230f0a308416193ed181e0a24602852f0a4217242f59214a7db1bdc3c28c210586171c14293a9180a223c9ec93eca80b1bf43bd53d58dc6029c26d53bb8e762332923d2e90afd2cde2408173251915de520808b0aee2cdc61093d52776164c92353ff804a0d129ddcb3718420a2460286270c42304c60a930d25ee1a0460d8289180a1b3c3b783e307ca4eea9eaca41011615dc59b8c21181e4ffc1428c050ba64f5430d940398261a0460d84350d9e1cdc29d8954a803227c33053d5948217c46118285180a022c60a88b31116223c44f931f0d024e3c60d93d50ed94ffe6078b37184217c431386211826305429f828527fe1cdc9fe53ff980a303c60a93b327fb1a0460d53fb8f36169259bc5f10f0a308c99586270c42100c1f38c13182a2cdc5fb853f0b9605cc16085a5111e4c7c91388db076a0ee41998b9506ce05949fbc12d0b354f8e0c693068aef4fdc61093e3111a30140458c0b0aee308c37b85f1148218dc3408c1b27b2164c60753d98d9e148423e85d3086a12bc42f886727b24e329fcc25104ed4fde2bb93aea7eb06341e39306a7e71b9436053b98502114c33f5333884611b22bbd3e30c3a304c045932b181619643408c1b266615dc610533387ce2234602852108fa1b3c4518c0f2556177446a86e124860ccc56283b5073e2fdc15e839524ae0f8c9dc48a38d9e1cdc29d85d30af710d42ad84af10c621da2bbc08b27c618743408c1b0c9e304c99583e70be21964398933311462cdc1608a41181602c437d854311aa177c2bd833327ea0e741028839107615dc43687e327e54cce045868118361cc436693328af72cdc1608a41181602c437d874b0a86235419985df0af64fd60b493090b823014297849d0bae14840648fc68af70e741028839106e20ec43688cd0fc615ec9f9d33504014cce045932b27c629046058b3701621874607859b0baa01cc037816702ca4ccc29a80c7172a0f641b6841d27e60cc417785b1038d4fce7bc864b1f8d4fc639886cd11161e6c44f88e90cc61d9c12d83b506d94fbe44088b8a7db4c7c60d938f24c94f8e31a93e30c614fae4268438a7d319fc9f3c25527cb0ac414a53e3a7c6022a9eac73727a94f8e37e93e18eaa4f7e32c858b0b0a19fc9eec2b10e5e095414a53db886e215403053d981622cda9ebc6d90ed54f5636186df0cc210d460253d3a48a145a9e8c3df0bca490a9e7c8cb11e14f363cd88b8a79749943b68c1b0dbe1cdc60293b3886a4eca9e4c08701814f1e16383b0a78b0f341d853c3890a14fc45288ab25aa4c8c44085ab09e607a42c153c18afa4efe9938888a77b1a3c3b35247a48e18ca9ddcac527732e549dbc25f25894ed604380c8915f1b3c45753b38b9a4e0445953b191e24b54459538f876a0f249c7521fa54e1d9a46bc6d50ecd0c261e383aa81174ec46098a410586022c60f88d727660afc611878518420c2447988f110ea4b5496693b50d561b6436f8c152432306c6028c0f086a14ec39b921e86130c2459b53b58f0a308498692cd0dbe30129d9cc1300de307c60584730a6a116c908864b02ce45a27e0c78f0f71235e9d8808b00e63f0461186330f0a308446b86d90d113f0604593b11f822cdc60f8c130e86290416180730ca218843808599182a1df4607853f2766308445a8688a7670f9c2e3874f0e66100c5fb82c102e61694444888f10ea233498f855f06660cdc1cc8115172a0ed41b34fc1966e304c0378c1f1482302c2398535018e116c0588fc10c96059c7ba53b18b2e022a9c7c88717ed4bf636d92fca6bf1b7c3b55325810e030a946c2bd25194c362e4848111914b5e2ed92d18a8616ea057c5c9015d4b0619b839ca48f17744acc3df2485255633088d98ab621e445048d78bca1daa45ac3df24c9223636f85e10ed521ae29088d88117290404582c38be2181430182c290371b4c3a58481256604d223fc0e7018d1166242881b2451115e436888a85131b7c2f3876a815b17b4923408b815a30840458c1f166e2904144847f0b26116460782bf08ad11fe0568c21011611fc96686df0a6e03c4079841d25a2106a22cc5930c4e303c22bcc2307f6235c47a889f11690a2629782858dbe17b43b541358a7e1744057c4810b4502b660f8b370dea25544ac8a410f0a308c43587010ef61df4313862107ce100c609930d182a2fdc3a1853f0b9605cc16085a5111a222c44780af015a4c6c3f2931f0cea) (ReplayFast.packedGroup 6 0x2f445f294618272116c2c1531d8e8a1d1c675413382664c745488785152551760ae8144a63b04cc9888633263a34040458d1928ba164c66f545f911e1e6c98f88f711b61a64931545d93d627a42e2853d279e2faca268c7325b705cc90d85a50d324b6a9e7c53d0e820cd439d9459279e168a98ec133263a516e3c28d02a89f513c04553cf8d2e1a6c9e79262a8b31d04444879b119a23dc3499262a8af1b54572531d826618cc31a931101164c743c2944f8bd21714670853d289e31d4a29d21b05822e1aa27c5e919c214f439989ef13da1714a26945317da48a42d283350d421a3c34b869b170e513c1fa94571a0d4c762c985ee86fb1d141459385263a0df2a2bc74505165144390880f104e0c740f48380a89f123432c86ff289e4b1c4238b1d11ca51561de8766a8a7222c44f88890bd2338439989ef13da51345f6833528a2513c68a54518ca21d14466544f891a196437f92c70d022c7468786d504be198aa26c3c70eb20cec9d1836703560ec2a25c33b0759145637d8514a8930b341d754478b4e1694240853f19195116242848118f950561fa9414899b1334360544387d60ce40b9839d0d424c4aa1ac2bb0f3d507e15e83bb26314f8605886fb06314ef60b98339283d04ce045813327c24ef49958a8d0e8a1944548874b1502171453a87330a7a1df435a870114d64ea444488cd06720cd452982c314614c0e981823ca7c304cc0458a911502100c5298a1f05820ce43a593e10bd2297c40d8a8d0b2629ec3a3853f026a22243408a870c9e1cc4466481b8ca21bd440d859314f54f8604581330806294c19c8a1f0ef20f9c548874b15021d542e285ef14ea1ccc29e831b151a19649f08a7b0c621d1c246925f076a0eec1dc8a0714621b8c360859b02ce059420e82e306d94f86045874b0806294c50f873306362a343bc93e0863714f419c86510e8a232c4529384826704cc18d93bd286950ee19c930ea86b34042e2808b19a217bc399932b19f61df45ba86b50dce1c041fa828b197618c4058943518c20b04a1d831d286e203491a9318a86b0f1ca1a431b82664ef418d5435875e0eac9da92c31f0d4ef63be87012757164c318431b82664cac2e2808b06364eac5c293ab02e60ce46b3c74f16d22e04399853d0ca21d146b353ab8e9e4ef218dc133063631cc1e3877d0d6a50d218dc5c506362d1c1e3932b01162da45c087330ca21d143be853d0e9e1ad438083ab16c20ccc9e693a886371d3c2e2808b07ea0c6c1e393aa86374cac2e2808b0efa1ad43738701286a0fd46268c6d187e4ea414580b11116204418d831f082950d61d79269834a105a099c5c50116100c0998d0118c22dd41609269286a51061ec943b0e6a2f62a1fc0b10df64e32a1ac40318c22dd41608339138e27143bc83e70b26339409c943f106e4c641dd83b916122f64096859906da4e1ca1a543f8e8e208c993838105020a2c67d867f08a61602934c40318c22dd41608d012686171466885ef0e6650ec934543da7de15faa1dc3b507ba4c64584931f0daa23ac3b352698e66100c630833916ea1de41f3926902d250ec3188ce502721d1c29d925f0afe0eec43d8883161221cc4658827285e19441c084fb19f60a0433f543b8582189c65d80b10df650dc98c8839263e2044475831d0ece0a2c366943999f61a0467a5437938e27141dd8b09014e1b8c2cb9387060e50d620e82b5048e01d2934c8bb107220dc41d881110da4c9c3f192691976189c672943382721d1c99ac53b0afd49a616080b10df6499c18e8281051633ec33f8453266904ce20193430b8a04cc2f49268a7e320f42d352698806022c9348b85286a31ca934c3e7011650cc0b98fa5286a2a845aa83dd0da61204989926907722cb4096836d04ea4fc45bd543582e60b0445d921b107614fc3cd9313090a120463e8627191950ce2018c310116164c62c81390e8e04d4444932725fd50c619a8ba4a85304e497f413388064d0c1f385c5011617bc1a493ab0265507e90d85a50d3a4f329dec173058250b490d862728554eae1da83d907ba4eac19c817328354eae6268ba515aa1ccc29e83350daa1d9c46f92f724524ea434d8c3f10b6189c3a38c5886932e146398cdf058214f490d413388060f9c2e2808b02660d240b48173189a2d1c39993ab187e189c62c81390e8e4bfc43d92d50f324ef491453ab8a7a1ccc9d480b10df622243cd845910ea23a428f94310ecd0d262e28833283a1714a0f413388061de41f385c501164eac0b4816d02e205cc62687330a7a04cc62c81390e8e4bfc43d92d510e648a42af869b022a232c199834906ce2e92099c53d08062d1c3138c3f090a4ea405886fb11162224447879b08b221b443a93270fca13cca148132a86350bc36a8ad48267147c399897712f60f9c10181330abe156ca17876308422b541de82bb022e1eac3e186550f1950be37180a70abe156c08a8431038e136420794238d7e0c0a9d5c5c50116507c7d283b927561714313942f285a00f40db893915422cb4093938708394eaea1585a52436222416093272756508c5b7542f8eaa189ca168aa1165a0db415a827527be1a22a16c2c11176486c41d853d0f36504c657542b8a7e14f4665541f989a2d1c29e85a511162224447886d264e1f94a0f94298c96508461f94278c4e3164a12c1392847)))) (q (q (ReplayFast.packedGroup 6 0x340c0e98e770c66022c3a083d3113223b4a418b7487a717b464a85eb19a20f1c9328cf5086a1b3c39b8665078e499467a89c7138a51341e9948797b2097c58454858dfe1b02a41c3fb29031be43bb5461a8c21794a404f7183d23dc21e7c3cf06761db435683b0a90304cca3085ed192a17ac66883d50b8a074c932808b16ea33d43678737086a51d465d862719ca14ec09c87470afe4c742ad54758a4211f4a1f9475095d51fe654943f17095186a3085b1288951ee1a88ee6a8eb219c42f5461826639de0e98e76a8b33384a198ceea88b100c1e394449cef39dc68048d78e66235aa22c3af0d6a1df2a15c6cf28c1509e04a92db8f661f22259c48109650f4e37083d30ed9489e084814693630aec9f04887987e148461843498582489a18dc25b086219ba099c133063617ac4d885c5069217b44438c4d25fe3212443c53d116651d42d2434983a6167431989b10b8a17b41ef9265284e0d24447931f0eda1b8496d8c4d17922bdc1db8886a5b7074c96d808aa79f1ceca1552db8a7a1d3c96d93cf17490d26932875303a651f43539445189a0d240455445a51e14f43a781d30666022ca2c92db0e6e31a2a15d42b179126c64d885eb03a6022c1e492650b8a51143a085ed28f6498c478876d07921d3c35686c30dc251fc38d853d190a2bdc240922b05762da2a3fc74f0b4a168c0b4869b09020ec46428c9d06661cdc465547b8d2e1be42d1853d16d1511667088b30bda32aa4d8c1d3011617ac1e4926503a6167431987530eda1a9c36186df0dc2509c3cd88f724c61a4c445889f111217144d8853d288926c64d789b119ae2bdca268bc928db097c39c8662a88b1d043a793cf251e0ccc19d88cd28571cdc5ef542799c232ac68793b38a7a1cdc9d952e98d420e72520c7190eed179e1dc88d28637074c2ce831a878b0f145204133a8da16742e281d30266503ca1392e90c4e51ec0b994450b4a179ca15547b98b24c34a3d52e98b8a17ac974542783a61674099874f111e4c7ca1383eb067205cc45d839711b60ed415e8aa10dc21db2a13c889264e074c2ce8133281e509c0e9859d0266503c61f888b10da2d1ca1f947aa81f100c1e4940f0ed951f61ed876ca8f717b4618547987de0b0446d547782e60e6a974d2e902e631349d48c3ea8eb05cc618547387722cb2a38c25f06b151b60e9808aa8af1b4ca2b54638a7a1692a30c4350cc9517e13a836aa88f2ed42908bbea88b511c2d386272889512e1e6944aa5230cec9d19290a8b71e643b35455890a1bec27954378dfa19fa974c5a50b4e14f42428cae86930ce41f5945e86370c6c5488d0125d2022c63981730e9e17145c28349117617a441d8ca90f364bfe2409312a5d30c6c0998d01011650b468c874f152217149748beb066a4f3c66f85e90b2632a4676930d0a7e1e6ca2c88f70e72498c68686f10d02344a974c74113d627a4a268b8519da1be409c926325d24bfa18dc31b28b604cc18d8e7701162a04a1b8c60a8830a2c98754378b8a2dd41609441286d514e4138720a89f02c423e831d28871e74351543796ea0b04a028cfb05161bd419c83eb057e32ec058831d101e20344098823246a4c8c9878395287e3394a1b8c94a77b2064978c82d071939de18d8133078e516c540808b08062dd41fa878116ea2a0435a8701075e4ed49788cba9acf4e8c1d8481b878e0cec912431b8f0a04cc0458d6715260c6ca028a8d143e50b452982c10bd2206c52f431b8e9629d4399942d14a65014546831b143d359e3a585c50116359c73b8c7502e64ef467085e919561204989888f263e22ec5c353bd8a7a514a73bce771ace4ef45f6873501160cd43a585e91956164c67787470a7e04d4444946d119a504e340864f1a1d47be32c872e9cef359c67093bd17da1cd404583350e9604cc2e285ef288633bca278cc72752222c24283c70e962e1c1fa941301621bec8f78e771f721d8c44e93b505720ebaa21c53d02721d1c97f887b25aa232ca17c69b0b45504e5c383c70a7a1cd466380b10df64ea422c88890f36147c43a88e9282605a4a0a942f1639505639a86d528a9504e3259414a77b0cec1e183671ace022c2b7833b07860d9c08a89ef13da171467087330a7a513467781390e8e4bfc2af931d90e621ea6b3c133263a510ca0282bf0e9617140458d670b26504c444888f264e4c7ca30853f28c5359ea388d6718da31343a2853d2779510e099942d88061dfaa14c07f005d4ef63a593bd18da31345a38c3f2752222c98d9384a8271714a14853f196a504c62c54298b8a168c2f494449acf1d2c19c8173285a359a98ec74b0266022ca0282bf0ef61dfc35286b307ce100ca2185c50116164c98e85e9288a50a42d385a302e614fc62c54299112223c993931f2852518aa21c5c50bde0f64a39841d063e510c29e8caf19b62da405888eea887510c408931b28ee51d4399938516d1510e41c888b2886168c2428c3ea8ef1d2c408931b28ea1d149c293bd168d51d66608b8118da0b049f0547387b2091c0db81bb0a6a0db426c82b50cd61a22a38c7350e662f22a37c6d3195551a693194690df22d82a36cbed1a2a51ae19a873528a151a637b9262a8cf09d41b65431867250c2a31cc5916de05cc45d54618e96518439a9462a8c34c749de8c3f18b2518463654658da6487aa31d31d177e) (q (ReplayFast.packedGroup 6 0x229433c55df89f6162c23655dd899e15b422455db809210849ed54bd80be0b54a5e82630fe61fd43d887c9012a002408c55d9934a268c9a555d782ae52ea042c083010a1b02aeac58d25dd574e0b0858d0b355746335844aaa9b139c0f280b4855b0ab4aa655cf89ca02d2ae6c1e9061e02caae5c0710152009c22455c983d251d2a59c0352965571e10f93c8ab8b00ec074807489f313e428286c0ab8711d4210845d086e213442c55c18e021e02ac2c321091a144cac294e2990f189c15f4c83ab82321c2ea85d7190557062e58c86ab7f188c2dd450f8bde06c493245098a12143c36055bd8ab25382addc0ed0972021405455b981f60d4408b55b785aa0262adac06f0a6956ce33e939aab6305842c68146ab5f011c3d1d4d90f4556b6016844ca733142c9cc55ab82124d72ad4c50d08d9569e150824b04c956962869324ab47054407c81ed296d568604480c4ab3f01f4059559d84564912acdc663112e2292accc0872595565e35c95969aff35e46ff8e4506aa35faacbc3052b020c0aacac4a701b2026aac9c34d02b2045aac8c1512b1f03e409d558d8f662102ac5c355266956263e48118ab0f0384ac2c07f0181560e06a807b0129560632b865d293135e6ac08d85069635e2ac0c34d06a2380aabfc7c7107d531e3e294c6aafb01fc062557b8faa04f2abcc7e70f9e04ea40ed25710390cae06d832aaaef01240228daaaaeb02f428c55738d4216a2ab8c6570cba552aab7c2b506012556367843512a955b6281949caad717cc29f85a4aad3195c32d856d089948ce034807101da03cc91955678cb2196c2c58470aacb4d3c04a55638982112aab0c0ed098a14daaafc6570cb255760338688a9d703b4a75555b9bbe375c1a88d74aab3195c32c80730d11555e447931f072d55560798534aaa7062c0c3802eaaa309541a254c582c25312aa7c42308994a960ae92a4aa9b093413b554b856a09eaaa4c34105960eaaaa3d3e50cfd551615a866e969b14a42938b4caa871b6c221866eaa831b8c182553f81e203cc20c553d9e2a461c16a91c6aa7706342f19306aa73038c9e44237809a012c11b5537832e23840cb95350765238639688e0aa6b1afc16582cd242d198621a8660a8cb12442dd45418a821cba2e8c1350ba25192471c65111c554ce201877caa630cd43a3885aaa5f00a414a552d827241ca470c5c3093a2382a95c6dd060554a623e84ecaa4f4bac0cb86bf076549fe32c927eaa4b1244964481781ae0ca404a934f102d548e1f38394aa43227445b551f913e222a330c661095e2194450551d856a09fa386c70d0e224c9c2bf522188b64882a8dc2bd07295466248849b0895545e09c845b214d545619f812106cd544e36d84d509ba03b43438074aa23111c2b9550f8a922232948c759252154369c2828b115a209c1c0550baa024d72a84d50915e6172c57c55098b8e1754585550783d25282a7ac05d00be0e24a7a811aaa0b033c0eb823ca90b0d44130528988e211b49449484aa070524a80c10d02161cbaa7fc45d0f8321743e054fd8d4a1acc26c44df8cfe1a22269c4df0d56135a25fc4d3097e1b02a7dc34105960ec2a7cc11729ef0e1ca7ac8310f95538623a84210232538421b54f389fe14c2a78c003012d49ee22684490db649eaa77c6670986112aa59d4b30f41146e35686bf09b50c86190851aa9db03cc29b54eb899214daa74c0ed0a69539ea6d8536a9cb04ec007828ca5af124496b54e38d4a1acc26d54e190aa1f32a6fc0710a69537635586bf05fd536e25c84cb0d8153664188388a9af159c39754d5a63622daa49c0e12925534e0f8947502321f1c3dd54d18cd61132a67c10f0e5d533607c8118a997094413d54c180b6017ca6054c980ba016c02f82610fee1f2c3da94c7822e002404a54bd80ba016c005800f297953162c78148a98715d42cd54c1889a112432f84a104c61fcc3d8809aa97f074c0ce54bd812a4b6c08c54bb81f60462a5cc05b00be0c3c03c828f01324d3c3fd54b791a252d63e894b38f8a0462a58c009012d52be02e805f04ca52b408f47ef8ff21fbaa56c7f70f9552ae1bb824b052152a62118f990d021132a50c0792941529e9a787b8a94b045c1e9813ca94701e405b54a1816a52843dc47dd81fe05dc09e87d30fb952869a78096a93f01ec04a81770fb61eb2a4ec07f01c2030aa4dc4970c46170aa4cc2b304f5525e0208074a92b19ac228549380fe02a2667c5d50b96333aa48c5530e5d334e29f853b19a5523e07f813aa8ff03440679138a8eb01f405a546981ba034c7b5546185820c62a2cc44d09b14cd61258260906b0bbc13c470387de0b049338835073104ce0e981330116177c2f2870328b21e143a08cdf170a33b4a41813911e64c9c99a545983a604cc04587030bc6179430d946911ea21b4a3f470383a604cc04585e30bbe17942d794610b8a34646708cab170e1ccc36983f5291e2fb419a870319de516429d81390e8e21ec44188730f32209c2af8767069a0dfa381c6d3170e186c663943f28ea21a421a87991a1e505458e88150d021c0aa47c1330bca518468c85df19c21ccc0e983c70116171419d948f19de516429d887b10e6157c08a8366a91f27bc4f6944ca8ff1e14a3f8cc4a91b14ec2af548b82be052aa44c0e3018d39de08b83d38f8a1f42099c13328c2) (ReplayFast.packedGroup 6 0x502c360961b0942509c04b8fd90f5a1edcb22929f0cfa42041259555211a0b542b894bcac8b138427d84ff215a59fc7a1561b8d06414403d808300ba016cb11961b09c213ec27f90ad1e8607c405a87bb0f8e52ec2b88fd8ac4b0adc990561b8a5e020aa05c083096a13d42974683810636946d0868328163f62afec08f011a1b022b5c56b0e5d52f621181fb298241e2a05c10308460144020857102ca11242cd812f096a130c2c3872f295e0cf4b3986c0a73713042b696228d071a0ca5e8ecb010607ec83c842300a201046d28da1295e502ca7786c1011a00bc12482c52bba423416a939b2991577607995b3856e0cc2ad0c0f10a6d52f604184b509ea59f2a57c67b09fa11baa13c05100ba59d43e487b32c7a3d0c07384ff2b41502e6d28da102211a0e04180ed098a06bc0d090ab20ce14cc27d863d2159020e0fd9079084601440208da51b42020cb11844b0aaa15c4a6b865f1fb21a0c08794271d960204a05802ea84f369485484231b42020cb1194d70d06043c2b690ab0ae23f6422586670cbe15540fd907900a2010402e805b0952502ca5e802f211a023c043808d056e4d2c7a186c120ce19b433d90ad0b163e62341d0a90106588c2b690ab0ae23f642aa805d00b6414407d81190f921ecc341961b1d951a0e0fd90790106588c2aa8da508463684225865f0ae23f642b690512816017407d81190f861edc33380510082016c341802f010a01fc33d8f431f3211bc2c584e1215a07c4a3a540b849252bc9cdc35121351a0e02e8fd920a203ec08c87c90fea41e401480232736589484d90810b2b0d44ad34083884607ec83c8051008236946d085952bba134434185550ae2535c041802301ee04449cd962703954e6e8288fd900ba017c03882b1056e420484d908d04960d4408d87c30f961edc3fc94d906e2428c0e592891e86084c060528980b6017c187807d051e02dc33884e108dd020e02892890106502a944c59325111a0eaa7859500a21a0c83386872c4d1a0e85484230b2a577432390aa8b2b42a42ca856d2952162c31f90ac8b2b108c0fd907900a201046d28da129c6146c2ca84d72a9e595cb228493273656cc2c3868321021cbc125942702ca4a4c09795d1867a00baa13cecb03f641e421180510082530416a908d26960742336c4e703ca52822cac1fb1d9641e402085711fb21554250805d00b6426c1a8811f0f921eccb1e809b1e860b5484680e5056e166493b41fb884601440208da51b4259ec0fd95d10cd60ad4a6894d70ada0944afe94e30a3609e496786e30d8107ee21194d12cee108c3368da51b4207eca1384f5088e0ad42ca8688a84f59ecb3e929f03f6108c3368da51b4212d42cac42300a2010415a867b0d82093cafe802e83f7108c336967b004a509c99981fb05920c0c07982b30b2a57b2336c4c30cda112a0fdc1fb088e537c13c5427acf63b2c02d8da51b42138427e84fb09fe13d436090ad1e86023482881f12cf252820fdc4232bbe42b4b3d8ecb00a2010402e805b1b4a3684b11844b0aaa15c43368fd92cfa138427e84ff09ea3d0c3608079284e093cb3a81fb0f8602343db90512cff07c405a542780ba016c16882c5284e59d2b3ed6230ae215b429880f103a107ee028805d00b636946d084e109fa13fc27a86c11e86093c03c96750f861edc05a81fb03e20b3c85183a720a159ee21194d100a201046d28da12ba219ac15a95fd29ae094413c80a1005d59e6250967788465742b3ad4bb0232414407b9673811a00bab38c02d04f159be187908105aa41e49c9c24d272559b6281966b81ce14c2b34c03f098203c485284752bf2429a9a2c15f2689599e19c838126760e52442c7591109599619e833f25cd598e2f68770a5034f1c940966183120614965565f81ca4912257c47d095d595eb2b8448acbb0f7c3b7565b8dde0c62b2cc6d90ee1595e28d927aacab16fc2e085490c6d594e19d83c306cd59461368258ac9f4f2c26d44d789ae136c36d954eac9b196c32b844cac97038c99256498a9218742dd4fc58c3e3f12b23c6250efd52d607c94b4abf711e421084e32bf553360a894cc8a1f143c2285645a666108c93d5643a69e5862b20c4c5015158fe254963d80f258f291dc6db247558f60668096ac770ba4360561789c6585ab1cc7c9022d58de01c84790f4d573e03e95ceac6b1284b0c5633841a0302b18c1ef2b9d55b6113956cac5f2174030536580f603649b2961cac5b0d441c654cf822e0c1e3e5883107190bf617e86ad060d044608894ceac5701e4219c05b269e1f1404b8433023158a627f8534abfb008c00e8015005200aca68866b0a8a57f413d562782ce5712b12c67d053155e6abc823cac47108c2245621898a14c2b0fc1670b35587606c84a7012d586e254961980f6025aae0c6272b81585e23b845cac2b177cb09c5430b815846071960f8a06031aac7c8310fad52d60a894b52b1d583606684a709ce5282b05c207244d582631c91c6ac0f01e406680b4ac0b025c2508536ac07140cb00c0e70a6957fe3f4823cabfb0cfc39755fb8af21172afcc2b524ed57de0808148abeb150c2de55f386764a3aaf8c015003a01d2af7c251068957b6009801b00e9575610e95d4a98f4d3ca6355eb8956025aaf4c04503aa4c0aaf3d5012b6157960788530abc7109422555e19196))) (q (ReplayFast.packedGroup 6 0xce4a06557d8dfa551a041c15901054d160269344aa9b0564adc554381a6573aa77c0d32a99534e150958aa983055c08c54a1819a5282a42c2a929094f3e2aa93ce826717c4099543f8c0650fa219c2b5086552fe1f19662a97b125cadf533585424cd2919c6a7246552e63539596a95f0884ad248e38de6238aa51c0cd294520d61598834a8ff034ca3f546981be51a2a2bc6c728ad23460a888d091771d4445d542181c255f2945c03f2515503615e83ed07293eae0ee81e11f554cc619f95d0a65f4b3c997818507614ab6053865709224ab426e86c1030e062c2219330a513183ca10423f848208fc03a50a784ea230caa182c9058a00bc852c33f02420daa6d2c4910bc616fa341c83d0735143e159827689eb039c28184b584424c92219c66b04f5001e01c88490f4a001c21b441f81ca4f22046c6b50d7e1472041c351023d014e0468083214a014c8288475214e107c0d29067096a162c2d884730c6218bc33d82230ef9107e04190a508f242a404690ab0a6a03c4287408d8106429423a90a708f242a427d90ad011a190c833408d8106429423c90a908ea429c27d90ad00a6414431d81a52155015625594a080a7020c8528475214e11e485480531fb2015493c90ad011a06dc341408da0ce020c8528479215211d4853805524f212d202ac0531fb205a404190a508ea429c23c90a901e203b402a858b24b615bc0e640558106429423c90a901e212d4833405380a603ec04190a508f242a402e805b01e203b407390671d963d0c0eb962b2bfd014e04190a508f242a402d805320ce01543e187c90f6e1ecc0468531094258643248ecb099242aa046c083214a11d485384792152016c27f964500fa3d0a02ac05320ce020c85284792152575c2ac90ab00aa53ac76540558106429407d805d08ea429c23c90a900b601ec21987b909e9014e04190a508ea429c23c90a902ce369485580531e8613fc04685310f9259a402a907880a7020c852816708ea429c02884792152016c03e805300ea589c01f8ecb20f201543e187c90f6e1eccb228097094214c202ac05d2b72426a029c0fb0106429423a90a700ba0ad415882b720f2426c840908d06a2092cb1c807d00aa014c3ff87bd0f26107c9444da58106429407d8475214e11e4854805d00b6156408c87c30f921edc0468f4300fa13d6b228534811b1ecc04190a508ea429c23c90a900b613fc29884a12c3255f476540838106429c23b90a909ea03c402e8da50aaa023482885711fb203ec08c87c90f66016cab085372c6a3b2a27ac08d1b4a15b427a4da58106429c23b90a9011a414402e805b00be36946d0940d20ce059c078909b2ac214dc76584a1098201ec04b87b1105a073c949812f284f0d1c1c6540d8106429c23b90a9011a414402e940d284e3b2c94a81d303b6075c8568f432953140c23f54278106429c23b95612151503604190a708ee42a4a0695611d955036a0687e9269e02348288083214e11dc854805b00f65812a06c7e9269e1f9c3db808d20a2020c85384772152016c07980ed01ce42347658f432b0659bca05c1d72b3d07ee35286b505fd023604685550ace15c47ec81fb20f2017402f909b06a249ee183811e91370084225450f8c92419a261c257059d07ee04190a708ee42a4ab0866b1d960ad402e805b00be36946d0872f21360944a658279068e0b44a63882b0719023604190a708ee42a402d808d2ac219ac15a94d1292a3b2c010802b005a1284260827905a20ea404d87b1105a07ea1d4c16701e2525a046c083214e11dc854808d08a2130c85596590752320a261c1a520ce143c2d884b58c8642b21d4c53724b648fc297408da0f2020c85384772152128426284c1011a11340158ecb0106429c23b90a900ba016c02f84b50f6220b40fd819f1fb258b484d41fb80ba017c0e88165025e0d1c1c6909a811b020c8538477215213048558443011a226c31d90ac811b020c8538477215213042628da51b42044439781fb0886020c8538477215213040208da51b420ea426195550a0249ec91f808d04ae166c032802e8987110c04190a708ee42a42628ecb20f2010484682d5298209241259081009e554a1d4c4430106429c23b90a90982596485584c51d9641e41d49555211a0bf416a95088753020c85384772152131476584a100b636946d084e10a02140c93d8f43011a0ea4a5f94a0896b026c16882d52bba42320fdc5910b360594a5440839b4a3684211808303f6155422484b50986502c8289427281952a60b381d0a81b108c0288041295e1b0439781112819509e2c394a8a817016c041842303f6155422484c51d9601ec25080970f5a1edcb22929f0d02553a341c63b215513d62b881ca83f7020c27a81fb1d9603b4b1041fb89ea4a7c33e90810ce2509c12480250846020ca7794af03f641e46d28da12816586c36084a1058a577484682d529723d0c07380c489eb509c0128423010653bca57868320a207ec83c805b1b4a368427084fb09fe13d48568f430d8207c403e82c528ea57743dc908d269e52f4765961b094256daa5ec0ed2c81509e211808329de52bc341905100a2010402e805b1b4a3684a138ecb01da13140429623005e14cc07b812309c213ec27f8fd9215a534c7a154278846020ca7794af0d0641440fd90790082016c6d28da100f6) (q (ReplayFast.packedGroup 6 0x31ea5d5c529175549562ee92428c1b5dcc3069254aeef10c42b948f9a63e23e441d879b0a7e18243bb86970b5502be2fb80aeaeeb15d43ee57738dee18343bb46138dee184c3bb577185c60bc4360576fa5361072bb6c1032cd122e63278435117126c619189b0aed71b6c967976b005d54ae163952a8c3302c430c8fb8aed7110c26a5721ae425bf2bb4c2c12ea15d9e19c839cae1f05a437f94fb2e1d5ad619c874f02e65d34b5a9572aea30e5498b8766ae6f182cba852adae6e4ab2219c2c508650d6640f8358ae13178cb84576588d219fa976c3af0d6a4bb2bb1c53529c5513e1fa8651289d5d860c6944480df01bc198575f88ca10babaec04d009608b2badc8f30eed50be47288df119a4bdca175759aa02053233cc67910fd5d5e45d9353a6a64e12a27c28b289d55ceab9839caeab0f540c083aead2311f4b48575385620a6aba8c3eb06721d4429e81732e9a16acba7c6a10d36497446d5527832e187c4709526ae9b0fac19c81732d555d2e362832328da4dd69ba9396903b0c7c20d45e18dbe17821adc337057a097c1cd881d06b54ec630893b129055d2646697479112168a9b7c55f26de168aba2d25711315ace0b9875128f25aac41b96b30b555d0e37d847d0f3d233e1dd88cf11ad5b6e24296daae831df43bf87010c615cfe91f81a524795cf635a8302ae77178ca325739888610ba0c5c18b093a170ab5ec6512d795cde35a92f8a86b1204a1a56f1878e5bc2b9ac33705820e6ab24c4912c915cce95281c6ac57178cb15434982e620cc1a45731824e0db2b97c6c511395cb692b9476ae57072c0e8808103395ca61578330ae4f0af41f7832327c10d261f78348ae4b060cb8e5723adfa060cb90c6b32e2d5c7e24b86230b7d5c7630f817a919f4c5c46752df8ca21bcc96f571b86ba1cbab8cc5bb0362170ab8bc5490c3a170ab8ad6490d665bf2b89c03f007a0daa0a3c15d028d5c4623586ff2a8d5c3e2359546a5c3194437a828b25c15c363cd88b2a75318349d445e18bc21dc2b85d2d5285d495692a9390813301e40668098ae13029c0e657078336066496557058c3a1dfab81c621057d5c06315877eadff060431854bf8dbe52fa90ec18d24395bf630e877aa5db18ac97656fb8c4a5be60c18da4ad2720f4a315281ad264f828accfb7216607748ac426b87c20cec1639281118609ac9974e7781f2054473b56f788d2551ab76c5c72dd95bd623e86fb24b34964257533f8f1e054499f56f3808200fc33756f183020eb2b77c407249d5bb62fa93a8add7116cae756e98922136ab73c33f2dcb1adc39756d986721cccb6c53c586764e8c9e2433f867a0cfab71d3310e5d5b8629d96b0adb314ecb6c56df8b9e518ab31c5cf2cc54f1619d93c4896710d425956dd83d23f2ab6dc6fb11395b663a3925eadaf013c028867eadab1afc18056d3851a1ffc3ea56d18b9e5b3e30793a8ad4b14f4b5256cd8516231273bce7702755ac632896b0ad9720043ca56c9805600b49bd45618a4612ba259c5610966045404981c6ad8f1cdc44f88aead8b127424d9331005e09ac1b256c3a636238a28dc0a70a364be245cc55b10f222e2b60c83d07315afe2a4872ead7b1bcc3cf44b38b9a12cab5dc02d088658d2b5cc6a107355ade22684d28d071a0cb3d56b5906e16a4b59c69b11995ac63a188ccad5f0c5c95fd2bf0ced581619e9604ad5b4dcc9f056ab8ea2222444788cd263e1a741ce56a9a54a0722b3dc5cd2cf54f0e22d93c311c55a9e04e81ccad4b12142d45605858a5812b20d64103395a8e01f803b05f95a860ce810303a15a7e22493ec993f1b243628c9ead3b00ac0ce569b82220672332c5cd0cc95a6607580a8ad2f5a4c9d45695a27a43240f69062ad274b5440656918dae2272b47cf6f20ce07dc8a9568d9ef241c40fb916ea143428485681e51e8542860f081dd1f653eae7d5914920ca07dc7b64fab9f5642840f28f40ad173f3c80181f71e515a267798e9f03ee3b0a2bbc3cb0aed5a1e30788b2ad0b079479f5683a3b6078484b56818d961452a9ad53511c20ec2b3fca8f14860a2c51046658e6e10d4332967b8a7a59eab3ec0b11f3559ee24085a8acf3216c44c4665aa3e1992227c6a50d661352212c425089d45467d8915103ba42aab3bc4492c6959d62128448ace7075489d566f83a259a60b2812e88d30144234802ea7a71ad435c86bf27a5598e29e85a8acaf01340258234885b10b42a943a38e5a0e8c2e05645a6ba1642b20c0270aa558e63a7853d119558d6337954504ed19e698d8678a5eb204441241478202051a969c6cd0e62198a19fc72d067e4b4c2e1488586764bd40cc8549259622122a8d6312aa616f42df8551093a00bab18c54f093616eab15c491014e588637184dcac3700b4215957cac0b09ac12c55f386764f1aa21c48528864f829c1c28b27064e12af4c2bb272d5266371954129320c0aaf0c6ef0df23382aedc1830b8557465e284811759566e362959b2709546e19b83b72a35513e37d944eab9f1944af055cd82a657a2a73c0ed29cd359e3ac8d66ab7f055cb1555b788ea576aa7cc15929f14f0e30793c2a7471d649d153a780a24e9a930c6c924c1429e1f090a680ab033402a466d81aa19b2ad2c7592be5565e0699630ab1701f4ae65507819a541aa82c15b2a0954363a2950ca81b) (ReplayFast.packedGroup 6 0x164c2ee897112e614fc91055f98f0e25f2975c6fd2dad494e3c38c6491c314fc45588810af9237601f95f8823705641c6882b0f8a1fc408d800f04c9066e2fe85f719c90666c139725303a06640cd88dd0bfa33b246ec3d5031a17c42fe89b9137654d20ccc199033734644f789ed11b906662f888e10c0a125c975923d033224240cd890b259615243ab92530e5d23862f898310c02065c2a4899f13422382c18c6050c0229aac17c04d00a21642c16c9a1133e00ba929d64500a2494ac0ed8272e4a1e14c0e53eba7d61e82929c34124a65912c0ec5f113de27b4c0e4fc19f8202d2b92d82718ea5c94c14c78518e55c96c138c750bfa181462c972514a5609ec1384053052294c2ff860318b2321c61f582b8cb611ba470c8e12dc960a620198278be21dfac12c4a909ce5282c11c629046160861bb8290a8bb0404a2e581f878e54eac0ec18d078e54d2b51c5d32d45606e39b85d311714bd698792f50639081619c8204b033086cad55817a76a3f22b58c53f2d6160162f481d0a8771bd4c0252e987d650ea47cc5430bbe5f3a34cc7010a391826304853f11f24ba41ce88f10d321ddac0ac20d0835604e39f86170eed4ade3a192b6b023495c9bc56e38eae1adc24e96e2adcb1d5cb7285c2adcf1d5c2a4861d2dce5c5ac07c73d0eed4eee29e93bab01b183c2d3572f8c9e5cbac05c09f09b9497e38d870f0e2a1c7492f580991ce601e44f946c885319fc214846cb00b0fa49bc828b26e60c5abd2c61d2f49600e15a827885970d0416583b29f43075c7d058019fb2077479657ff9f42077484d4e0584be3812bfec7170eed4ade37992b6aff70604a224445888a58d2927c401249d5fe6040802e9f1f0a2c7c756bf8eae5afabfbc6f30ca21ea495e88e2afeb00fc01e8368aaeb14b4aba5317a62e0e6ab67c6310ef54e369958d12a4b3193c92c432b8ea20caa933c17328ee1c7c2d248b1864654222d5c89f25a5149629f81730b550cae3078173090a5f4441c888b065651e211dc6030475145632786cf11624e3211dc3ef02e612143ef823b1072222cb67432b8e3e16aa11dc23b01621bec24283ef05821d44327881110da5f4428a93e1063a4a2436282a30a4a0caa3efc173090a499c3ef92d5246a5b3e2d5871f0905317e05896cf0c1e317abf9c1a5083914563278514afe30f6420e57ef86462c7abf6c4d5038a1362bf5c2d506555fa640892baac970824b25530185c2035c16d45158da214521c3d301070d5f9e37586f916d15f9690381e31f953f1624885e31f895f8e2fc93b2a34f47147d8830f234d5f4616096daa6ff4dfc2e7921ead575aac2d55259886a1b3c2e99258ae6f1d1cb9b57cb8e821dda957c5c728c5156e29d855a9483060c446489d8e9a1bdc23e889d107223d45208394a4b3148492c46798fea20ba2c1c6790b0549763a6833924ba4abab43c6c50b8e10d424088b30a524db2b23c5f92849547e29d943d8ea20ce409c87472879081609c8204a7871d0c9e1445788ae5a1a940d6c3111512ce29e84b288cf119caa34c6f8662106a636c4052c8d13c637780b11362149c2784a7382e629ca633d2812da1317e445886d28a9315e01a80390ac5115e22b9288989728841918a0894a35f444ac85ed0bca2942617c52108fa228a528cc2f14a231bc6258c5f276622d46334c3d9166547ca154a5198da294430185ff0c0a30f4be58c56afc3178c91f57cf892e18842dd4c6faf9e597463757dfabfa5a6abeed2db29995f660848c71810e0672636d7d90d4a31b43c38c712fb710143be57d9a59a5f42bebc62d057d5f562a1949b8306526abe9c18326115f4663797cf8f1231b2be6c3350e76232abe5cc8718e15f26315877aaf8f094c14a44f390da13caa72c7d30ffa53929e6c079016548763a7930d0a7e4f3246ec8dd0bca4872be2c6e3058e0f4446180a7088e09b499784dc86b350541de825f06b22392be1c18d24795f0629f8607272152f62a194bcaf7f4a6408f57bd81f252cabc4c48111395aee36d96baac230854b08559780fa565aac5c0d12b15184e39f8612a71f178c9c7542b8e6e50aab78c4012de122be39b88ae993f1b1c64f546d8da251b246ec5e507aa0634bc488dcaf7749dc03a804b064156be01b95aead471b3cb5157b985824ac49bc57b7901e0c5a511c3eb14455ed61f49750af6703247e457b183761072bd7d32310754c1607d807b02ae05dc98292948d1714f42e7942f0ece1a2c34788cd111248a2bd6c53d0b9e5ad2bd5c3eb07d2288abd4c2c12d5a4de2bd3c2b506d95e962a4973aadf70a145ed96fb14655e8e1db8b1eaf430cc420e579f85661072bcec52b26055e6e1f5839caf330ce41f581d507395e5e1f48a1e8db31b64b7956a3886a5e5a956d6a30eae178c956525988fa4962bcbc521095d5e562e98cac99e70fa459849c199e627044e18bd7214e2c1a458c47d116113c62789793a646204abc8c79d06395e3e3aa950b0b215406a808144ae031014b8056b587d65ad29bcc33926f15e360568bb8a94b03e4a52578b85820e52bc4c6ab0ee15c962f29724af0f17dc6805467825a519a974d23525aa4ba205ec0bd01e95e163648ae6af07149c65455298a4254a2bc0c5cb0bae2b82bbfc5df2be95df61918b7ca5d34ba42d5577b8486060c0e557798d661372bb9c5270a52))))) (q (q (q (ReplayFast.packedGroup 6 0x64432c829d061237ec1d5838f07d224fc67943098cba0b0c32b892304fa30740c883711bfe225c32c8961061230740c883e70d721cacc2f828b07662794c2b43ab8756196432e829d0586195c491827d183a06446fd83c719e6355c12f8ad88757196432e829d12460b0c9788c1d03220f9c35c872b0756369cc2e8e1c9247195c32c9337058655c435c86a71245355e99e8c6a8613064460e83091aae5eac52b4d578322307418483eb07ea2d2a491c3dd05fd0c260c883e70d721cac1844897927e2cc2161c65d0cae4d9c16183d730050b0e32c865d053a1ae40c883e7058630749b8837106e6366c9b388971246385460e819107ce0fa41fa831114ae60546ab489784b64bc460e81910cae1964acc889707d231dc5288c6b18ea1cc4acd5371a6ce1ae40c883e70586196432e829d183a3864c2f9371112e56629b8c6590cba0a7470c896130714d9e39583d906c94bc635392cc983b619c0c883e7082a0ed460e8b3aa5231e246124c1d8cae30743538c230f123094917947d159225cc5cc41918cae064460e986725224bc491783db07922b245cc974517f54bc60c88c2503221e2461152918cae307435c872b0d4e19643b68c250d120ad417f836515924dc45cc4e5b9b2e07a46a84de5807a197432d8087020600ba6d0c6c70d9a343a1c2c1730bf2172ca0d4191870a0f740c84d798672358615e975083230644552865716fe0e141e383d916965d1459849e7a4ae4b1249fcb7f04be2a921c2c191127e396c72289e70e5635e46d083852fea0d9ca2e810103a6083c11292cb1bca358403b815b1c8f033c70fce0501650e161c28b309b8705649784d799c8a196432e83771af10e1632c865d070a35e614e8e1c870b39141c283470cae19741bb8da11c3e370c039815d04f635e270fc3471c8a0404ab88d789b8705140e9821b041e08946e18de51ac2033cacf8e058f6e2fa63f3823c93cf01340278be8927f279c0c898350d721cac5c48b3107722d2c49f83b09b4f4d9c63b97a317dd279e0c889238e560d9432e86573006225e917985a8323196432e829d0d721cac0c8889713ce0f1c70e841d07623854353938b0342248c16b8d2c93cf064414583c70cb227944b0984c912f064432c889712c20a2c4f289e70816613244bc6590cba0a7470f840b081e4a420c8c1910cb2197414e985d1c3e196432e829d30ba369c1da840d1bb21964528865718d61a9c9c288a5112e1e647028c77245e51f456c946d1751381639886cd3091369e353876d1a1731dc3c48c7497d336841bb8e1c93cf196432b8d0b0d721cac32e82c3078a2fa458c827d1c09064616083390cb2197414e865730d20ed4bc5883926364e1468589e71a2e1cc436697510322387c20686491bb1279e353922f28fa61920c8c65913ca195c68589e705820ce41c786b70e52197432d87310d9a5d442e2981d0b764a1c0c895d50812369c1bb8e46b03b1964c0e5869871e618cc33c6590cae4cdac32c6570cb2342c58c974517d1618e20e841530c3090c204585f87d26176528828b1695616e5c398598f122e22ab1c6570cb6558a4b0c96113ce0a2c4a05857831e064c96554c19a1e53045f6584d8d721cacc264cf399e62ea2c2acc2517320ee45fd480990120b82ba2d46d2e8a546aaccc6570cba5662c29ce0b1a56129c70358519a6e12a473d584f9bb60b4c6f25367a6ce0ef41dd8ba8acc334d472f84a71ccd24fe49f89412cc136e66938ddb05aa375a491c925124659826cacd951a9a07746dc4297855e0a5ac26d6610761612e71d8e0f05aa34fac06c485301961263248766b08f131422558458cb2196c2c78470b08717542eb8c88b08315c4b265371877a4dc2c1fc1b3033e4e7ac1ec743243960ee2e48d04b0731cacbfa86b90cae1a9c32e83d906ca5454c0192cb013a0c0ac1bc323171160d6353876cab5f035cad7583386a253e2c18c72b26d1609e2e585d71931602e35b86a7301560762e58cfeae970ad446e84deadaf197432d96d6ab63089cad8572587ae09e2b89c6a7037206ec3b853358376135233cc6570cb2260a1c4c3890cf24cd2b6bd553250d5a060d48123037e4e7aafcc6570cba0bb4accc2b304f1530612f8b1ca8cb0024a6052918cb2195c99b841ca4430424acc52138cae19641588688930701c4344497385765d2a4b6d713252125a606a896582ae08f2401c803101924ae435936b11c5246e90a8fcb09ca484a481c77300c601440258903064214dc028804b123625b2481c96d12d225943b98063009625f429a85271f921dfc202892b0162240a4b2c5f50c0225cc4b2898292e31524a3249658ee6018c028804b25d629444be869912d214d4293894d12e217ec22d9210929b1524c174699892e1a6248dc701091a14723b9d81d123625a4032806300a2008402595f9129a25cc30d84970b365a042a185dd089614dc2b985c10a2e06a43528772929b25f448d89690be248844b8968112ca4c3444493270f0e260c3168903284a2532b40c0650512166a910c97d123648844b455f992fa4f5c2f5891b12d201942cd92218c4e1e1c4c1491b923625b6afc898292375b5cb92898127ae17c403292eb14a21944910897d0b3625b430e8973245e1d3c24296ed1256246cb40888ab03b2604b92c78912f95b5e03395f913064bac34452218de6) (ReplayFast.packedGroup 6 0x1adc35c872b0cae19749ea81a12e2606e40d9980307620dac7338d8b183a382a6b1cd6324261f1c32d8657089a155470c98411af6020cc1895711bf5358e3e3830f0cb6195c22685550cb21a2499b82b51c5637f404198411af934de32b86590cb637bc49f844b1a4e128403c80cd012e1eb43db80b72426376418793371bb5333e0028645199e55a46f94ccf8c8a333c0024cdd87761d9a667c6b708a61abc055851f0a2e195c32d8ccf089627942f4964c999f1adc35c872b034206ecb8981b903660ec47368d8f06264f541b386570cba09f47078c1d86aa2e765ce8bc107762ab24f2c6b70cae1a9c32d84db08950c260918308927f195c32d9846907f3a442728e889063057cb0543c1809a04244f2421789ce13ac742400f992e30cc0b98a60800b00146f38217078216346d4800f2669001610b83c10b1a36a40078e7d000a361c35b8729033e17042c983b28fff5e0457343b38d6e1a9c1d94773999e33742e38cfc842f00146c381650b36557c0028d87024600146c38217028e36a40078e7d078219243228de71cf6584418443b3836606d426e87711905003e0028d87035606dc6e28de70ffe003a10bc0051b0e085c0aec15d2bed085e6d483b3042e37121d9c3c1000a361c01e810305ee05fc11192cb1ac639cc0278e2107660dec494421790620f040028d87007a1adc35c872b0d4e05a441f81b7036606d410a82171cfa137472f83b10ee239cc641839102461dcc9cf4917809650a241fcde703a64cd4007c153000a361c0e181c11cbe34dc06a800f2b064d3caff483183a600146c3859d0306371494380ff038606dc0e08e5f1bce34dc06a800f293d2066a6f86888fff00146c381d503ba371417b8d62851b05541bb828d07161ffc41747f5820256c23f5c6a70ed50f0674083c11cfa00146c386a70fea1fac3b847f58d6e1a9c1e0881909ba34dc7408e7d0fea37142cf87290b7600146c386570cba320c096883104fa381c31e8de7036a397c16c9781161520c61e080051b0e04b473e88191d0252e43f5c1b50fd5206674083c11cfa00146c381b30fd51fd60028d87078239f4740819f0fd718f46f343c19d0200146c381b70c86379a17bc04b1bc9098632c865b08e1003e16882d905ae381cacc8e30800b0014724811505560aa471889611c0d00161e08e7b1c9205640028da901f2098469b82f7022e1f2400787f510610bde72486570cba0d1c1a8834d1c0e397c17b827c84c300146d480f9078239ec724815901b2003c41f8116801f03e40228e7b1c92056401a86590cb61f0c3e487cf0f4e11dc73c84710aea04fc1bb92131c4100161e08e7b1c92056401a804d0fd620643e48917000a358c02187a1269e1fc449f8e0706a2553408b8dc501ee003c13089e51a6e58f416c98511b36397a4f2c65d0cb600ecbfc493f878239ec48b80350fd639240ac80051ac6010c3d0934f10321f2402681150e56197432d803f2ae20d1c1b3811701ee03ec0178dc5010234dc6ff963c800b20643e4804d1c9205640028e07007e48846e280fb022e0d1cab8400590321f2449f8e31078239ec48b87eb009a39240ac803506a2553408b8dc5000a003c91087a100761fc469b82d504c124fe0268e4902b204544b08e0706a2553408b8dc501ee396c91049178196034c06c80dd1ac634dc6f3807f2c6520661e08e7b0fea2064418c0df127e20c47184819806a0f0473d87eb1c9205643d3804913c91fae23b89e487830f046e280fb1c9220641a387eb02b2533a418c2971c4120661e08dc501f639240ac8819022e1f2c41887eb1c9205641c6491380f6035c04a4819903239221e0ce490782379c489834d0346397a489c3c11bce045435b87290e561a9c32e865b183a34dc70e8e0706d2370c72f94b905b2245c48981a52aa639f42b984dd15662abc2e68aaa9c3b0f046f38c1d022a1ae432b86a70cba258470e827d03460c0a70ec72b022a0d9c6e1c3c11c3930761e081a11bcd0f067248159022a0f0406d80d5019e38c469b8d6312c200ec0d6804b09ea48846bf8e811b5230740f094a4878339243f583c1107f0d1c40cc3512ae2381a3f5c6570cb20a7c34443c19c9205643f5823d03a6370c3d8883f103248cc1e0841f1ac607940ee8e812baa36a21e0c1150e560da47038e4902b21ca47189371122a34dc0d781ad1cfa15cc72f82d3078217545574915806a0b5404a94c7122a002ca6487a0a6e31ae43538301035a0bfa919c1150cae19744b08e3126e209f494e82d124663884194830f2792358a9b8c1151c921cac32b865d06ce4dc4a7c8009035a34dc04a82d130054dc632b86590cba49b471083771b5204240a280732e49370e6e18e488fd739240ac81150fd620b49b38e0712c238c415594272ae14d9e3f5882d267b0564154962ca66b192473e52f189c2117272dc06b0432051270ec1a31bcd38563c28b84924703ec4914dffb0a2366e0d88e7c927f39ec32b865d01be034c06c80dd1c62358c69b8de7037220d449f8e5f1c0e0b44a694d578efa064260ec5750cb2196c2bc84711cf12796c228e7892c31cacafc83672b0124fe35b86a7266a524a491c157022d0a3615283770519225e0bf92ca8767196432e8315053a38821d5c0cf01b63562184c03d307d0b0e72d81d503ae35220c8c65d0586195c491827d183a)) (q (ReplayFast.packedGroup 6 0xc2639486b70376170400084310ae65c4c0b3829700ae351c6b68d4d01f21564641859b094215d4a7095a31ac90a5e01d865d0cb6245a08ec11d01b20a5c06b98671c6d0a5e06585350002619c08e80d7019a35641e08e330842367414b816700b61ca427085030b2238fc2cd85790aaa1174ae1885909561f1471d94cd0ade35f214bc11d01ae0014130d8671bb5047608e8d3900a234840028d2700ae000421886b70e52196432d8261007a06dc0cf8d3f0b8234941d981232ace4b2c6a1847100ee167c0f6977484c3047469c82612ace350a130cd1f023a34e469080051a4e015c000872b0cae196432e865b0be209842ba846f057e064414b85591a7e06940de8d251a6a0d9c0f694b9294a09f41aa8d2a852f347c07c94cd0f861f3c302813c823b3484000872908a610846b88d1f01f204742f885790b220a5c18487811a3a07dc27582168f030014a9c8d2686130a5c2bc85f100021084394872b1a4a5b940f682170bea29e214bc5790be200042108453000a349c35781d3042e0c2468e82130f0218040c8411d9ae2348408e8d3b01be34bc14b8d2d1a3e03e40028d2700b210444b08d311afe279208ecd43000a349c08e8d1d042a032cb074d719a42001469380cb000210c435b86a702c6366c2ba85791a8635c468e80d31a76166c2b784dd0a6d35c62ba80051a4e032c35b872905ee35c410a8d3b036e037c2e08d2f1b1218ca6cdcd9b1a76001469381b70c8a34fa6cdcd9b1a3a0476068811c9b37001469380010842348406582f71a4a03fc6cd821709c206dc00084310d6e1a9c26e95e49b370bdc69281d303da583c6a14d71878234e42bc8d43127f140c29a421780ae016c10b43c189fe0f0221bc741067218221e0c6593055085e10b813c800b619c00243ab88421172189c00d086d04eeb69813a842f1f54427845c800b036c06e87290e560eac10b8e37009601fc01d92cb000a04c41898e3b035e0704089431381b6085c1d580dd1c6e032c03f863d1c7e140c06240059b3a55b43218e3e8003001400098670626085c49f8d70862736dc0029569000259342aa83130942366c6e28d3f1b56374435386b709b60f040ab92950c863a5427a95d51ada07746d84dc5800a24fc00095691b6e192c7464dc38cae197414f82a704f6383a1e0c7e9000a59342aa8d9b00021f14aeb9569062612846e194cd1b8a24fc6e483c11b5a191c6d84dc9800a55a40008dcd0c8e37426e2c0052ad2000469f8d251a4218f4aea8d429b874d3c3e29465012d35c6c33800101ba036c71b4d659aca559c6b84db78c9200026d5c0d52bae36a696d96189b370014ab49841000219246c74d87856e01d26b4c4770f4d357607295c69aab03eca594915a52e026a10bc0db01aa34ba05bc6330a2500060008005016e245410b436386c655c248ac93f30ce24546938ddb01ae195c32d844b094259342aa98411aea377c0ac809b0f621f1c08f83472ae2556a48ac6570cba0b44c018db8842f37bcab486451be502de00295690626593435786b70d4e196410b80b709b6164c0748f990a2e144c03f82150181085eab4984130ce24fcb26855500821ae439586570d4e19642c9955f0d12484cb6b829f056a0da418082172c222454106948a922b24546db863b1b61245648a8d551ca218ec72a4d558d5e1dec0c88d550f0e066a6aac37702aa36446a18e3f1c220d4407c94f52b5d2456712863b1c51085e6a38d1d1aba35646aa815901060d4406b92db122902de353956906261adc26d94211ad219146b64001800a000405b80052c9a00146c382169b131abc207877c907f0a8c16b830f102d085e32c84e1253e085c41f86b70cae1a9c32d95690896136c0d087290d6e170412184e12755361e2708d5781e214d269bc3772969333e0a894a4983b03e44f2c37729f10c2669c84eb1a8502de32c84e1253e37ac27284eb1bde37dc32b865b0896128449f8d272c7a1ec43e3964d0aaa558cc208d7503925334aea8d968003001432b86590cb6000405b8deb253e112c2508309127e13ec6938df7294207dcc228d968613196494f80ab0d5e1adc60e40b7800a195c32d89e5127e593422584a1199e34e406680792c7a1eb43db80b70f621f1ca508555015634dc6d5804d061236246ab8e75081a392c7318159069a047a69bd63d0f621f1ca8394cd1b92067c6c44ccfac9a19642c98f98912f05f444b49e58156001435786b70cb2279494f8c1daace14624f2c00501561adc35785170cae196c22586b90e561974ab48d8727aa27946c49803034206e4b898e0924e2398c1d88c1c8003001466780011a6d361e0d981b713c9355e35783e707f6355a6bdc15f0212081c0a24d6382a25ef23eec8010f7d0dae2cf85790fb900062298001019a03441b5893f023b619c69740018cae196c22584a108a61ae4353865d023a1ec43dd963d06d624fcc338d2f1ac602dc03e8d25033e068c1818d35300635fc0008d2a9ac70c3c9098d2c86d7195c32d844b01560daa08ec7c70cb6195c226855508a602ac35c86a70cba619c6b1800900f201f46bd893f1a4a067c0d18d1f06060474c018d7e9ac702ac2298d630cae196c22584a1016e1ee49a780971af624fc3e3865b0cae11342aa86590d120ad46988d2b0106610468f4d7b8cae196c225836b8d5e1adc28b8d3b099e) (q (ReplayFast.packedGroup 6 0x1c4627f80c28ceb19d436cd36b09d9176e8ff8fb709ca480a2b1c0d52c31157601a80331d59050615283770716563c0a044ad86220c3c8d743db9f3a3e341868fb686af1b2c15d832305b508ee1db8cd904be1b4460892c530222db2090c5630e221572036c2fd0606093c13d406b8026361a034c0132c4901060da81a9045900fe06984e5017100f69018f19094e47f201dc7330b9e487cb31403186da0d9c159825104f1006601c84a708f24f6a009d3770025005e0ee8e9c8027005c1ed8013265601b401e86d9131a347434440178f120482009c1210db200fc090803d0db2004c3c4898c8027004c03489ed0a6a0f6c201840502421b6401d803100823474a7e96fd0f1223f44d1890d12fe272411d89d6802b1cd41ab401380d227b429a83db095a01ac00a8405028a100c1f381210076005c00c804108da55f4009890909a6176ca7e96ce921300f44a486d9131a261c2998962802727b400c846f12920cd401e86d9002629444d5898713c226dc3a885e70a7634743a388371b3a2742009c01300d227b406286d91212268c48689bd0162116c09c8f4892130a2c3a286ef12920cd44f6874b0e6a14cc4b3896b12de14ecb754533a6a6179a256c1210db21e244ae41218db227a409089d30d9a252439a89ed126e00f44c483db00d200ec020853509a653f42e2877d2a660f9c996897886af0ee4bb441219bae00f601e89ed133e1b643c489a2807b00f449b86d9007f1e2449d403d8db2255c48f803d00d201b44ab833113da128429983db002603144a4801900820aeca02846f02420d5c01f80b1138a24248ec84eb23a100fe01d803f1d4a3e0416a8f9a86af1b5c23e89490db2148c25289e913ba1d2c39a83bd25be1d9a01ec5210be201a4036895706621bec23e89ed094214cc4a4803f008226e405889c512420aec4848e3922f238d4b4888e7239a0b6401f806913da12842999179129200f481183571c6a38e436c84ad095648ac45f87670e1627a2484c3db007e0c4419182d5121210148c449218db2247e48f87891241271601e803b007e3aec77a83511e1926e6034806d12ae0cc437d847d13da12842998013018a252436c803d007600fc0208fbd1d4a3e047998d2b1f3613bc25682d506aa0d5c434945b1241255e03489ed094214cc00980c5129200f401f852112ae3e0479983511f4d255e290806913da128429983db0db2005c00c806d0162255c4dc9405053211bc3c489e11bf625724dcc6d913721e2448649b987b61b6431586250f1226f44e4930d11161014436932b10d627824abc0b10a4201a44f684a10a660f6c4a486d913d2242439a89570be218ac31289b9138a17441dc96ef12f1255e1ed89ed002e00640369405052a255c23789dd1bf70a2c8d884eb236934ae01d80411f7a12ac75243db8db20f6c69549f3864657a24f6c3db1bf627b436c89f29bf725246fd8dfd07ce37fc20284031212255c4bc943107720e14b8189c49bff1e246fd4dfd8e021df26fdc7010efa1b64beb890d127625241f3840312ba25fc19a82bf05825c0c64385f1139226f429f88db0e8e04e44f3d6b30e1a20da4a5c351222925264a486d90f12252a4c9d51b04be279a36cc99307be1db4352877b0db201ac00b806d052a597426f8deb8b16166a6f3c5c91a61276e0588514939b0b04a1d49b58e7251c24c9c3db132659744da499387b6264c9e889cc93270f6c4ed82851325276e29e83db0b8e1b644aa89da9bcb5b1c4454c3dad464aa4b7649af85164ada090c1211f7a3efc2718fba87b71e141ed878713d10f6e3c383da9013121495996ec87b70f6c917891e87b7202436c89d32cba26bc21a83df015a01a401f804107b625644a485370bca097c8c789c50c7e30f2404c3df015a2622351c4a92399128e25184ab10121a8a6efc3351b39376627594a08bb310d42ec8dc49baf34744c4460d8a7a18326e4c6db0cdd35e61f683bb1af13716a0a927d24610f6e01e803f07b5358e0228d629b6f1d0492e49f38f1227ca695cd2b13e5349e69384dc87b70f6c1b64d9d8c9e4d526cdc53f27de50926cbc3512189362629490c09aeb0b5c8be4d71a6261a849334d6d83e207a48394d659ef607b479d4d61894e58f26acd11706aa44fa6a8c72d0ae535368678f7120d135262ff952c9a8f06c491e4d3982e634c6aab85a49a5b154c9bd4d2b8f1227b2693c48d0a6934962e3921a832b116c0ca4d218daa35824aac73712a9347e23785908ccb1b3c12f86649a3b1b6cb7949e5a8da0edc9ba4961886a48c248bc42100c256dc42e8555298611723c0c0e52e51198607394f28b3f5214a56954c87670c3c194430981a658da14bc1d502a655e2130c6cf0cc10486090920d09ca482a090c4eb09ce482208ec0050e521cac08e81211b2e06cc0d08113052e352409080d130ce3672090d867023a09840d38005036606fc39486b7038217046ed80d11aa20a5c09181212ae21a9c3b88df30d720bfc6eb984f2a11098608e803b000a015c02d800104c206840d78d751be603e42ac81190f86215cc338ddb01a2037c6a88def00960f0427a88971bd637dca4e84210af24bc2130c11d000a1ca43958113052e0c246a880d104c10c26394872b0226047402b80010862059c0dd8573061203442cd857530ce00046de8e3b1afa03fc0f48559296d) (ReplayFast.packedGroup 6 0x1714056922f281e4cd4505873904be236499853458dde1e7a998c25f0e72193c6558b5914c60aec19186ef2b36329cc03887f11164cc299ac4012ea94cc65ac83f50bf2268c640964728c65c3c6484a0b963a2ba45058cd98bf25a1a5bfc3c90eda1ab436180ad245e4f44a078b151a1e597467c8cd9194214a499a8b7f0dde0c8c998533985620a0414a88c507ce552299ad67b116605a42fc83af08022a2a998c88b11221c2a46cc53d086a2364a15532f8b8e17e42d2532d8e9e32245b695e128694c869958688a60f0f740e35221813a0b2491052f18f122fb2976c3e900294b9e55983bb17414b7e162965099e70b54ac14427884e1132591ccf307da0fdc59152cf81f660ca965c365067a0a52962c0f92b25498601980d70f4d1a5e328845b24c11a4e34b86932e914ab607f81e902ed4aa654c8adb016227fa94bc6570e5d49f636f85f727f549de36f85f72e1949c61e1896c82771a945f28789259a2f9a005c2a329ca1eec0598009001604ea70ac1650ae2166a273c58d0422051a05cc4e7017122061f894808afb1b7c440845b0af92dee3a086df0f3617dc3a685c70a7a168c34b869b0eee5f3447848f78b1618ba36fcb7b0dbe17dc47b87871c29499e5d28ad528da31a292ec117082d3856b2e8c0f0e825f9c3bb4b7b96f61e1c3c28c2096f717dc47b87870e821ddc37c8e148dbf1e145bd88f70dbe17dc3c3925c96f7499c1ef83c716f5499e3c2838f07be1e1c41d8b7b07b20f745f5951b1635306e1ea85ee96f71e143c38c728dbf49943c385f70eda1b7c60d87410eee1be45bd93b316a9306e60293b3183549765c286f90eee1d04610524d8de2603a923d6c12d4948ce9269606810b0214054522182fe12621e5c3cb2be60b1c19d945f0dba09d40d38304a3e31d3cbc4500f805209da805c377052d133e0198037007200d48078eaf099e402a2abc0390aae47c281fc6170272491c81f521f81d60cc290bd2932cd140fe30b92628aaf00cc01c80351e3606fc81f40fd81fa155c08c4e7786ee39da905c0db052d48261518377069a53e214ec29d005a11ba276c74308b61bcc30384850a7e4c54276401380265a0244bc013112d47f60099338a39f004cc2651b180265b5a862c0132dcd429e00996e2847f004c11f4fbf8026607a7dec01327c53eee00997c49f1b004cbdd4f8580265bda7b8c0132ec93bd600995369d3b004ca9a4e918026549a742c013278909ae009826a9d03004cb624469802611a22a8c0130aa10cfe009833e910b004c4424e7d80264d1273dc013265d39e600996649ceb004c8534e7380264cc2731c01327e9397e009953a9cb7004caa94e558026544a6b3c0131acd392e009944c9c93004c9d04e3980264e8a71ac013274938ce009939e9c63004c9c34e2b80264d2a714c013260d388600992e69c3b004c96745458026151270cc0132595382e00992169c13004c93b402f802600ba03ac01300e91a8e70486a323ae129c8e746a389561a8a704cf071e0a12947804e07894e3b4a4dfc9cb137e26944e289e29bff0a8c15591a29bf70a8c1558f849baf0a944b74d9d85ae0b4c77a491788ea245a6c3c7292eee000209bc731026d101e0c0840725d935e63278739066a232a6b4c7290e4a5d62695c0132641347626295cb04e61142102c3eb040933762ff951e89e3180c278468b8e961a2a4b5c04912d527de3a793ba93db0fd4a2043b381a20eca14bc0ff052d27a636a8d78802b0cdc00a428d854a0a324b6c33b12d9182639f860893cb1cb4b2247df87de1f7a4f0c74f2fa10d6639a835893bb1ccc9bf49d78e665eb24c3c6bd130d0c26021830893a70af44f249d18daa3372214c6b3085127262469574938b1bcc9e1435b876e0d6a00cc151003126f607d95928e23039c38843ab88ea0eaa4dcc0cf281526de2a5975e8d33188434c49b3819a4f324d5c2092a7126a630e894c93471d3ca2148b98e6e22e24cfc3ef2d65263636d92ac93131d3ca1749878d5a4f4a4bfc6e9270518661fd861886b71ce41ad49798e9e5b6a4b7c0392b6d15863648560822f004c15b934a803303e408b4003894e001c3d880970006003400c483580260bbc41a80812d3206bcbb5496b81ba35a24b3c4a70ac511760fb815101f215e422e957a92c7004c22385470a8a4b3c05084dc92bb1a8434e874f0a7a4eecba3491b80265c1c9434511923614424a0c4a71dbd24960eb8f4c922324442e585c7136524464d485d5139514464f786e10096014428885e10ed51b863c489f68bc31a9435585168a23018c033891b1222269c28889970a4217844fb89ef0ed61b84198804b0dc224944a083232cf9178648d89a70a22265c29089110096175c7e380b11281144648d8511092259542f089f70f1227ba2f0c6df0bc206b4b74495983c607d483745118c6a246c4e789a70bea14442e485cb132e0a144fb491b8f0a1e1c4ac89ea8b3f1924322916c8a230144025891a8497092c2cf450b8a22142c360495780fa033c0ed87c30f6e1f6ca3a85f502ed25262c6941892774b94288965e8afb180429f857c926f0b5c48949218c0217d4542491f808e5b2c14745a18a7a1d0437583ed2c721c84a9088f1263e1ddc2d0839c921b075409e484f82b24d9c94a445d8f7a213c05a800d08b924262108475087523f601980cd0f2d)))) (q (q (ReplayFast.packedGroup 6 0x600a52bc7472439221e4438a238a52149c6134a1ba30a0b5478948b5aa7e14da278c3e70eda1a949329243245e22d42788415082e0acc0db827904a20d9a50ccbe317ba5a1c5dc4a1598d231849e78ad5174a30c412f88d884772f3457d823b18a127e64fc86050bfe17e467349f993f22a142f98a7c93f317f42fb8a78916b48bc92180ad24ca1db4356876f27a20f9c51188b5079e4cd41d78169141a28941fb83f913f2284450c8a1b0cca2852512c787011528365068b2107f62892506c3f707f22832511c417036e0db245ac76d0d4a02b4932876f27a20f9c3be88b50486105a4ffc9ff23f2190c8a749ff8c7e192c8a948b593fe22d4511808b0f0e2cea522cb4b141e0fe45994a2387da288a4ffc9ff148a0fdc1fa8a56948b022c3c38bfa93ff0fc41f483ef148922d659e8b4516862d04bf18a0e89e31df413f827d05665524c3143c9a45e13c447892350792546c4ff43c9a45e0f2455f8ae4879313c452e83c9116a2a6452848b589e20f2454c84f111ea0f244088bf12d9a22d21e4cc31079223d444f92651595297627888f5113e1a0452e8acba8da327252eca5d153230b252ec4f1148f23b49a948b58f0e0f3c59e44f1868e2b2c2788ae1079e22d43408a5d186a30b415f97d72e06321c32787390be2291c6158c290e9e2b4c5f88b538e8e366a52ec6812a36495c9a98c9d1942321cb8197d72a3620ec3cd8837264e495c36593b717fe324c52e9647191522d65708acb16a60cdc45a4b53879e30c45288b3d06460aec4bf8bf0916b2b2ca8d925716a6328c36593b7116a326a5a9cacb2a3620dc4118ae109e22d4c65597d7190e2d5452f8c8d13da30125a9cacb2a3620ec3cd88371046495c57084f10d96300c5a98bfe98075d1466c4b53afae321c9db88b5191629744f68b52980309443374bff98120afcbeb9703190e4edc2f88a3718022ffc60181730a7e4f5c2e285a495c34f443c38c95180a2dec67f44f195960d1c278951b24ae2b8463e86cb276e22d463d4ae195960d1c278951b10761e6c5708ff927a232527fcd6ed19ff59746424cd9916a3282570d51b24ae1b2c9db85270dda2b8445a8b5295c31b2ca8d883911222b76191870a89e32b7457083cf186230d459e8cd9185217ec5698bf109e2291c2028c6d265630ac4708a5089e30aec37684f10162114c22d92f514a20a04a1b4cd9967a30c42939701148e26c4278881308a64c8c9448c2b0a925bf430e86af2f1d2b8637b86010f0e1ddc3a08c0495bb31f454c8c26959748bc4ffcae513fe2afe5658a998f0e0f3a4ffd22f15ca0cdc66c83b524861db493286c303fe17943b7864f0e722b8456e8a9915b61e1c57497d7190e27fc56f9737157d2a66b76888b13c22a6266cd22f15ca336456d922f15325e2c41d879b19fe4f445704cffa45e5bb4b2e8adc99b31e1c57482bf2fae5c0c6438a990be227fc5708adf2f1614fc41b8abf02721d1c4cfc70d133d32e656d8ae311c62b7a659c01f0689326665c8cb2962b15b42284b13a282446c1a88ff8962300ac016834494d318042fb860514d12c3e23a95cc960b41740ee8f6495ff01cc2cd4aeda3e2222c9864ad397e20cd45cd4ac3973e0cd45f94a9f866a2af2502c4810b92169a4e7c33d04f107fe0ff8b150f0e2c42315c2570d8107fe54f8ac3193218ac5618a0507ea326466c8b0f0dfa07fc58297030c3a2bb457f86fb01621d1c09c887d08a619fc1408b1315a60b0419c92f483ff33645878a0503fe321c57686fb01622c4c56183f515a6273c160833911b60a049d641ff8b3a2b0c1fa8aff162607fc5694cd9958628141fa8c990e8a0a2c66c8aff027233fc5768621160a2c4c56982c10672236c99d92e899ff1bd4058845b10f933665028ac31932321c30e8aed160a02c466a8b1315a5335614586f507ea0b0419c93ad11b5273e5698cd5140a2b0c19c83e9058232642f886fd0cfe114c4e78aff190e18745768b050162236cbd79454939f2b0c1f48c990aea1d1c09c8cd915da188458281ff939e05cc32481fe99b31bec058887c99ab2b0c64c862b8be218ac312862d15fe2c1457688e1161e101499548e18e8e0a2c22d88e1256d32665619405161e2a7c37a828b0efe0afc3bd83e7080a100c57686b3140a2b4c05882c106720c7497a880d15fe48d445d88db02d25c5c5824c198936429a589c775079e2c4c3c48b1083ff04e42ff81ff0fc228d69939646939f2bfc582853f153e17fc160921b15850f3e1e4940f139e0f3cbc6940f079e273c9e883c924ca490c3b686ad266a12842f58a34879f0ceca5f924b2cba0f3a608d79f04f1063e1a1818f07590f3e1e489cf248649949e8940f146a0cec1e781ab26d128d65ee8a35179a2f8c5f68cd91771273e1e49265139d2dfe58e852915d12b264cb852913dd273e9e8940f07922b244e7925d16fe48bc9e8940f15922c341e483e708022a14608965d19a930466818b790e72097c60c959b19fe601c43b80ad1932490c2e284352856226440589b12672156c65f92e319cd2b265bf864f07921db436180ad245e503c3a7932d1592308c604825f09022cec15d86ef0f3e2264a15965d18214cb6b2e932ca4bb497420a532d96fe0f243b686c3015a48bca07933115f6193c9969353913251b29a5c76d0d5a4cd2998cb7f07921db435686c32486) (q (ReplayFast.packedGroup 6 0xf3c259827f09e21dbc2d044b38966193c3b684b1079e09fc27886c32486171434193b310c61dbc3c38b6890c7120437c82bb23e2222c47a97fd0b451a0e25885f7079d12ce25883cf04fe13c4932876f0f0e49dc66b44b184fe1db435292650d0622d42588c6b18d21df43bd8405168a2fd42f88a4f0ede312429488b308ae222461d9327190e2dfa258c4b309e20f24a8d883b0f3620e443188b50d0609fc240823b024e1db436186a70d4a490c2e292650ea61dbc46c8d0f262614a454584b10486024c90b81c691b312043be877b080a17c44598a730b4d22d625983c909e21db4361899307921ce43278683096609fc09384f10eda1b0c3529265245e23643b788b5189a1df42028b4117e62b0c52583230dde0aec52b89a3188a321c61b48d989660f2412f873904fe490c2e288d88d0712cc093924324ca02b491786832cba1e1c3d5c5c5142a3132341d65d09e20f2413f876d0d86499493b87871326335a259c4f104fe12cc2fb922f2cba16865aa88b3169512ce917926503fe09fc3b686a509662b643bd85f12766597456744b384fe12041e4876d0d4a490c2e2922f066e12cc58e877d0ef6101455085f1140e51e40b993f08967597413f83c9245e49940ff87390b421a0c32784810e9e08ec3b686c3248617140568afb14162a94160972f0f5621dc432824309651a0e91786ef15491686917926503fe09fc24083c90eda1a943be877b080a17c49d985a10dde597454d45a1866e48bc93281ff0c9e1db4361965d0e9e2a6c50082c114310f2613f81270eda1b0c3529265245e0f240ff8ab3156e193c24085a115521a0c55d877d0e9e101454b8aa713f60b04377833914334ac4a3c4683824e48bc278965d24ee2aba2d0c127245e0f2454c8ab6879309fc11d812709e21db436186ad24ca0f245ea8bd90c9e59745e285a1079e0ebca7d84010e9a1bac5c88b2b145a0c8c15d897f17ae22bc44c88ed2e86604c5de9711179d16862d0812707921e1c5ec45a1824e0f245d082bd0ea259745e28bd924ca2f5413f876d0d4a2f743bd8b2b172217c43778a1924b22ef21e4c27f0476049c278876d0d861ab4932874f090259742d083cf075e100434186eb24ee2f1c5c78b27079228aa341cbc9172a2cb4518874127611686b2e827f024e13c43b686a52486171493280ad245e16845e48bdf24ee2c843bd85f127651686b2e827f024e13c43b686a524ca16845d18b9f24ee5a1c5d485f10ef516863c382bd2cba049c3b686a52486171493285a117c62f1c3be877b080a14f45c985f1243628ba2d0d65d04fe14a4240874f024e1db436186a50b422cc4593877b0be25a1a2d0c64f057a0c8c377879f117a1c2a1e4c64f0576184496e427f824e13c4056827f07922cec5c685a12cba2eb22d0c12724ca02b45d9864f176a1d3c3b686c30d4a490c2e2853d0e6e2a645cd82bd067216845dc877d0ef610142f8921b145109fe09384f1015a0f245d8423b947a09fc0b4812709e2490c2e280ad047617dc36f927d0f3614fc29e85a714ba12042c98bae847709fc09380ad079e1a0c11d8bb88d07049c3b686a70d4a1d4cb2e868284770f3c51e827f024e1db435386a524ca48bc3a9965d02d21a0c5f1823b1bca59ea51ec27f024e1db436186a70d4a490c2e29265015a48bc3a98ab317622f545ec85290f0e0f3c5ee8ba1057a59745958ba10ea2193c5e2843517e25bd45de48b5879e08ea332c25104f909fe13f876d0cca17dc45a84f124ca1b0c356922f266a29f451e878718c128f64c98aca916b19943ba874d09e202b41e4876d0d4e490c2e292650ea62b4c52683a504fe17dc30289f914fe28f42c983350e821cbc5388539117109fe917924324ca049c45a827f05665fca526c665024e13c43b686c324ca490c91781a5149a22d4bcf827e949b17dc3028a03149a264c53f48b5a48622d40d58b15230e40dc1a891e0962b490c45a81ab162a40441a69182962b0d2c1aa902e95a749a492148b58cca1dd4056926524862c543b686ab0d4e1d4c569934b0c6a18cc2c589b7251e04441d28341031222d4017804b0bc12b4e92181a50cca1dd43b686a70ea604445fd928f15a618ca5fdd243034a049c4b08ad38446105a4b0d3ff033919960b481270eda1a9c3528753079e1dbc33286838efa1dec5f88111080a18c40ce93ff251d19961e784f1015a0f240939265245e08ec5698665076e0af4a8d8839113e0cdc341896119f11996635866518c92fc63be8405190e04440ce8027004a34b250cd265024e2f5439b864f17b21db435280ad079e28645d0877d080a321c5168cdd179d2dfeb238c5496bf0af4bb34b558f361b7a5a5c78715ed2cee09384f1015a48bc1e48aaa9437367450d4b338dde1bb43748b5e96432afc6558d0f29822362570c13315012b4e917926503fe049c3b686c32486171405683cf04762dfc5748b0d086a59ec240936c95971e1c5844abf8e6e1cec5f14a85aa7a2a1416982d91e112a166ba8ef894bb57442d38bc4824f59743b686ad0d561a9493292432a2a29741b2836d067a06ac09381b70382166c20e976f056e4cdc26f8f711c1203940484a5da4ca48bc9218a5d06ce06dc608802d083a0acc945951527a21db435386a50ea61cbc2a9858709bd29f63c38cf494f30ce415e88da8cc71cdc3314a5d867a) (ReplayFast.packedGroup 6 0x32867b5906303ee44f263ec0d5019e3a8244dd0271d663cac6ec90208b7704b42c98c7d07c2226c0e881cf0b32206ca33836d244a545415a872d0ae61a2412182472bda08ec7048075033a137c97595190b761bfc31b489b87c204b405380a30b32519c1b69225056a1cb403a889b0ae526fe4df890e99371284b1e4c938b963e92645c53f28791f2e3e5837729b131f609683d906ce0db4396833d0ae619acc014817902e1cb41ec922498f7349c29b481787b2205a635c6a90d76136a62acfff1fba07747994817949e164ca8a8599029204b41b682b510360c7c1a38555083a3114623804b0d1219ac2b985e903760694ad08c6b0e1237fc62a89a7202e3ccc187881698d70c7c02c886518bb269c5e74c55a3be3c3416b8c52902f40cc75d82d7102d314e8158f0d1f4e025484e4c498556269a623cc4525d6618a622c41d02ce30ee123807498733c9c7f081dd1f990ca69de8328902f40ac7f48ebb055601ec40b4913a0b2244c7684c3781a23dda616cd6320de41640ab8a1498570ddc2894c298dca0212613cf611823077482c4c039da241ec6799058980308846384bff85aa026a5fdc0431e912fd606880d71d3d2fce07c813e97e34ccc236842b885615ca5f1c04317c61eec3db87a511fa00e475c4be3a8ea581c755409580f202525efc1e503ba3f7a5eec1dd1da92f5e70280b497ab086c9ae4bcf81a2035c7514bc9821205225d4c0ed0a6d2e8e10d92ee82bf057c1ec824314df54540a249a782b249ea289c15929ee047a232c46517510f4e46883d329991196232961f14de18fc28980ef14de059c3aa86bb0d621d4c03580670096014428c8d731d1613944d387852bb1144e53785130ada3a0c35e86a91c821c240dd81bd0bd20c0c6a28e7105ae129c572446594de144c5d18465036e06ec5e483b50d7a1aa418187570eaa1c9c3ac875306ce369c1218a691a8a390472b8d930f0a0b5c1a68ab897931c940b3982f01de01aa5e3c4a10aaa588a5d1ca6f0a2606f431f8e708a2719145d1446582ce1aec358851901c61c94c178a6f00ea191435486b10d76144c2328a6f0eae1d4c31f8e970b2606ec34394590bdd2f1654a8789152529be1218e9314de36bc5e28dcf034a18ec7474bc58eae1d544fc857503da18ec74781b7037a36347348ccf069a393a537ce930eae1d544fc86bb0d62057c0a280230212373c53780e30186163c2894a6f9d261d5c3aa86bb0d6214646b58a6903e224864908a6e97532f143258ba8978b3a4c3218df0977b11e49b24bb38eaa1d5c3194baf8d4e1adc26c4ba98c7e37e25d1c63f1d2d2e861078948973f0d843974b9b85de5a625c9c04700863da25c8d149054a44c25c7cee3054a3b9a1dfc34d077d2e3636085b92fbd2dfe2639408842f108410b4b73a89200ba5a5c73f207d274e29e927c903b20744e94b459ede43340f490669677414c86781dd1eb52cae59581ef03b207ac79d4b2b9a9a075c0ea8f4480170c3c0054073964e01cc0ea81db1e9d2c865908eb4964f2c9c0398d64964f3d4482481f721b12c860ad8ea902823ac21c4cee31d5a3b0c7738ee102a20ddc152835107112c567a88f6d1ece553479445959f9e417c832859520c12bf67fa8ff115f705540a0421384265222271cc7d190a5bb464a445d88ee138c22e4af3ac264eaa575c2a3055641fa04ad7dd01292b860f494b495bb11e4001427f8b8e09fa569c5c925fd2b3e16093448883110401744f38516185422d84f295971a1c03a4ac39c3a2b06217802e955f14fc9e097c0953f3874963443782e610da2d2c53f0c16169254ec6570dba1b02412c5cf2dbe4a9c46b44f381621bec98792f5104a1a842794a99809647f2545c24f04ed29fe35886bb0a2d29f635b86af0a2d29ce27295970f82117a52ec1512b79293e9c982b1259501ce0eb8d6c80df01cc0374a4d9eaa43240ee904c94970f3c3604a3d8c9e0cdc3a887432cf251b2517d18b23ca0d4481d43c9804a0f2214cc255053128b609890d703aa07747b14a2ba74e2c442384a299eee44b41879138942b425485e90b71fba036c50a4a199e923c947a38a15809211d46aa4a0b8c964112501d0f91fda0d44870497399562d645748bb912e63282500c33706722e624edd237281923663178c99240917762ee92ab0d56584a45ac2d50495228619b8a9e90f3039403a486590ca3aec06b902290cb036406f8eb290c718cc6fe863082370aa41a8811a8f5719aca8e46839d7e3c441a88ef88b430f7c05644f18862112c00096c88963038c072841a879f095c16783c980460d1213fc5f902e65a4ca3b423b809e0ac403a4127962259dc2248c00815b4f442589265015a33d413f85290b420f24278876d0d86049c62e951b107222445b986ef15b9049e2589265015a2a6467a40ad8b4212c41e4827f0476049c278876d0d5a49940569243245e1ce412f876f2e8a1a0c1e794fb266a09f4228878715c2334454084350c0a4642341d2430b8a499405687ab188e10d4a1588a110ca21e4b51855b1872314c64392528b4316841e4922f24ca07fc39c864f09622c2413f876d0d4a1e1c1e78b0d15a21df42028751153a280c16086ef0d062bf464389db15d51a0e9178ac114063374b2e8af28b4312c49178b090eda1a942f8877b09671e1c58644b189620f3c2fb922f0962))) (q (ReplayFast.packedGroup 6 0x405ea66808320f5404e06d8d9aa023366c06f80d71ddd127e7fc849e9d5f00d401b80331d5d3fe6013969c9fe30e943974feda1aa45b40f6906e9fcf04444b04d6ba0de35ac79d49058b1619fa295c52b0a4e2414981437b86f6478c858837723590dee1bd909d06e242121bdc37306f6468a7e6c37306f646927cfc37306f6448a59dd5870c5a5082595cb3b16553e36b4c8b9b27b13e06014819c9acb35d46b28f7183ba07948604d759aea3dda7aec5470a865caa7a8d039296a42c279ec5c90bae2a0a784c15302b6427277fc23d0fd21f1474c8f331fd201f45eb4efb85560a8c891411382263862770c65b2d913ad60f590cc9d33575ca6690589c0b255c7024de59bca07540ed90c09d1711e46b14d37a266418c8908d371fe5236602288d89cf33d740ee90549caf44b48a290d50496447270fc1e51e713816a598d6301f641226f8d07b03ba3e026f2d10f03c2416249dc0451275375e85e81d52211339e06d8ce69a9b0f3c3974b2b9a9a2cac7a881f5209135661b89060801b00346734d55a09a076c84c4d2d83aa077c0f0910299b3055c6964c99a0de52d47ff4c37854e0aac88b4b8fabde1cba006c0df186d001e0038b8f001930e603c81dd252a387c3f483232ac930ae7ff856f22d5003601c87a50f6212acaf5800d27b52f5676390972122015479f4b8f8f6253c2332c66504fa19743974ac994ba269c1a6917494bb0aa41a889a6937f0d344d3498581f212ac52e493b8092011c84148d9808e010c79e401783aa005a428c04f055e01d230cc61920ee0d5484d4817a8f63b823d1cd59069a0d4488c4619869a0d4483c45098a7e5ad2007c789001d10fe7f98fe303aa3f521c8d13921da075484a41ef83de07a48474387a122129c84a43139d423b1c0f48ed885d3581ca3a8ed882bf14a42938984823f3ad461c40b58b7617a408f853700c601c41ec80b51889047e0af811f009602d41ec85bb0bbe04b440d951506da0ba41228247056a01d2174c1c7082609e6043821f0339057e08f85bb0ada15942f4949300fe012c1ec812d306248941b68e7305f60ba4a1087270096142208fc0b50b76205c13c8f9b025a408c1ec83470aaa54548de8159023e1f143f483131e0a39c41c38245048e06940af90ed212a08ec0f48e8a870f408c2099139038e33645ea81dd21290c4e0dd81af1e1244e213cc0b5025a0f642dd856d0bd2205c1a38555244a0db419e82790626091412381a502be0ad411d88dd00ea1e1c564957d0d12197c1c383911d66406c80f8fd52026408425381551bad0e4670287c30f921edc4288eff134e0a948718f831df641f46f28df1016257221c3c0591ce23a8a189c0b52fe109e61ec97b0816b16ec2f494ed025a0f642dd856d0aca489405a804b022e09e2171c77f0efa1a9449d427981ca0f641b698311cae105c6ae82e3066202740e340b587b2206c0968e570b7615b42ef80b5048a090c12381a5081e382413c81170476240c19893ed0d124c8426f85930dfe218c4fc88d9221e0e448fc42f18f1226fa13cc0b5048a04b41ec8e57048e382420785bb048615b42f485df0bd6045c11d833127da1a2499084df0b262b2437f8863169a296430c87832bb102d61ec9225067a1c9c2dd85df103604b41b695153062395c2b685e9068e1554bb7841705e2071c6c98bd506261e8c69680b51d7640ac7ee901718aa4a541528377070d02d65ea8d2d06da395c2aa8b8f03a61014111823d0fce1fa43db934f109a30ac05a865f04f20b4419795951d7e164c2cc8f8d193102d623c843f1eb6129c291800d016a3a62615ceb91e5e41045c9c07929dd2e3e1b6819d0812006c2cc8b8f1c6200c433497df0ef235525c7c40906da166471880310cd25f7c3808a588f4715541a3976f082e2f541898d9312ae047c66c87c903a621440ce8409004e006c325864306da15542c985991c6200c432f86690d025f7c23887792422242490643139b2615745c983131f9e3ffc7fa8ffb1fe205541bb8479054a1e8a189c957023e1f245c78313225a41bc8a282a518552e3e8359143225203e41bb82a529f10c4e42887b308f258dc1898b8e85e30bbc90f42e3809639cc07287270662031417882e30a1339e4284842e92af05640ab815120c9248e07d895712453d6e23c843a9d273a4c8114f0d82aa000a43cc04b10f10c4e25383132c393bfe77f91bb08f2129c21f4f09aa0a43b277cc04f00e937963e187c90f6e1ecc6f294a29d6b3ad40eb81d51e493ad67e781e91e512cee5958b3b03c6077c79c4eb19fd225ac7f34eada092431c73b90ca9d473acc4d38efe9d2746f484a8e8b9cee466a741c1ed06d539c606680d91f3539a60f490949caf0acc1b64e05a99a047c0ac908a9be31f0c3e487b70f66581c6f2c5232c79366e6cd80d501ba3c126cdcee501b244e263ecc7d1ed603347724d939b2637946cd4a598a52149c52c495992b23dda6f2c0d901a63a7a6cdceef019a3dda6c9c0d501ba033c75245958f8e1fcca6685949aeb41bc0fb916c92b325648ab4d6d83ba07847cf466da04a408c7598ff31e56409c254866c9ad73b0c838982520e535967e3863d1f9135565ef8f2503c23cda696c15b02a63f5a693c649227133fe02580e100e933e681290230c72409a673d47f28d23e6a66cc1572f7e08f266bc2b306d1) (q (ReplayFast.packedGroup 6 0x16565fd811f1ee63bec702859508ea1eec7ba906d21a6562c8954d2797ae2f8c3848c2697c7075c0ea87091e952f5e3848a1295c30f3c74c82f909c22b8429b84f709f601c406586c117f64fa49fc86e50532197c5f18d271d5a3c9c755807917ad3ab611e87e90f8a533408c8f3900122f5a693c23d0fce1edc80694751f9e3cc4797847526052f8e17c911317c6349c6cbcd971d592f8e7948ffd1ff611d45f14d278b2a1eeca3a8f6d14ba3d9a570c2f91b2603d411d87091dfe3ddc83790d51ffe4514896837715c1003e270800f0a6e13ec03893e927f20a646938a4d949a3cae88181d703aa3cfa693cc7d05f234dc11e87e70f6e0ba47508f7d1e56213c7c8400f98fa03d411d800f2272408c1c8900d21d9003e6938a4d0a52003a693c64b1a6d32e620681c91752349c65c89250e12410c8b5910d19ce403265cc7091972296e79e8a610b96296a693cd2721ad440e7b581e920c5435e8eb864b2275349e3228d26a0433c1c84b90ef1f3a1a8ca83501f81ca01aa785c25f30a537be84b967321dd34e68e28eee947729f4469c6790a6d0ca61ee8e930eaa18c41948a3b0bbe2bcc6c381c90d561acc075808486533a4c194949d0c62177c0e480e3204117765998b4d14465e2c41c88110e125182194c3dd1d2618c42ee90110a8614bc1da8755147602d42ef8af31b0e07242b986ab0d7e1acc46a94190126021480f877d00e2032c34083e7073e4fe414c88d31e160ca41918a11124a32e63248a1286530be41948a1d147f19244924a1d8c92448a469cb4d14462eac16088d31072201c98d8a1706460b7a50bc5291971284e8378f7703d24352508ca0f1426284450b8a1d0ea20af423e97f694773a4c31885df15e61acc206877c947314fc69c4a2d823a36b49098e231bde37348058e4c865337fc8a28a2920760ca2492d103145a249486b4a37946e28e451f892b14753a4e2029142985b404c74944b5a2ba3ffc25a8c2c9e173c2c32491d6a28749949348215228549a63be86af0b321d54121924aa4cb1df435785990eaa0904a8184b10459497603a95f10d12007c1a29296a4a71a1403a51438b325d74035841a895b2d341edc4ad07b6450c8e4524baa0608b290ec02d08e148462948a10a41b429c2b2856d175e1cba904c35d27f147f62f197dea3c317542e38a82a3a341c40fa8f78a39b44340ea90bea38b395c8d1c2d5223912a62548eca817f08bc02580bf02261cbc26186c0a217442c0f09056a24742fc8f491b31f8e299e0aa800a94cb40948919096924743b48118f9b12464762524ca6d14ca299cb6c8a48899b5934266449389a6009c249964ea32316c42f75187831a5bfa8c1c493012146063c48a42a2f319fcabe825524e9365e6cb90ca89ab1a9c35b84d4a2cb1a9c35b84dc939f273c1b3515f94362ab2853cd87214d2dceaa4818f16e5273e4e7836ca2870c548ce41138e561ca408951299ce60d9a1aad09d06aa0d348b95123a37e39dc8ce511ba42a078485f511781f64822032c0650b35002e1bb800a97f701145fd5109809201148365103945a416a868d6311ff140de0b08bc8871340dc06b83889aab35540f081d521e125be86490d12196434c155896ea1f30adc43c4915922a4a52871c579028112b625683da94fb559c53e50e1891a5882863c02504f542f617282f50d8142c635386b906053366355942292af1a94b9e42f999b2255a173c2e705f1429ea6b84d295671b8c26d4aad95622ad455984ed155942768ba91b906a24072847c33707092ec65db85cb176139a68768e691f3542162938c0ca1071994af79296a0fb0b044bf4bfd8a4e14a45fe507b8a4e253a17dc2fb2c7541de35596d486d743b47cd807d06d54186b0491c486d733e48eb90ed23a242548de91d902b20daa82ac1cf05fa52e42b48123171d159e2b384f09feb27f41dc8a088a27408c8e191bd069a144a7f7d1c10c7246fa02ad1cd23ae47447cd91d91e0a13ac02a4545805e151421747a38f463fbc7fa834b1fed40364b292992bad3aee8068ebb20660d448c2504186a247a281fc1c905e6072a81dcfdb1ffd40de8648ff322664454125912092973fcc4a59132a05745b47bb84eb22c9403675d834d06964032809d023237a0d448bc50118d8e1b2cbc25007aefa07fa7edd14506a244727c4c5e909ba135405285349caf395c7ff4f8197822f9c5ed84ed17a53c265288c5b188213b46314ebba30240ac1aa91de9d73012402380431f110bb6ac082b305da4fe43974eb1804a3e0274cc035007200cc75c4ac1a0264042003d15f22d63bbc8a2906f000e12d68a282a92239021e3aa80cb1b26021cbe784b4810f032c08e8d930e5e04440258221010e52bc600834127322b025fdc04917f524fe065893f18f933ce7848eaf0fd21fb49a787c51d323f3c7588ebb19e640326d5ccd91d5e08f43f690071b560aac15390769b573364757896b0a52415c7ed8dab1d9d401e66c823d0fd21f1402294cd2f3a3f3e15582a7200d255e4ab8fcf02aa3fd2745d133222a418c89a8ff305523a2a817d55106f53c36817915d22ca457c8b58eef228a41bc21084ab055605549ed4d9b9b3644cc88a8ee520c644d48ae82a91e19405e8119017237940be02480452179408631893992c252eae2938baaa03f10c400095e327e5001e0aa84ab000d) (ReplayFast.packedGroup 6 0x72c5d4856902465114ac38a7d0e5e272e1a2801f0b7610724c7c98f183618c427080130b3202d40078755081e51145d082470a6e08ec4e595870182073c1e485690e5e2f545eb49cb939630ae88690bf1f8e475c0f480d12245272e4e581b318561c243fa4c2ba422469c3849025237e0d3453249cb839e15c43849020931f306c3188599016a003c3b7875514b6263c0e681cb175215a40a38123288a561c2438a7d01d61cbc659806a931f003c3b78c1b14b618c40098779016a1d5420794451742091c29b8645131e561c06081cf079215a43978e371cce1d94679498f8a6e1dbc53e8ae11cd21d94679898f188a1a1434382b5145630aa4c7c98f0b92272a679c1cf20aa15a40919083143632e657385c9161530ae61494dd0a2d309e5ab85cb16a1306e202877d0d5e003c2cc8755048607340e58b3b252605241164bd58e1238ea570d0a91f5e07a487e4a1183d23f1a3facf9d212e07a487745dda246475a2ddc0eb00d513de99592750cfe0e7c020d52f2aa1005e508916a80271df4ba086b32c25003e00781c30026005c57f8027a4b62b8200bc00f0386004c0e180172c261acc205877c802f005c2059740802f06d40b28755080a1df400b86af0fea492a00bc1b502ca5d7480f80408027177400781650eaa009cb3685370b3614bc03885690e0213dc27d80130ed64f5c35392930e5e16ec1ea955109bd004e29797032e8205942cd85691c2a10bc38084e10a6e03c4065806300e22ea40a38755025a048c009872f073e0b9caa884df0cde4f643568091005e092400b8925051a2f545f1c789189529863c48a6097ab2f548df919d201643ba146d13b20e23de48979147061e0a3200bca5b149a12d460d8be30956005c76081d71d35306e5f184ab1d863b5c0f48e9e97c71e245ab832315cd0b9e17393f897af3a343974027804e003c579c1650b3502161559302804f003c2ee8147022a1d542aa85710ad2009c0429613250e1acc28388d525261df41af81b5037e2b04516864914910216013800f0ad217740a381150eaa5d040968123036a06fc5608a490b420212524cc2b1d1a42fc886872f052e47a41cf8377068a09548d94085801e06d40df85dd0c62009c2b88555028e296c1c880850a1a19245164027801e06d452485a1004d29263258a10804f003c2b88a492e0606fc0da8123025a15a42aa85dd028e296c60d8647004e1d54579872e977b1c243514af3ae820e7c28695ef0e12366a524c00f0bba051c3188af314b212740da80c91835177600781650bba166a514c3e3242d1776007856f024606fc0da85550bba10143aa97d70a5e28a470a8165265611cc92587f5145a19248eb90bf221a480c905837323d128b656091391dde00cc78645dd8eaa003c2b48123037e28a4397815d0bb928a6357955f1c6608ac3be45dd801e101419997d7169a0ed49958041015651145118bfd07d21772508c70922751c1671d87091d1912d67b98e7903ae07547a34487949a306c0424299aa3a1c244a5408597ae2f8c61340278e12376a007c00f004e5c0c042817987be17ba042c5a1001e2bfc92d8537143a12d401397032e821c043aa840d288a0f641ee81c9010a1b94a4985e10d0228aa013c00f24b62bfc570802682ef044c3604027801e12d401381bd0c6216b42e2852f24b607142f28a29018e51141ec83dd28322844318859d15fe287456083b50be21d545de8cb90e5e106c17c93f907ce1de411e8eaf23022c4438287e70fd2292423687cf0fb64d3c5fd93e919e6300c14c8dff260605dc5168f6082ef05e407f890d02ee5b643a38455090e19d45474cb99e0a408c98290ec977b2b0450e91391ffe4354777872f01f6527c9fc91a2945312d452c800f004e06f492d9419018e306a50ec6590cae1a22508ca13177a309a013c00f24b62bfcb0f8027207e0cc2013c00f096a587c297925b15fe16840638d27039251141ee83d9015240440138025004611b413b814d08361de49f295471422339c65c852f143a30b2508ca131cae28a45084d27818e29640e483dd0152008c0a68c1a997319248e64c1b8e1229325decbe31e552b861ee8330896b090c007925b2fae18943aa84b5167608ac062877d004e008c3578553039217bc60d83e307921cba25ac243001e101425a4a2d98723b722cac2a5177912d611681610b350f3e2d085ee8653464c8209042801f3a4c19497032e82102c05a8e9306525c0cba0870107ba15543aa9445081a506400785030a1a524c0e485650ada16541e78a19096a285690993dc896b0be456084b50e1237fc50a8fe921ea297486e4a1583aa285225ac4b50479286684182b5201d12d66d58cf2879f140c3aa83cf0e5e1c2451643cf8a062b0428687010eaa1cac1e783c927d2142c06089830cd21c2425a4595a926140c56085950722192c6ed8e8b0e5e259e15a93f88b2b524c2818ac105f2165411e87e9269e1f1450c872f000228b46de89671a5d286628685030e560f3c1e493e90a1603044c186690c96405a2cad1391a6e0ab4745400f9d260ca4b8194192e82103417c94452cba02d438083dd0b3215543aa8a3b197215942b681c50e5e0f3c0078ae1023e349c29b84f709f601c406586c127d24fe437282990cbe165450c8dfb03ba3d5c52e8f529bf7413c52e904a9433075c0ea8dfb1431)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df417285a10c5a05a45f3835702be38c21abcb4d14460b0405a8bab066e0e6c41c88072636285c1ab825b188e0fa450e4c478f1242125f3c181001d28765898647145d24fe3c4890e89e7102c0e843a187ea13ca172d4e30362105a161c3dd03a10a66ba0877d0b62538a120c94b0e1240ea050cb2b0816121a007c00f0eaa09040328aff24b60a64ae985350b36587cb818701091a0594161953305ca1074050809f0226311ca7342e5b0ce0cc417294e68143028408982ea8587090492d82990a6a5f5cb81974107ce166c0b2814f0a06003c246870109c2587c93c95d315fe019425085f10eaa2f3c14281c70392130426386c107424c1c1ec840b127e2a2cbe3867f058629343378c8a85872f8c16182e99dca52847b542c3847a1f9c3f487b7269e0ba47aa85631d410a66120925b15fe0b0c00780a7066251145f3850d167650642d08a1d090e003420d841d0ef206fc1ec8c530a2e2f8c14c4c538482496c57f82c3001e029c1988be71676287420e83d9037e106c1f3800d2832121ca22850d0b4218c42ce8be317ae1a043c48a5515122824ba296fa97af4a0c344829b2fda19ac4b7864b144f252c5eb4a1d95fe0194b13450d89225042175c6e305d61b02161c24117ce496c57f800f18a618c4ba0848d0586103c19886e3260e385426c42c3801e2f9c1208c530c621234380944515fe50642d0925b0eaa287451382c3158210740e183d907ba14345f1829918de145a14cc75524de28ac4b786810f12192c14c8a328a1b2874243850d18df030492280252a8e4a0a513c2412c3d27ee51989fb0776289a629c5e32492134cb74854f27952f9e120800f17ce101492d8aff014e090c6374c47859e00b4014825729212f9e120925b15fe003cb0f84050efa53f470a930718dd2f5e8319133224239dc7f9468b8e661a2a4b7d0ed233644e48de900b21290b0e2698e15039109060078bd7014a029c05a85e926120904318848d0e0217c43aa85992e82511459d9419188e145c4b78c5317ce072c16185691a9a539a5f3d561288a0f9c05280a7013e17a498482890eaa06cc2078d8729ce08ec15c82cf0cfe007c1278e5519161fd424e876506aa2e5c597897f17cd0d561aa901b06964012645c7891a122ff4803832316925d145974c53816a16640538c532bba1072629d56126125114ba083e7014e027c2f482890eaa06cc6c394e7059e007c72a8c5292df55841f380a5014e027c2f493090512155425081b9037e102c6c382f929ce08ec167867f003e39546298a4d124a1e243248d0917fa0c8c1938b4916ee05cc4b74c5397ea1b1c3658a08988f38243428a2a985715c42694bd7816a003c2f49309048218c42468701051217c43aa85992e820f9c5eb85710ad2048c0a384d309ba43848b2872f09f6140c36186db066651141a29551003e19fc0348c2b036a2fd452687891a12306c5fe900713260c8c5974c2b97ea1e246848bfd183630ac5e98b97165e30445f34c2b93260edc803849c983729445a48bf918b6304609c950c97fb07fc5638ab915ae2c2c581873919152fd63c48a5514122a244c98a3297af17a45eac1c9081a073a5e7c72b0e5238d2161c2c31b292e863c48a0895bf1e245104a7daabe044a49fc93f14c3036c5fa45dd8dc62acc2b684d88a0f410c384902485eb1b8c18142418c5a003c2f482f5048214d42ee857109a606cc28345dd801e17a417a824303950906052824103990bd62f485990c5a0bd429a85dd0ae206fc26945dd8bd2361c20285e90eaa1df4a7181b91676492a17ac5e9014a09040e48571015a5f6a0bbc6e3058a0c02056c6a52ef10036673800c81532fc423685651dc1004e8eb85dd01a23f1a007c00f015a004c3aa806515fe496c0bb82f50662141ca0c859b082e05943bc80a89427284c53081d7182129867b081d51e951dbe7a58fa706ee3e2a054c1c705ca02a217ac177001e10720bbc0132c3d02a60e581c70bde027417a85af02ed004e00985df0ada15942b780b5001e1d542cc80a9038e53aca228b3b0a0e18c43808a7d0e5e0f2420e80eb10a216ec7c6806700a2137a283c405082d0c4e35795028153166400985df0ada15942b780b5001e1dbc2aa875503765684a228243048e218ca458779081e08ec4c7829f0d0e0ad417e86e51396000cace80a91cce36b47118dcd1c9a362c88b8e3681530474000870908f229846be4003800639a42838ebb1436269c5e78c5280071c2418980a91ce211e40018a61203605547ea4a619592358c84549cb94c214a43c48ebb1465263e623925c8a0f3ccc7ee81e91fd112767c990e703d24232054cf9721d607a48484013816a003c2cc898f250e23544e58adf131e4a1c46a833318365064b098507093a1884297854300261de41f38599016a003c3b78755081e5114123821327d208ec92e8687056a159ca6e80a915b630aa56fc98f250e23542cc80b5001e2b7c4e5c1cd0396048ca2289ca95bf263c94388d50666306ca0c96130a0e1274310852f0a86004c3bc83e70b3202d4007876f0eaa103ca22824704264fa492e8687056a159ca6e80a915b62b7c7348ae114361d94571caf116062c5c4958ae695bf29842eb8c4b0d452b6e64f852f14b2288c5a68bab177a5dcc4c98bfd15b62b7c2798ae2931f306c2cc80b5001e1d54318898f039a) (ReplayFast.packedGroup 6 0x37c2405c78915c51f2e51b8adf270a120c52845dd94b2288c5d58b4d090620e498d8a17076e1772361cfaf03ba42a2003d15d000d177632291508b6f009c007819f0a5706a420e44d786aa009c2b48571001e1d54995877d0d4a1abc39781a9085a4cdc20a442d8d0e19bc1b093f887331cbc1d297de86ab009c0b2800f06aa1de41cc842d0d4e1ae433c986724265d2c180442d801e009c1aa83990ad205943aa872f074e06a417e933725d638c21d3c361056a532a1ccc00f004e15a42b881030eaa4a5c9f693d9074a57ba1aac5690eaa4cac3be86a50d6a1abc380872f06aa4c8499b956e86ab15c408193ed27b2461caf7431786aa42720afca8b0d81046e76881dd1d49025694b844c81072c0c58b8af1138a2c2a013c00f0106009ca7497d70c421c043be8ba9099655842648755023619bc04a86591b0e2bfc344411ba9d21c043be97d717521d5405380950cba195cc0140959752132ca7383a72fbd020e00780270eaa020c92d859b0a6a5f5c38086212ab254cc04a8b7f2fbd02a63c48a32812b003c013808324b614d431097d70e0254cc2cd95590a6e587c57f81d107b21d54bef81112506258429592748107009c007875502be10b43bc8403016a020c2db86210b6215cc29794df0152361c223872f27d21a22041c00f004e057c2168779080602d41f380952bba16842aa851f2baa05a42f887550c620d5c27d84d71b0e044439797df033a14e436180252a8e4f9408d951d0d120a7c04183b50732177464587cb0f120c5c597899316911f2e3c4831716f9177656f8be30f120c5a1ccc1ff0c9e2e843c48bfc81072fd4645808306aa3a8c1cc82d9200a2b248b9439995522a9c54b907d1569046e00d86c3016a100c1f385a10aaa197c34386db0cd231141da87cb02361e241cc8323062d0e662ee8b77166e2d2218bc6ef05761c2c45f88bd246a202c1cc8317269a294208dca5b17c646fc8bd811b20491f2e3c48ae715722b5c58588a11bcd1b762eb85c916ed177659e8b5716a2423c59244d78aca17a4469872e885b4cacba0877d0c4216c42978535015a0a66223898284f31e247844095804e003c3aa815f012a53b4aaa98670dc61c0431095332fbd02560af85990eaa09e43bc8403016a0f7417e90b1083a0ad407880950b6e263a13cc41b034610520afc62d0446082caaa841a812b0444bef819d016a1b748634027801e009c04a8aff24b6587c0af81ad2f41057e0078755012a166caac961f04f2009c14c8779035a057c20e85b92179057e3bc875502220204318819d074a057c59d872f274e10b428b4095801e009c13c859903421d5404a81ad035e100c20e80eb056e16ec05a8f5d25d6497204ac1a1012909e6013800f0446082c04ac1ad082d009e0078755004e0254b0f859b2ab204442d082990ef2100c295872f09ae16c40d885ef04f25f7c4b0841d0dc600c226bc755012a166caac800f004e0444b0f8299080614ac397877915fe0b0c037841d0aa616e42ee96e909ae4fa494145dd812a166cb0f82c300de10741ec85a1001e009c04a961f0b36556414c877908061d54088852b0e5e0b0c808806f083a154c31083b506660f9caea816921065544588846d0cfe2ccc12b86670f12306c1cb883911221c2c571832317062d5c5b1892b16e1154e1ec89608a5716dcb204299882e106c1ee806e84af1914325801682bf1d5408883a50e5e586c2a94095804e003caea87550aaa057c3bc80950b42100c12b850d241a17741ab86210b622fc49da92fd27d21a2499b829f05620ad4295866718aa0a643249139048231248a2466797c630b2295c7090c96090489989a71fe512be17c852b144d0d5e087835684af057c20180950ef2009c0078755016a12bc2db85b11b0e15cc088872f0ace0d143338257171912be2d08279095e06c42b2841d266e619c7f391ee895f361c0e897df07ba1b9213cc6570d02044413c82e4853347a452e9192812b057c3bc8555004e003caea87550b42103c0d28d8702220a6428690a709b617741d2840d13560ff43108bf127d24a0c14f97a705620ad404a8865095e3aec62e8512895f036406f80d31d41025615a82b1053e12bc75d80950a2636743c48ab88a2742548cd91bd06ee144a04acf132386461416a8094895f0ad415884af0e1213c61aa8527173912be384808287fb0e941abc0b512c1020e80e91b9213a42348cb91750552020c0ac87ca8533166414c92eb0d0a30ea04acf13206642a404a8fae85cb0b943184299801e1d540af81a51b0e1de401389ab053218c4a9982e59ff25f7c23885e085331d546c381110b3216dc46a8573074a02d4123834509e2007c565415f804e003caea875526565d043be82990b6e18842d886a50dce1abc3978573276a1dac088843102be461c20b841b063e4cdc33580b507ba4044172902f0e1628dc45f895910c21e243248c07095e3032172ca59169a288c5d583ef1439057e01385992e82003c3aa85b70c424cac8c381a3016a091c20a82b724b9009e00782230416105c20d82b70362009c2aa800f04464cacaea820b08360adc14d831f082e0ed43be82e50b4218b459982211b260be40e981690eea057c1bd80b507ba3d44808870b117e48d464c823d0fce210c1fe83ff05820e6c3c4935682bf166400782232656082c20d8417076a)) (q (ReplayFast.packedGroup 6 0x1c001800f004e50143bd86a515e615c402a40278006009c2b78af281070eec4e64027801e009c003877b0d5e1acc3bf80030eaa0ff4205840315e615a4968872f06ae0732007c003001e06fc0d9841c801f000c00781c3036e1072007c003001e14ac0018af3000e1dec35985bf001e1a943b58003004e051c357877f280a11cc08a87550aaa15c42b480ad252614bc560812d039a020c1108de51459020e2978a5b14b22922007c003033e587c003877b0d661dfc10986b5012216fc352875500061abc0da83030ed6009c0a383e7280a11cc2b88569015a1cbc217852f20220ccc2168689074e019c739840315b62fd40078ae1143609e455683b9010506be84b913b23a6476c8df919d02a6438a001c00302c2001c3aa83130ef5015607582b7266e0cc4177866e8007000c02a81af01d6029c198806715fe02062cc806a80ab000c02a8007035e03aca0287550ef61a9415b933706620bbc179942d06da19bc2b684d680ab06bc00382bf2aaa001c3bd80550d66501400181af01d6020457f80a70661020697e933680ab001c3bd86af0d66501415f800328421dfc0d782f100aa1d541b5845d010206b420190d1266e04447c6972b25a2112222ec9251426191c593436b8ef61a943b582bf0efe296420581cb01022e6c75d836d015106be0018007057e53a400382bf00065084178836b090e06bc1cc87091ac90dae178800306d606b420e436b85e2001c15f80032842501402a847306d6071420e436b8b42072c1ee8be304ae0daa178c00705e20ff6207877e85e3015400180072b0e03a40b394050efe0afc3bd85a108061034a7486b305e206840dd80a71b4a587c2aa80b525fa1a24a8e823b053e0ff422e866687fb1c2467c8ac91fdd0bc6003877b0d66000c15f94e90efe103420185a100aa561c0b39405034206ec2df961f016a0bc4ae282b503f6272c1fe845d9d7609e45708f8107762ab21fec70909e2418217bc0d308b9015600180552fae508202ac243000e101411a400fa12a47640fb8f9a8007001c0078055000650141b682b50d1209d417b841d012b01bc2cd405587b2003e00180070ef61ad415f877f001e587c1fe80550806101420581c703a2178c57f925b1ff20cc4a68954080ab000cb0f841d000e1dfc2028003057e13cc00382bf0006025400382bf0ef6000c007961f021a50141fe877f00aa0f7420285a10d66538c0d8848715fe2f8c2438bd68b2b087c9da451389820742279d25b018d0ff635986a5012a13621ccc3fd194104365308c7c812b496c29a40558eaa05840a4802b021a042c04a400f800e1dfc3bd86a50d6a003c02a839900061684201840b0eaa1abc57f925b0bde0cc40c385b3171e0c1226bd4071dc211221ccc0070efe015420784f280ab003c17b80550362107202ac0070efe003c5d19405057e11cc20293b50806168417b800321a211240e883dd00aa0e64b4696830e1214bc88d4399801e001c15f877f080a4ed417b940508e6000c5d1840303a21684868844907ba0e6402a43fd9ada5a1484c43998a5e192465087091ae9015615f805486ab458c8b4898520e501562978a5917c60152005cee71d3e3b0c0058ee2801f0bdc0e380070efe102c17b8007057e14bc560800324b62bfc0e394050b36058400780c7090e29642d083dd05362f8c4b742f78006587a172c7091fe50a66384912122663b942ca9134810f03d44c180c9004a58d2001c007280a0afc3bd80030d661a942f48f8905325d8a001c0b5000e1dfc001877b0d5e1d5401382e50806021c0e885650bbe0d5c3974087800e1dfc20182e50ef61a940018ba3004e4ca415f93b50d5e1d54088852f0b321acc1f3940503620f7420592d101ea06741ab95ed0476535c34382b5010e359433342e5800e1dec35280030efe2e8c01393290d5e1d5408882bf0a5e16642aa86b30d6a0f9ca0281a3034a4b442018247081e0ff40ce95ed04760c0ca6b829f0d0e0ad40438ebb22be144a043ca2317560cdc56d4003816a1d54003877b0d5e021c2b2872f057e14bc2cc877f004e50642f58003038e0e7c983840b0792032450c80f5090e08ec52c86668007021c2f580070ef6009ca0c85650ada0afc29785990aaa1ad435294050efe0f9c3aa8213037a100c123840f24ba0c0c50c829f0d0e40440018bf484432964384811b9aaa5a52043c00717aa1dfa013c007001f10143bf4007801e009c0d3802702ca166c3aa800f004e001c0d585710ad24594056872f0efa0e9411180870c420d5a043c007004e15c400781ab0352134c0cf95550839001e0078027034e001c5798026800f003c01381030eaa15a400382f70e5e021c38086210efa0e946004087801e001c11093b4800f009c2b48755001e0b941aa84d7000e088c3bc86e5010e188451d8398810f0d543aa800f004e0b9400386e509ae1de41118569035618c408d85b90cb24bac93a95fd0d82021c26142e5835606a4921411b804e15c400784d7044618c42dc856908e610bc003868900ce1de41aa81ab0eaa1b948d88e5b0c561cba043c91b1fe1001e013812d004e15c41aa87550ad24a5c2168669001e135c1d2833303564f5c808865703521a043bc822307ce1554aea8169033e16dc18f94ed05ca021c310847316661774003870b118222fc95e92350f96046c361880b05b2) (q (ReplayFast.packedGroup 6 0x165c00684d70b6e03c40d1840d03de08ec07041ef990e16842c983a30c5619ec0f790e5209a0dcc874467b9f2a3cfc0f58f548c5748fc22e42f3ad1a154c17945dd8f121e1cbf7828c8b6f0b7c0068557990e22a420d42e99d2e37d40ed8dd284a7094cb4681e703c242ca16fc52f1aae0b7cb24807f09220ba40068409083513e63c48c4089731e2463b43a38f0e4a421ccc7890f0e2c7a174c75707464a3a16fc52f0942355ca7496010b42165c2c9800d0aea0b7c3aa84b92a020f7414a839905e60ba427c455383c207947a644f997c6202a1ccc3dd03921174ad58399049d12e62c98755052a00343aa841b08060724175d28f0222154a16fd6011aae16842c9800d0c6a0b7c25c824f07ba117417544b98c6a4d8c74b445daa120c8c04942eb9bba356c0f28e4085bf164c14a8d572c0253a4a6f800d0c6a16841e383dd03923ac41ec82772a160b7c17984d705d3190cb4642df9aae18d42d0863b0f1219243c3911f17dd094ebf2916e849f478453885cb14ed08ae31a8d1e835f192c902417d94d224820a0ce55003e58d2083c5972a0103861ed828c812718ac5b585cb16cd01fe91f89710a5d00362c98107037e041c0dc97010b2e1684083817d2e3a074c1da807f001a02ac0708cff0d0e106c1f3822b044a024c00b823b056a17741744093812616dca8480550cf60c8c15d82df1006596a006c17d00fe074c2ba8209001a10040a08017064a21943f387b70f9e141c1ec83dd11a206bc38490971f3a43bc2c7954323a506be8f490bf26ce162450c9192828305f403f85a12e3a041c2db95090cf60c8c3248257227101fe2d0817d2e3a041c0e985752ac22ea425c94e90942132c314845d009601fc28284ff0836089417c859102261c9472482eb09f2093c1298557035e1774838912f0282451a2eec0db0f0621922abc6490bb9117608394e90c5213845d484a10972558407685970b4205f4b8e81d3076a08bc026858f00ea395414f80a707b211742ee85570dc219f22eed5090cf60c8c2ee913302b23fca22ec64908ba2194a8e87838c8647b4823936723291b8602480431f8519f680091471ef244ec8b0916702b2034448b452b81b603748eb42e9a37e40948bd835114c9041e2c982e9036a041c174852b02fa5c7433e8c83064a2b0400b83d9254a485c6d892131ca238948058dd0864b0c94747467d85d21fac3a98a288a57041c17484d318d615c4b26829587b2485a083c2e902fa041cad085370a5e039c314822f0b260a5228ec6b10d76147214ac3d92549041e2c982e9036a0f6420d92a52cd2041c14a960109fe08ac2c8429585d205f4b8e852b085a0f64b348107020a00a40da92a507ba5c04086822f0c52537c14a872f0cfa374c6d98e531bea402c713467daa1219ec19186491bb919ee3158b6d0f062daa336c72f06be485a295c2890ea628a4216d64d22c90ca615a825885d305f412181c8851b1e1cc2c42078d0e109c103421f8652410c66790be843722448ab4209845a1634119417d82fa082410f841a82fb164cb80818302f9081eaa7859082fb068c0d6817d0c5213840d481d30aea168420d821b040e320c146864305e50a367bc900120e23bc491988d0840f12842708575040e0a3417986430a550a36324863b0f79081e25084e10aea19f4174417d82fa081c10d841a82fb068c0be85970352074c2ba841b044606b414643258e1238f2146c5a101ea13c403a828d0942320c11d8687002611445de428d85f20a3438482c3064a35ac7ff82b51fb6333a192c709001a08f43e587e906464d3ca84809b1e3d0a36006880b0cda10b411e87e70fd21f3c9a788d1212a3b1cb1f8f3e82fb0f741ec853501e2106c0d4821b044614bc9af84a129be53a40e9857502fa05fc19283550a96260ca8e867b1f0a0924370828d0c861f2c45882f28dc3289c33ec6491015152e34096bb08dd0d5633e829c864b0be49af84a10196018c2ba85910a9639241248325089a3a6437088bf10860d52370c8a10dc10c9617c935f0942197c340829b11a6534445e8325051b0a343de4325847a1f2c3f4832506464d3c3f895090136098c77b48d385f2128474c88bd117e0d54146c63b051922fe5fd823d0fd24d3c3e5832506464c0ca84809b1e3a11d478d47cb8c921f2c17948bd835e228632486e4908718ec4214891a0723c5c8f1884f231121964b2823d02b640b2430cec305aa417a421d0011de23de404c907090173c1c84b8f9d204a58f49a088d08f971f2c30085f716b91f2e5bc85f516c908867db822109d647fa3decef31ef6400c839809981322342372cf6b227a44dc27582e881331f443ea934f0f7a026419189b28dc33c1c8ed8f9d1bb2474a334c07d25590dc61b98371210d18ae2e385d516ed17767f98313226e56f489a45b7a432029c641452b9ef2528477844f381b236a2278c7870dc1135e3c48787152912b63198637092e584a22ec0cf01b63e72216c42d227910be61b9115055244ca216d1391dca44ecc128f6a86ab45bc779835520050ff66cb8fe086d7470487890992016467a1abc371259d0c4e7f980fb21910bce0868fcb23b63c8c8f6916f2186056c61c42f1877a0edc6194279874a1022110cfb729423c6202ac6c50d9607fa013d1c91f9a425a003c4ad0025000e00382bf0005003e07393c88007) (ReplayFast.packedGroup 6 0xa6e3848267a0de451457d912c84af22d404382670d12001c2f185ed036207140e1835d023616142c582e70c6a4b8c1b583d907ba0a6c120831325464a3c12b87091bb90b9e173868886d7001c0d8811b0b160c4c295435d89ae501437e83d90b0a162c27b43138dfe4fa2173c6fd07b213da14dd28b07c24a72133c59704ce1634232950084cf001c0e182b505620a7c0e28ac10bda06c4133848711b2135c64383dd17c612bc333426785620ad403880070bda06c40e281c309420264133824105361c2417290631dca43242798018853734e41c84267800e17b4038809903620a6c00385ed00e202642e281c3056a133c14f80870942165c2c980070362046c2c5858503860be40e28ac107b20f1c770844d018e13843258dd7117a44140ea90b68133135c64380c680170be4086800b01322bf208dc8650235021e3438597000e06c42f680870b1a228426b950b08ca2a64044c0891bf236ec0f88d52811302246ea81e51a9d02260eb81db1ae5021e00385e30bda06c40e281c30db61a1c2cb8087096e130454c866f1d3204340448a4d165612d412882e704ce2c9a173c5850c6a1de43aa82e724e5099e17c865f094201cc7d582ab04ce0f641ee854a84cf2fec885847508424faa128cc870a5a13c403a4089800e07143438597010e2a6408686db098219bc2f681b10942135c3aa8c8707b20f741e388fd055a2f8c50c85850dca190c1b54087800e17b40d881c50d0e165c04380f5090e24fc03a4087800e071456081c305f2178c2f681b10db61a1c25085970b2615d40258075010e155c044855d023616142c5863524e619ec8848251072210fc189906321923b9489991372c3211dc3d887c70fa61e9400c8383027d0946560865f09421c2477790d5228a586412882ab0f62090488e82570fe6099a08dc11b0e123fb2044c55709421b6c00381c3038a17b42cb8687009601d404385e30362164c43285850b1618d4939867b0bc618d43aa86db04a219bc25d80c9011213343bc841a84a31b6ca68825106ba0f74b1a452b90ca4a3c14dc64b0a55021e56086810d0e15d426b8c8707b20f7414d80a9010e2f8c3358a270f7a41d47ea8351211523f62c3971b0a950b9eb8d82e691a7055c0ad901a917f190c8ea48bd8092245a458cd470bdd1fae3f489688f7b054c11e87e709961f3c4688eb289971f9c3f487cf269e52c409e44258a6e14bc0738629045d0f6e3f3815304790d5e2978325a47a0f3a179c15301fe04f43e78be885d73bbc0f7c8d1268258620bdc7e70fd21f3c9a7817b0ac641644688fe882f73b7476880ff0f7903864ba8320807b1c9c5254007800e00043f5843103de1354aaf85930e0a009e8d88c82802f000421894e922ca14ba006c5492491001e00685930b2e07bc2d080170836001c026858d0b1e1dfc1ec83dd037206d40d1824702f608ec03a829f0d0e0ad40138c8308a2135c0fa84cb0d45009e11d877f09265614061835701c1001e00b841b0b4207bc2cb8593001a0f641ee83c70372068c123823b05d60bcc6418325000e009c1d1877d190e1dfc35280c7251e049c1ed8451007a2cd2013c37b0e12009a003c5a11906135c64380c7000d0bceb82923f2caa14440fa83a3159610945de837a85d7538c2698c6b0efa144403a8687084e0a56770844c83eb1e1c3c48cac807b00f45de90bf03ea3f1a00bc00d078e005cb8a840884af3bbc8d19138802f005c1e3840d0b4207bc2c9800d04ae06b414a8c83064a542c0888c7105d60bca12bc00d0b2607bc2d0840d1162005c12b88b58b1a1194a854257881a07bc0068257014122c61ec81bf242e0a54641832484af16842cb81c9293a33fc64382b10746095c3248def0e12473212bc257228a44b41bb906e90cb046c3848de48a5736bc0ea8dce8a0f06b47fc96b6802f0f741ec840d0b4207bc2c9800d0aea005c127971509ad005e2d08325002e14aca85921710ca1f9c3e7850711a22f8c84b48a18eaa542a448c0d915b900c62058030908717a47dd480ba1425a3a401c0d717fd1f7e2e389d280e705a4039443787da10da3e5c3eb14f102e606980b88f7b054c4864783808623f22cfc63b0b3d0ece15183b285430a84a5546e18c1e1f7a33ec15117e519ee24797388ceb26a48624495892a26da251c6d7094518ae1fa92f48b6f1bec4d1445d8de619d2216c5f91ae109ae371826a85bf1afc73d4295878e31ac24982952d3607220f7c59303de0b7c64382e98f0e064216fc52f29d210b20f7c5a10b2e164c00682df247e321c0f7858d0b1e16dc0738a990a6e0f641e383dd254a5f6426b82e90372103422e823b056a132c87791c903e6476a265c4cb0c5607cc7f58edf21ee437c16a8351254518ae78c8a2f23160b5495144cba222411c8f68f23236e22d48ca445d81ce165c54c923f2fb2164c952829f0b1a168411d82b506af117431d90f1204e47048cf91cb06ae45f2174c4a10a0a13842ba84cb0392558417486491bd235dc6f685592b8516de00682df03de163c2c6851d020d07be16f8c87247e16842cb8593001a0f641e383dd03de02ac07385051532140c27f85370b221c942a6921718e21a1426b84cb081a16dc1d1862b07ea0fac522462ba16644040f692068b6f1dcc22e809307460fd447744cb81ce0724265924483df0f7416f8c870b42)))) (q (q (ReplayFast.packedGroup 6 0x1634003840b0822030c11681b1042e0884324809922a9088604c85da842f1e243c38cc8824f18fc8b5411b800e102c3bf80c30236049c0bbc54909225c62093c0070822102c11a83c7000e104427884d70b2602840d681b11d623fe428384931c921a04115411b800e030c2c4858f2e76046c2c9840b0efe058402683c707b210442dd83b5024e04240d884930339049e26b828d0f0e049c27c8bc3066e05da093c0b1024e40ac31f8f7a824f190c093417789f2332465f83ef0709049e058920103b23d9208dc00708160f1c1ec841103a608cc0d681b10b1e164c63584d30b125cec09884a10236136c247877f089a1a0494b833301320a341d1950d0ee60884903411b98d6134c36d85930b120a52086c59700d1041eb468553218607747e540998746026414640c38b42001caaa8c8701e613c4035c59700d502febf685ee80171ca439596e5018617ba003c0070362001c00585a10b2602fc2f7972105d102fe00381c3000e002cab4955f0d4e02fc06186b72fda557c39194eb01eb580c5e740c38d6e1ca439186a70b22070c0e297ed07822f3a05fc00b0d5e16343bd82e881771abc35b87290d721c8c35381c3038a06f41ee83c72fda537c3148499017e050c70c400b800e06f4005409987d20fdc25c408788ee29ca020c6a90d761362005c007038a001c0d8804100160264003800b038602ec043858f009a165c2c983250a5e03d411d80751d721a1c15a845101861c2469c40c38aba43248998ff32272056414c40bb8082002c04c80410016163400381c3010e164c02683250a5e165c07a8075056a02ec2d085ef25925c8483b85dc8177192c08d40878016163c003858d0b12010405d8209010e050c25081d30bda049c3724087808202ec104810d0016163c00381c30b1a162408384c1098e12840a1813103a617b409388d3113622fc11e87e710ae021c39786431c81021e2ba872706660e7c043866f01860f9c0e983a3051a54340bb81ef884211d423041779e0246ec4279176824f0f64093927307ba1772093c727073e021c1a281772e021772083c0070b26165c020800b0b1216340e1858f01760824086804d01ea01d414f86850d0e0ad42e284cf2a4a050c09881d30bda041c46988bf047a1fb44b5811ba026248a083c1d30e120f64083872f1a7a3834727884f1b19041e1f3872706660e7c7708345089a05dca7e97c907460a34191950d25462c1c57a8b7b1631030e6439405103102ee020800b0133089420d4087ae3657ba005c007036201040e98593000e15d40e181c505f2002c2128087013202ec89c90631dca3fcc2538ccf226a525412040bb83a61c2414d906f1ffe333c9c98240813315d417c80871582164c11e87e70fd21f3c3e28099018641347ea908b01765534a4a90748187234409e80ff1fc502ee1c38ec681332b0417c823d0fd24d3c3f387cf0aea1c2405d8daf1806244c15a82d124124a3c04c40bb91a20bcc7f440998e12190c860400b800e070c17c81c503a6165c2ba84a1010e130405d810d045e16142c583d907ba0f1c04c800b1bba418c7f98a191296333a005cbfb021a3a6417c80c3001610bc08387d10faa4d3c3e287a7162a58f477684751dd5041e468813d01fe3f82005c2ad1432002c6a940c39b3241b4761906520d6286423a82ab10c24ad204cc23d0fd24d3c3e281070186026450c9075209a3f54aa6908a820f1f9c3e788d1027a132c07f8eaa8133030c50c80991d523b1476095b91d91030e6a5963d1a4502ee17c80872c02039c54c84ff09c208ec14f82b501760ff451380c3064e0e22061ce9905f2030c57e88d1199e1f44b218816818741b445e906a817702ec06a80db16423b647808f031d8e03ec10b40bb9d3208f43f4934f018602ec84888bd2125030e3f387cf11a2132c59040bb81323b3445e8ece8133158c401904a810f2b04043823d0fd24d3c0bd87090f7a41342b18ec6810f2b04043906f21aa0bac7ff40878e120b9483190c903de3b92020c0070362021c00380410b2e164c04c85ef0ea6540204cc7572a01021e0208593000e0d5c043408982e61f7a043c0070082165c2c98089010e121c08d804b0b0a162c03a80990ea61da42f283d507ca0f8c94780bb0c6a049c17340bb8a1602ec2614099810e046c00380410b2617bcb5f861d0626106a043c0070082021a044c0070082164c0388089090e16842f796bf247a030c012802307b20f1c1a24089800e021e2c985a10bde5c8426b4041800e095c0438597036217b404c8a99020e163402080892a15041e12b859701322a640438689000e178c2f681b104a201041b585850b1618d4083927480831a2426b8755280a1bf41ec83c70b164a3c02084de820f1bf426f82552af902660038257098253ac0e18e990bda06c426384a10b2e01c414f82b529be1384643835d0b1a163c08386bd0a3a0c0404c83831bba35dc6f68d291bd2378406b815911790e0e74c838302ae056c6c043838706076c6df8dc71b96036c45e43839a8a390470982d507310d7612b94df190e138414f8007098253ac0e18e990bda06c426384a10b2e0be41ae810d09ae12d445e836b0b160e0c7ba906d03d2434a1c1c3831ebe077482b438383ae07547a4436b80e62c9c58281e11c3d0d76a6f80712c06141427f85910e4a4912189c39f0811) (q (ReplayFast.packedGroup 6 0x1fc68187851a0101fe0358007076a1044205807f0be218a40708597041220943c289ef1c622c72070c5c71a32085c66286df0f364ea203fc06b0816104403f96570b2e43e408680e080ff01ac2cb840b0822595c7188593000e0ed403f820982d243e4104407f8536171c29e82f30f0a0a6403f823c85e7346410b927c85d70bac2fc860319750bae54085f514d50ba639982e485cf04dc36689e111cd0b9629e93812dd90a6e2fb85f5198d0a6638a871d0d1501fe29e873300fe27746638aef13d2302a03fc6910daa2b146db8b1c80d701ac03f82978b42164c0038295876a0f641ee83c7052a5c540d89720852b5c046438c8304ae515c14a829716d232bc53a8c4d06560fbc92f4297a8ae5c0464387330ece0a5c46f877f25ee17c445984e2852b31845408bd916ea0fbc00a425784ae337a03fc29500d65c046438593000e0f741e3807f053231345b48caf14ea2bdc66883ef0c06324a14cc06b00fe0f1c1ee83d9052a5c046438007076a0a5c3be841b0d4a1acc0de81b91aae136a14bc5d50e660f9c0459431052e0a6c690829917490a6e56a838516110a6639994151a42237c61f8c6125ee5b4214bca531a42281a14ac5a10b26001c66f806b2e02321c2d08007076a0f1c03f8257970a2a446398cc51a020b041f785c702e6491a03fc61d02ed01ae035807f0283164c0038785028109562fb8a8084a3297c2908a6a82830f1c1ee83d90b420ed46398beb19be2c6c65480c324ee34041298cc50c020902061c5a1042d01fe03583c707ba0f642d08593000e0ed45f68d1918ea338458e8cab0e6a0cdc2ec94570baa0af468794151a42237c1f3807f198e094c0a0407f8b4234643a5847d2d7a1a04683406b80d601fa054c78519bd01fe06187850b42001c4f580c3078e0f741ec85970b26095403a868700fe3f1412880a880ff0f1c1ec807e84ab030c1e383dd07b216842c98007014a01fc7e285e32dd2094436d80a881870f1c1ee83d90b42164c00383b517da346463a8ce1163a030c39a83370baa05a469083e72a1e05060a082430835090637b86d7057a546c44e931f0e2a4e72035c06b0481094e458923e84830f1c1ee83d90b42164c003852f2b422ea4458923f04821e1403fc5a1042e01fa120c52f116248fc00383b5018605040b496a9084908f66328c4318a22b642fa86d513b905066818c75152605cc061cbed1a3231d46708b1d057a0cdc2ea931711ad01fe2d08beb19be34045bd8c2080d70f1c1ee83d90b42165c2c98007076a030c03582b50f56547490482770db65afc00f8029028201d4b3486bb08f656ec07881c9252e106c0b4853907ce08ac3c28c732f0e2c6c9468d0080d7030c1e383dd07b21684003807f0372090c6ab973f091a08f426e843100d61a1c11083a880d701ac120878504a331cc1f98a908483340c5f68d0f1a322c742e58dc4847b1b6c03580c70f0a085e63983f11709031e63a8a9307de2e1a03fc0c3078e0f741ec85a10b2e164c00383b508360f9c10b806b0d0e1a0468380c70a9201fc7e2888d0be205a4045822b249a23c491a941d305108ae68c8c7519c22c742ea88ce818f031c2969497044327bc10fc78513d5031e9888651018e340c68c8c7519c22c7466384852dda1b5415e86f32565031e1f380c70f0a337c10dc5c71a01085e6e483e7000e01aa0bdc5cb19a1030e1e383dd07b216842cb8593000e171426384c1037a178c20d83e700d61a1c3409635003e01d42968d070186031e39e8785198a337c3068d0081872e1c5f68d1918ea2c7436a801480d701ac3c280a998e634345f59745163501ae5f68d0f18ea5d1458e4007800e01ac357840b0efa0ba2050d63d294e26ca035c3df00d502662948527190101ae03583dd000e01bc87c406b8b26028406180070822102c03583c707ba0f6464388b1015216342c58a7f0bc248fc04c84d716563fe475884492c6a0adc34486ff2fbd02a604c8c870642163c26b8b2b036248fc64182528143001c03580c3091a10442058099190e02a42c6858b0a2e046c05084d68153001c03580c3091a10442058099190e0c8428c858f02360dac26b40998c520382035c06b000e102c20880c307b20f741e380a9292605ec04c40c58a925c6204cc4b103ea085c2c985970a4621e406380c50566074c01180992cd2086a054c06b000e102c061821f0b1a02a4110932b0efa5c14352859307ba0f1c1ec840b082217bc641822b1d623fe42249635266d08ae0508a5922d642fc9018fc723d244341b980cf052d0886054821f0b161634003840b0822135c2c98b2b23220902054c21f0b160f1c003840b08225c041048183042e06c42c980a8843f001c20584110efe07d410b8523051a087c26b80b11f923ed40f38f76843f001c205877f0b260f1c20889750412060c0d880a999060882035c007081602a4258804b00d505ee3aa970105c502a6003840b04561df406180a902371acc35281ad0362136a054c00702361614115875507b2102c06182ed2e0a5c042c684a1082215d459580a90b26093c11e866d08161044595817b038a149c10f423d8f1229b20bdcd9305f205ec293903a82f708f4325817a8457046c2c5858d000e102c20880c3045618d42f1824189ae085c14680b10482192429389588483176c7a681df1ef108ae1e3811b0b16) (ReplayFast.packedGroup 6 0x9c002c1c31c76002c6f980010cb2196c2388e8708ea012400280391ca2056c33982ab2606484c0e98e2528320ddc6d841c38386071400583958cae196434486790a6e17a457f41c5838a0da632b865909ad0716c3381c483ff24f44f189cd12bd071639583690b8a0ed400084310d5e1adc35c86570d4e5564005859b038a5fb42f585df0602106c1e383e709b606443bd8003080a17c40459431072a137c68681ff19ea31a47d28a8689bf0004218813719522c6c7858bea872b239c46f889f24ae499c1eb839489b7000421886570f0a1e1c6548b1b17d63c2c68644d7856a1a22267c2b506c913369a383d526b5132e0318536898f131ca0b808a898f022cbcb8a52898718d40068636896b255c17e8cd9102a09ea03fc07f096a3db40f49064896b075c0ea8f408933143428b41d98932076475a9066896345041bb9126895f5ffc89f44aba0a207747ac41d983be07648284499a296428c0ea90fa891f0ac4be34487800e000a219c2fd08660c0a0c9cb73032600ba110c4f104410dc67e68371213d11a60ac81551fb11196073962888bb09eca95827688930b54131444188d2164221fc59700e910be6ac906488572eaca23406d8dc601b20afd51d056a1b6c0af42e184be1b441704425a10a30820cac74303290f7e1ef974488231484bc143fd8f0e0fce3c28cec87e31e145f543e58f0a1e1c5f541978802065a1f0c28b07ee1bc432883350e7e0f8446595cf104215e41c043e38e8e377a1f0c6f907ee0cd4a28975a87bf0f9c40e43d7857a0b0455043d5a69204721e0c3d71c62107218ac31528a90eae14084288753336c96b8ca2873f1b8c4b142e78c9e0b9a1ccc6db07310bee37182fb09b10e662239634846f23cc478970b13ed065e0cb82371de90e4622d845c871314eca6a43878802512a1c1c747067223321b9c4471ca9085e4409237042d0d760688a6686af1cd44c49414868b38842a2432788e23e64215429ba19a07b483341eb83d60a6c8ad41f983e6433c0fc9048864b01e441f421b800210c45d7417b82f6175410d4313a1622e7c17e42f3806a00cc75b417b82f6337a128ca5904a10ba68ec910f23f23c8482282e923d50b5e16b87af126d0ba64de92db126d0a5e14b89fa83d70a6c0f542e3a38e3ecc18791a885b3006c00f80a7059e536a14dc29b1a5a41740f3905285933bbc8a782d9223907ce0f681f320d10a9e5cd82ef004a143a14dc1d903aa42d214cc1d703aa3d0a14bcff5076e0ef452a429597be3cda12bcef317ba3a9a12acfb9216a07748ad425382ba08ba00bc01723a245620f5d0d903d641ca11ed781197108ae06a8914843f38c40d7421787e2120a0d7c6e319b24be426e82c9058a1102063c1af018d043624884970a5d026604c810c835f022c1f681ae84132b541de8ba48373193c39b8cdc835f0fe4529417996462e620bbd8432f2a338a0abc543095a16f20a1cb552619050681e91e706a24632093c1270baa175c64241279952174c66f411d97124d4463b411b8c86049a086ccab0a42331a07ac35105aa2aaa062c0010956129469d40bfa1865b7488840898dba309a03fd04f1eae0774865406b97d6172c5ec4017802e077c0ee8fb6802f42cc0f18f4c80171684005806b0d6e031430e861f0c3601fc00b8511236101fe035800b0d6e031430e81910bc60502005c3dd00d6619c2c9806b2c9a1adc353800700160a5464397ed0cf214d2005c06b0e52195c39183d90cca01fc2c9964d000e15d40c880bb001616342c5863509c2087cabb80010072022405f81a9035a068c8b28c831c76383c6d88e871b1e37cc69f8dc308ea0544bf540bf823a000401c80bf036a06fc8b28c831c7636c47438dd11be6370c58740bfaaee047400080390226602c6418e3b1b623a1c6c78dc308ea0eac0a8962e81131adc39186a7038606c40e280f5017d002e2c9806b2c9a002c74a8c8322ca06e43248df6801701ac394982f0b26593400381c3037a06c40e2800b308a022205dc60504a9022600080391c7e38446c88e891bee350c1538157009211d4bf5407fae0201ac0038191043e01ac2c9964d0d6e1a9c44b807f0b1a18a404497ed028102263919603002e53a40e18bce80ff01ac39486570e460f643328593000e01fc0bc8c831c1e3a542fb948719e901fe03588970486164cb2686af0d6e1ae4353865d0b2e5fb404489c900ea02ec8b2980b037e01fc53e4089a9d2580404440e18096014419040a98a7a4dba044d183045e01fe02685890b1e050c561406b878e0f7c044807f0eaa01ac2c98007076a10442058297190e0b8c3be877f2e0a555435286b30b1a095cbf6811b08622cac53a8a6b1502093c1744089ae0201fe1ef8593000e02a41da80070b26165c035807f0822102c04480e10b16186caaa92e5021a1754399878513de38c40d7410d9a322a4410b8b85198a02c48aa864b1f6903861da80070b26165c035807f01122534718820908161044070817704a50226044878513de31d45498d03018e38c40b9822a811334646398d011522085c044407f8b26001c03f80a98152338203fc06b00fe187c4a68597000e0ed4208840b1c62043407082098baa1ccc3c281af98ea2e1c58e8c2305821b5419c97b481c3346410b80e0821b187c2c996f904a50386aaa8cc50c0206bc8ad407f800e))) (q (ReplayFast.packedGroup 6 0x19241a68fc71e6615bc28b427d833a07fc202840307ce0cb4197843f0006294c5a38c59174a50c409c87470b4231cc3a5950d1c6229442cc8681189a31a40e1853b1af221ea0cec5a103fe102c2028403081e0adc0ce832f078210fc2cc816500060db45298c7318b2313412d8275038631a42d5887e833b01bc87c82b7243e0cc4aee8755080a137c20583810806103c18f83e7033a0d9c01883330d02294413e800314a62d1c6088c5884fb1684643827d270a19da13ec8ad0f3a19dc145827c833b16843aa84d5059e164c643819d035619d425f8a5109261a341b58a550f12294a346c49f0666543433bcb490f122d1a25fd4050dfa2412249c493097e229445692d50f3a09f45a48a0f167e2d0cb688b4084fb1bd44778665057609f40588acc897f1d149c28677168e1bb459f40a98e6602a2249c28b06ee01fc507419d990e0734b8a819d0926221c64191e923660ddc85f42cf825a496a0e5d2ef029a071c0e5802900465a6416784be8bef041c3b2880a87030abc2fb41ff8806240c975806708161014201840f07ce07fc1c085a112be0ee41dd89431232256c34480b500064fb44a88c87135210c4399894f040e254a1c0c31f06724bac027804b0b421a344f1890f127a1d1414586f505821994407880d104648d41c084832f3207a47b4468da5d60ee434688ff126a249c3a28939016a000c49789a913ae24ca346c3bb07720b04346874505161bd495f86648d1b4bac0108067120e251c48e89df0d1202d4001865f2d3e26b464389a91382319c4ce41ffa5d6012c026840b080a103c18f83e70d1a0ce42d081ff0d220b044e69379120e20e4405881127c22674310838513851a4619c92eb00a2012c02688ff126a0e1449989a90d3224c4a8b892c8d1b4bac18f868b0b4207fa345c4050f12022a33cd2bb26e6179a336c66d25ce0ef41dc8ad08cdb318c58583b717b5199e07c85590231199620b841d07ce4df2054c4850b9e02a2261c61504090c563a18314846f36942f184c2827704ec11b465d8ea25ee232dc54918324b2232cc40310c650b2306c5a10c19195e2e5842c8c1b323c3c48c8c870f06041c34607839a072cac3945d124909fe15e8337076e09fa18ac45b0ca21d4429f84851196573ca908869062a1a321c4c6510e860e2447145f7a7264b2a2f6c7dd136517ae0c195f48bcb1bb43cf45dd9612000c58645db87762e141db80b5165d176603893c88ac7338463a856317d907ce1dc8bd083d711b433f41e783d6079c0f945bdae6608c2120c3b70481160e0ae83668afb0f1c20084168ad70f744ab456382e61ccc19b83b90ece00ec46f86a12e590da63a383688ac3276c926455d8df2520c15d922c87231d0c1c845578b2e3eb20afc0e726490006000815e85f7000417d42d980020b622a9c001173d152e00097588a8b000485e403d800200f22a0c00123f914ae00095028a470004614451d80022a7a28cc0012e35145e00092168a230004bb8450b80025afa283c0012a01141600092d889f30004afe44f7800215aa279c0012b4913c600095e68223000408844e38002150226fc0012a1512fe00084be89b70004a6b44d78002235226ac0012525127e000928e88e3000494243e580021b021eac0010e5d0e5616092c086d31944a2989ec86c702c4160820486076034a318cb086030fd4b6642f186460c6211bc23724c50b964c4876685af11f42b0852310be219c27741138e3e044a169d2812f810a6e7d18f8706ee3d1213ec2c1057627f20c9d5490325092e761906f094e41aa0fcd2e51425076e14d81db03c241420f9c1eb03e607e4696905283cf079c0fc423d871e0f5210dc5990475081e2e382e483e7076c0f941c586725e6a08dc63b0235070e2ff9432837f164c10341ad8bf623820c8c739147904ee34a869282271d0c2c1408f811e127a087c10f12c103d63038aae818b1d0c2be406b8dfa04ea013c0d705ad0006aaf8000800b0eec690400181ea46c4013800502ce031407880750d4e1dc400084310e5601a415882b50a6a31ec1b281b30342361c6bf961f190e0644089878700d5044e7368e3b1ca238947078d8f1ba20b4c12540f5800a06dc013865d0e560d9c32b81bb297209f46bf80c501e21a9c3b68535072a321c1f28190818b001408b80f52362009c8e78001086213543538771000a1ae4395836906ca0bfc08981b3035a03145d887ff05e2191473341ad8d721a9c17f872b06ca39b472887051c1e612c1a58ab682271ae435382ff0e560d94000843109aa361c6bf8c831cda38ec3828e0f05a62ada07ac027239e001408b8005036e06ec32e86b90d4e0c0c32b872b06ce09f407a8d7f04361714357876d0486105414b83e70226164c2ef84db03221dec00185f117d62adc5d28fa517b1044e353876d036e19740dd86b90606195c395836704fa35fc10d81a50d6e1ca42f7961f0226170c30e87850321044e000865717962edc21a8be081eb1cac1b394b9043600042188e2f1b0a380c69a966101ea3912013c00b000a009c0da8d872c3d009e0de8005b0ce1074c3381c3000210c40138005037e4592002c02706c6070c353876b000a1ae40df8301022608f43248db88227070c0d49286804f070c0058d8700ca166c0b08027000210c48b281ad3016044a013c00b0386361c03286a70ed6) (q (ReplayFast.packedGroup 6 0xee4518838107122a3437e84290925025664380032e0616841278701190e29d45488a7b2db20ee451883812c0a5454710849281071bd414596ae8103020403f8094810316846438073033a10942028755063e0f9c04087790c3a4f7c08680830f12287c4e68a8c821b1d445488a09144229b45418a8f057a1b2c24292e081070eec3c48a068103321caaa806f0aea01cc2128405081e1d54a02926b0a0e0204321863f04cd0206040864b229241cc1bb9130810343048f58377236901fe2c9807f00e610940ce81ff080a020c19780808107501418f85a10006287c5468a0701062a4203fc77900fe01cc0ce842503fe102c2028403063e0f9c2cc85930006287c0868a3114d61bec3aa85a1152218c41dc86790a8627341408ee103d62a32086c003143e0c7c318925515220adc7188a07077627345468681025a273a03fc1ff07ce10140ce842500e6321c19c831f0b421664b818e3100062a445038a1f15020eec4e685cb151a00143408731150d01ce212819d03fe102c202840f0eea0f9c2d0807f0b2616640a590f90b7601a4718800307ae01cc15f97030be2043408885dd160214fc2e5921a82230ce41dd8111070a3392088d41f106e0eec19c81390e1a42a43228004821b0ce458d8ced170a34043e58747027214fc4f340738b420c7c0868631280a1dec039880b0dce049c2ed83bb03f104361eb8339063e04440868169073a20e4403812707761b5440582db0b62096c8a886450c920b22093caef03962a82088c31f198a2e140e58169021b177c086407f82220b3cb8186770b4210940ce81ff08161014207831f07ce049c03f94050ef61b9c3458073101607e45978b85076e000c2778aa283f3072c45d8cc310720a2cbf4407f859e10143aa861d0a9601fa0f2c79d0e4101fe167861d02225c0c2d08425033a0c7c1f3800300fe05a45c288bb039620dc6588cb7264e070a0e5c2c12d5a22ea03fc2cf0c3a000c2f8812702225c0c33b85a1084a0674205840f0eaa1dd418f83e700fe1e2c47d87c50a2e047c0e5834d137a2f04597836317a5072e33a813916e25ea465b4127859e19dc0ff840b080a103c3aa84df024e5c841b58779092616d460c41278eaa101426f840b07020b3c33b8425081e049c3bc861d0b72124a093d7032aaa049c0e581e51aea18fc83941e583ca192c86041cb8ede192c79d412786063eaa088c2cf2e0619dc212819d03fe102c202840f0eaa049c0e5838109be55540fc85b10b6604440d594050ef63eac40583d506da4cdc1dd833d106a09d433594fd04960c0e1bb83030ede192c7b4430383ba07dc898424b86064aa412581e5217643042538ed486073cec3218f4e83f3072c16781270606103c33b840b080a5c841b487790925072e1678127081e07fc33b819d081610140fc85e3039507e6b90861d0aae165c4058e3107720eec3c48ab68397049c2078403059e0c0c2e297030cee10940ce840b080a1d541f3850d0ef216c40fc945d039615140e341f9863e10ac33a81390c1a1b4c28892ed16b614bc29081f88a232ca4bd48bba88570ee4297842b03f1143620797030cee10940ce840b080a5014935852f06d24bbc40583b908561dbc7b88d7486d30dac6b485c286071acc2d7877a824f103c0ff82cf2e0619dc212819d0816101418f83e72e2a0da4093850d0b7216d460c85110baa175c5d68c7906062d3a288c40f081610143034127881e101420582cf0cee0da43bc85f12e2a100cb818425033a1d54093868b124a45440b484930b56061c2a2966e89271d542cd816506da14440374127859e5c0cb8a85a100062bfc92d853506624f540934369ae2a1dec35985bf25de17da167c19d084a07fc20583e7059d0c0e1dc97a8859f16841818493059e0da43c4817a859f168468080030dde0b042d0831f190e32f405893e10c06149c409879d2646231c16743698606124c1b4878919a10da639985a50f120ce43a88ce50a7633741b4864f2871169619c8733000a1e2458484ef865e0cb421f44938b422ddc3c48b748607168418f81730bf21694049868d09260c0c5518889065e0cb49939647087e2dc2249c5a10bf21a340b9833928360ee424989d70e8e1d1427783810f122dbc25f8b8089272a6c2498b688b4b17e40b98339058251e441c883b10221e6c9f0869128c6169418187891996321c65743038b4a518c1818c8719991a4619c9479106e17e42e585c71962321c66687470272334c4cf468d857a3e9490d853d16d504362a186070b82191408681f88d175064c0c97208cef1014b8192e48b571d6c1dc83bb0b562e741b18ab08ceb414414c90668a131d1c28445ab87720eec54b44ef8f122cb2249c32f065a10fc00144258d160674202831f07ce022c2d08b3914860b042778c17058216842498c0d084a4f84bc9928889df1bbcb818c0d01624f84409879d2646231c2128603059f13bc347870a833b100c0ce82cf05cb16845fc42cf8f122fda13ec5c52e29067620584050806103c0ce827d059e0b9497295550f12294c5a38ad5174a30fc1de80b11f5e192c7b742e5990e0afc31085f100062b5462c8ba5286231841de86d50e8e1cd429f85cb05c90b3e2d0840318e60b3c249cc8700050b3e2d08403081e10146398b49033a2e9c52a840b0eaa4b94aaa8c410162149c7d38f771f5e) (ReplayFast.packedGroup 6 0x6be00081ae896f000489444b1800216ea254c00118890e7e000839e8933000469541178002045a24ac001183108fe000823e892700047df447180023ef2221c0011d3910be0008e9088570004742426b800209aa212c0011d01107e0008550867f000419f43e5800222121e5c0011ce90f160008e7285b300047314069800201a2167c00112d90a260009496844300046b340e18002392a050c0011c91020e0008e3880eb00047184067800238a2032c0011c39018e00092b8809f0004705402f800200ba026c00100e9007e00f8f9f0961007e2179068803710042bb400180021dd400f4001809a006c033800100ca020a000c01b0002132c00d80630bd214d438080a10db6111c0278c7a81431e244ea40018036018c050828913b214d43aa8701000227aa050c4cb0035019e02680670106197c975955c8107265c144822080cf006c032c4a10995014636782ce809f1d5400d953305b1013600f801b00c614d464380648097074c050401b8036007e2d0822080370144025801f0036013c190804c809f006c010804d8f1216844d240218c4e000a00dc01b00a2012c4be89a10bc2038438086210c4e18b42f889c7085626ec485895b1316172414a92cd13d5007e00f849300364bac058802113be25f44ad833919aa0e841f2402181624bac027804b0a4e1e247c585a10886278a00fc01f08e24bac028804b0042277c48584052e0210948aa89bb138e192c27640218f121684975890f13c624f44af84050516107a00fc243092a242a00ec139215d006e00d804d003a1e24a07893c803b006c201847125d6012c00e89071bfa267405885271f69007600d8403093211c49758063009e019c3a2828b235a107c384919901061a24198877f07961684bb0877d10c60f142f887010b260ccc4cd8945133224444ae401b8806126423892eb003a006c00f802113be24e4145841f1bfa60b224cc40312b611c43be892900961c04026894f120202c483d8fb488e311c4249849912b60fd4026890a8933124c238849907ea16843c4895e8933013424ac5a1127d124e49c87890b4224f2238c47112fa24e41f4895a88e31e2423885a1130111c62388493127a0fa44af449387ce1df435284870ed911c62d089ea883f0144027804b083d110e145895e8857014402584990c610a6e05883f50535109612181832eb90136025804d048610040c0822c883f3e1c8d584e52359103e1ee851a87cb26ec4d489c6878717d49c843bf8a921d5c94b439d839a5db40e8436d98962a421b4c7451701000624680b5060600021b1c6e3058a0f921b0c0a721c10a4eb8892e30526165c77c4001800248ea0ccc1990be631821afcc7317d60edc58d43158e765b82184c6232df10c1e2ef86250bd50c0e05385e9088e438217cc2c106290b7e55383bb172d0b3e29e84810af50b269c780a729be55544c6806c842f0ce43a08216852b05cc29f833907d614243af8d3084fb05cc569883d16bd09d641e8ad282771cec29e8741066a04ea133d0ad03aa454a12bc5930005093e30e800284970f0c19d8364845719ac1b0855309ee109a10fc00b24b507fe1a68307258907e6a7f947483d715a41ea41e386be0f520bec37702a6523a0a7c07b1d0504362c483d48137026c2f483d1021a552497d80a7081e053c61581d0829f026c1e882c711864bec15980a71a5605947159804813704341e894fb01360604ad5409b87a2397c086814f0a0a009416394fb03020614371847103c64becaa480a703d605f410f81f9034a100c31a80a707a20434a7d818125f6107c6c984a105a20e3cb44880b2d16026c0ff8faa843f4bec05383d1043d05f61e8810d029e141401282c729f606040c286e308e2078caa492fb014e05f410fc4b703f105f61e8810d029e14140f1954925f6029c0be81f9881e07420bec1eb0dc60f4408694fb0302009497d841f058e230c12688d91cbe053c282818508e2078caa480a709420b440d284bb1b260be4201863502fa45b47799163172211e495a41eb87a2397c086814f0a0a009416394fb03020614371847103c608e405381d109764bec20f84b711860934aa482d1071e07ac201863483d7190c11c82f9141627fc0fc81eb077e42247a790c121762104152830883f3192c8f541eb877e55fc96241e387a253ec97d82c7118609b405381ab2b5a5554269414f8d660f4408682c7118609b401680a7029e4f54a7e85e90899053e97d80f30a6a4bec1e882c711860acc371875924fe1a22086d2fb07a2397c05386e3030a0b1ca4c82df0a3a078c0f581810312107c94d802f0886136426e81f9035606941e2840308863a6437184d909420b441c7955500d2125428084fd029e27e4977893b021a3eac4058257043e2e447bd913122d2458c066847525420ddc839421f81aa0a5404d81ffab1a0efa086c10d1e2a3bf476a8ebf1e220d3473b410d821a08ac7bd41f98e5a555427e867a83d74bec0c280a707a249442079669038d06161a18185278d078e16383d1014e210ca4c41cb8bbe398a0cec5e9043d049e3a280828223078c1888e46821b53b4aaa84a109c2528204ad7a700e9020685484a9215501ce0ff8081065e0cb421f807280ff09f4127407387ce101420581ff033a1094039807f010202542d083390ea2000c5358a75152229ec39985d52db2))))) (q (q (q (ReplayFast.packedGroup 6 0x4442e86510aea02ca024c05d007e3974328948b0aea012442c80b383de163c730404980ba35ec6e080fb007e397401c86550ca621342c781511cc215640248e6b0f1e01ec0dd8d32810f0174108894880bb00fc72e80390caa194c6f1805d03a602cc6c180871cde089c10e8d5f1b82010c067807d01f61e343f3896481670574043858d1cdd021e3218de280bb378c4a48292807f02cc732803f00ba378c32089491cdd017601f948b27fa042c68d854d07a900fe01f805d1b8100fe0e980b31cca0a1c71686532baa0424c0c9037043239bca628e590aea357c73083112c2e1f0401f405d810e378c0598e65017201f402e40b9810e378c0598e65017201766af822700b902e60598e65050e38b402b8641022239bc1148e58810f074c0598e65050e38b432a86530ca235ec1078211041a370472c8e6f1abe021c188804300fa398405c94c50f7203dc080878f006a360a059c2871c5a346c0b08de31cfa35ec14f8dc109be074c107820d1cb2357c18880d100fa02cc3dd87fd044a0ac470d41619a36137c1438e2d01b605840e982af02ba2f242cd8d831b82155480642af8b1a0a4e3218e6e844b1954328828f061a0c3c72c82251abd0a2603e878c850f0a1c0b08068850f045c6f18e651a36058415b90f90512357c0758d330a56194c2ba858d0b1e39bc7308b930f82585a132c6550c9e0d44132428581ba036c7328e2d055e12620adc64b1cc9056608b8e2c82a3194c327843d1eb61284ad08e6480bb1904737405780ae378c0ad8e4280af015c6bd8d9f02a2067c6c1405780ae01743298dc11c8605640aa8d831b3e139ca2e815d1cde074c10685750b1e357c73081f989d607e213fc1b31a65064e201970482f31bac3768cc882270e8409c861508b6044a0b6c57502724bbc30c8fd706963f42031c3ef090a183c0b9832b0e361c3c38a871d2d5501460c78192802b1684031801500a2026c685406380c616840b68179306e34620bcc06302f20a1427e416d850a05e403184fd050a16840bc8063002a122402884a118ee2e242d0827f02da3092130c74f101105b615d8d190dde27d44f8825f0da2193c3a78805101e22243d482dd05922a542fc83f528c62314178816d050e58f413087ac850b171c2444063802a2b6458e805125e6018a13fc84728d908f63c48b1c82f32fb43c4803b8b422fba00ac48900a2005401d8bed050a2aec362838f0a7a197c55f864f0e9e369c5f785cf0ece23940bc8a01119905e632f8abf0b9e0e3c38c8179000902ae3a784850bc900ee00a848900762c742d08d190b9e13f201dc015071e122432f8abf00a212842d08da70076018e3c48b1e8077171c19b853d0c9e1d3c13f935324ae216ca8d803b100a201c40f88e7136a235c1ba8c2480774d4c92b951b0a7a193c19b874f10b60af412f86c505c227cc98080630f6a21141ff837506b22e2200ac051245e1b8c244853d0c9e1d3c27b848b002a2fbc68c83370d8a0f745c482c10b8e00ec40889e1199202ac0b4823d106e20ec4fb879b2ad633c49ac82931a2d08f69178b8917de0e3cb9a88bb30a902ae9178d1904860f745f780a70cbe2afc32781c7022a02ac3148cf1291a21c4a988c248157029c12183dd038e4a949178b890dde197c2de822f07ce02ac18c831f25f20bf4162954a8077122491785c704860f740288bef066e029c29e865f157e20e443b888b0076071c08a855e807748bc0b4823d2ae5005697884890b9e1b3402884f70916029c32f8abf0c9e0cdc1dc876711ce239446f887524ae00ec0b4878907ba090c5c381c713c2005408a92a5198e0f9ca46982319dd00eeb5c803a89ef48bc1c7848909ee122468c86cd0b9e158a27bc173245e14f43c48bef17120cdca3c883b0f364cba245d22f178912262808ce086b7172c27e42618912122c3c6425d8f2656220bac5a119c5018e04b83b700f6122c1ad405184c213dc0288063113251b4574922f03e9018e130805109ee05d461a8505090a320423d92f7191214f439c864f0e9e302419a953110b632443a28ca704ba48bc1e88cad2e220094a7d816903025b7c2f8806284bb197c5748973077a146a0bac505091612243509257191214f44c889950d8a1ce4327874f066e216c2d08cad0b9e0ee43b3839b11ce05d444f92d304ba00442868747181114362868745181114363a492ed16b1141664485051922143461a85110a3716846564511a5ee14f439c864f0e9e173c27e966324522ba40b493c70666216c6048745194e0f44a7d924f14c65c443078c808a1b1b14327874f159e2d62282d2f70a09142630585248a0b171c464426189ee014439c84810a0a173429482608a0b13dc280c5a10f12338a27bcce109ee32aa27ed809282913de29e85cd12a901465e68bb90cbe2afc2e693b30c7e01421adc53d057a0cdc1ad839b107220ec44f879b246215642d4413b8c2204ea0ccc19918b1123e62c8c612c8e4efc98640bd968e1e242d08b48816f02f405b44678dfe119a182d6a103990a4e97182932726123c05183048337066c68185f319dd13be26a812e879b0f3423842c9848615f2000c0010591025600080948137000404d41cb8002072a0cec0010339136600092708997000432d41938002064a25dc00124a510fe000843e878300041e0434580020d121b9c00106e5) (ReplayFast.packedGroup 6 0x108caef8e6f007e0354024cd571bc5010e01a8d830022367c46887d10c7a4d3c6f196192c96370201fc0111b3e00d46c180f90066003402284e109fe357c066807903ee00e201bc00d0032558472e40358032397400686550c9e05942b88035006e34cc26280ed00c2013470095cb05a2098c3f7805c806f006472e857102ca00340088d9f00ae193c01b8e2d01e6126442882b30092390c70d8e010ff620041bb87f10fae569c2cd83470aea04bc07b813e806f00d40b286550c9e00dc3df8043009a017415a87fb1c021fc42244037806e016c01a800d0022367c400805d01e2378c02c803f07b5010e01a800d01e2378c0218e6100b2039c6af80191cba346cb0389b309d60c3c7378e1b1c2a161450a403f801a006472e8035100201740738d5f00f203c46f180590ae200cc0088d9f008a195432987b70f1a26cc07b830f2cd2293c70d4037806a006472e800d0ca6194401b88570ff201740788de30086398401f84608093059400680111b3e1944079849910a20acc0244037806a00cc0088d9f008a015c3cb80d501ae05646f1403582ca003414f8499017100ce00680191cba00d401b80331b063804699806181da05942b88d1d009900fe2ba8e14801b00340ad8de2801b006472e8e650022367c02280570caa194c0b380851b8203fc0068d330066036403d878f0f1a1f0c3d680611abe038c026829f007e1e846c184772c3252ec5e38e6080c300446cf80ff03d2018201fc6530caa00446cf80851b8203fc0068d330066011403d878f0ff601c414f805c801b00340d98d82801b06ec73580111b3e02146e080ff1cca011402b86550ca600d40068555023209743e1807700fa357c04380e9007e0302006c0191cba06ec7358085001a59d422894072cb21704641400d803239740dd8e6b01d202140b3865109a2587c006877109761dca043c6391cdd02160d28e650c8a39aa030c0d3003239740088d9f008a015c32a86530f1e00e43e884e109ca04f47308575266500e632a86531f81006600c86530c9e02cc73280391bc6018421c84a12b4101860598e650072378c0b380f1009a0a7c0308d8308ea021c73087fb11ba1fc472182651c0100e60598e650072016600880591b3d00e672180611b0600640088d9f0c9e00e47358559121252d41e98e6106ee15d49378e1a8073194c3278019019634cc01c84a1087211d473080b31cca01846c180111b3e03e44b487e92b7e11946af403981aa02cc73280111b3e01846c180f90072021423a8e610cc2357cadf87ea819702cca758e64810b00446cf804500ae0214a768e2c816701846c180190ca6193c23c8f5b087215642538e6b1a6606ec3258de280c3059400c80390ca6193c0308439087612840598e6500d238b472180cb2b42378a065c2ab0022367c06d85d32b9a39ac0d58dc08167193c329801900c210e425384a51a660704735406182ca1954327805f08f211d47328e6100d238b40218de3010e03c43fd88dd0fe2380413182d504fd010e0088d9f008601660ea81dd03c237046af84f51cdd010e0218d5f01ce49e4149404382ca01a471680111b3e010c11d8e4306ba386a021c6550ca203b469980431c360c3c2f6828e80870d5427d8292803300e40088d9f10a6212c42688010f6e1fa40218de30032017c02d847908ea399473080591c5a01846c1805d01ce03b46af8d3303ba26ccb03830f09c20d5470d40618022367c02286550ca603e44b2878d03a6077403b87111abd01760088d9f0caa19440b2823b1c86608470d4059803211d473084791cca010c42a87cd10961edc0088d9f00ae03cc03481651b06199c735955529d6119493c84e11a66357c40596068033010c6f1884b0f9e215401c80111b3e02cc00c8d8302ca016414280cb1c3637040be8e4280b300e442a80111b3e011402b8061017200446cf804500ae215401c8061053e00646c181650932399402c88791abd016600c8d8302ca21243d8884b10ae00e402c8e6100ba03ac6b08d3280b3194c3288058803300e442a80431bc621343f48019019d0166272845e8033010c6f188550f9a214c3fb80111b3e015c02c80db01aa03747168d331cca00643338e43068e39ac13284c9054e3802067c965016700446cf804500ae07540ee81df1b82357c72c8d5d1c5a036c0598060819703540d38d328087214c400808710aa00e40088d9f008a015c02180cb01de018405cce2d01670aac7214043808639940b388531002021c4258857007200446cf86530ca2017473095fb08be39bc27084e5007e52246af405d90aa00446cf804500ae382414f806101a6037c6af90f91c59010e0b388531002010c2aa884b10ae00446cf865101e2587c2ba81ef00ba3982043c0111b3e194423c84751cca39840b380f100bb08ec46e80499c36390c1508e00808721543e680111b3e010ca668d828087212c01c80111b3e011432a86530366067c6998dc100f603fc3c6403f8022367c02286550ca6082c10a8dc11abe03fc14440118022360c080803f298a398201fc05d0022360ca2e820d1abe05742ba81d3010e39bc6bd8dc1007e3974329847503f2033413f401180ba35ec6e0803f1cba00e432a865301f601241068d5f008601f43c6884b02a21554b0f803f1cba194c01c805d1af6370407d8049041a357c021865500fa)) (q (ReplayFast.packedGroup 6 0x28c2064c0590f1201ac99583e700e610145188681150e1a14ba28a0707ba12a2035c0590f12307c5468be507d231b4b8097d70bce33ec6758cc11076172c3cd97c080b30a3c14285f107de1e240e9808b02220ce4160828303e609ec09c874700b201ac5f28bd92e062efc37d80b110fa4ee431540598f12074c045828f07de04441428283058217c40f9827b0e8e04e43aa84f1071e0ee42f38059106e20ec14093270fc6070c2c0857f08a614e41ea80f7079233ec66d970319820324058829b1e86081410185df081a05a451f427b87de04445e88ceb0d024cac3428ce900e65d1425483dd160107ce3c4827b00ae07ca141c789190e0a0c144428f850a17c43c481d301160fbc160828f0b9609ec90d87630a7a018c1438c870b2632ba147c1d3050a0fbc3c4808b02220a1c144c61d0b16161407b8cfa850f0f6406e807309525e9c0968afe850b0fbc3c481d30116044415f94050efe3304039828507b210742548239048a5e9c3708071033e0cfc67d4285a80a1e240e982bf198202c4301877b07de01ac14185e719f620e4436943f19460ea46d285e30baa4ed47e5428387de1e2416085f904f61d8c1dc8063177d09fe6d086d301aa32aa13ec5d50bae1e243c28c6d19565f4c670427b8b96229a139c651307909c632886f304c109ae37c874107ee291c3bb41f18e9e07c2132cbb518623274ba28ae484c7489c0a381c884bb015c04542558a4e13b2000c3dd000109460b284b682a347e438491c681ab177c0a840578c161d1c3a582950eba07c2015c6e3014e0f740e681cf048a045c123805719b21374026827104e600ac06a812e805700ac091844c845301d4b4c40f181e20132113c17f2d4d07c619c83eb0a7e5d3c284853f2e9907b60f681f11e99089617782b3243d0436086815c843b0694868421994a602c461f418f875e063c35a82cd1f0a0522071c0e30b0508560af8037806e4bf2038c071099e0132108d2150c9645ba107c2bb024d082e09685ee83f314ec435845b262907a668180151a1d06767b181f720b5054ea028982816f3e4c3848fae8113430c8db837723d9003e17e952b12ae07e494e820d001e02240b3820e81130b1c17a922f0112104c1d285ef0ade4c1a044c2c70eb2082a007c20d05fa54ac0fc929d03d20b1c17a922f0eb208440c281d1039a0e74927935d0ad215542c9857113f2054c52d81df01120fec0078255074a0f52007ccd912ae54ac17e8759033a4f249da800f074a01c405b91ef243a09ea0a9d1b723b63c8c8fd832505463f2c007815284230bf4a95816703f24a744ab820f848e5d2a106c18d0885082e1ea83b10b6615942f741f9883a594c0cf95f283df0aac152919e82a7430c791920f22de48540a9889083d707acb3441e992ae1dea009c25114b6004a0f0c3f319dd077ec13983b1959075600f837b0c8e010a0e0c1c1197617cc65a41c18bf617d467241af861e26e49b083b2833b15dcaa485d9096905f68548709211905861f6856082bf111c36d92fd29d213720adc2bd077617e40b988330cae0e6c3cd871311d227420acc45b0db226ba0a8c4910b320dca0a7c5ad009d04fe87787092219047629d80f882331814931411186720b0437a828b270a5d5ca8688ad03d25e42080c4cd023903e63a8838281ef1bf48bc40ef87d609f2076c6ed05ad035605380d481d7146417640e9805a119a071c7270a55037e135809a81bb105408b841681b71d3c5a940d98e9a0f8206ac5e9035d034e89f906706ee449205cc1c723220742059cd11002a3412043c0870171016e02d80b2819f0fc45f640cb8746022a043c75b010e0ef41dc8abc81732b1c5fc83b7172d02ce5218bf907de2ce2043c2df171501860308bc4810b369c3c2878706bd01f63c387891a2d01ee5988b89077a2a9203bc3f507d602f2030c7850f0e017e2d08a9080bb1e1c25c405b8f12131a021c371008501663a3966680af029c03a82fc8093029c0ce4043a35e0dc4859837723c900fe2aa961e80735e7c1b240378a5a013201ac6db088e551424685e909ba4c2c019c0ed003316640264011856a19acb3894d0801b00d40068011006600e46af803700323974289966a802300cc01c8d5f007e398401b8d330032397400680111b3e015caf2964b08fe13046e082151cd6053c7374033801a00e46af803f1cc200dc69980111b3e00d46c180f90066011432a86530ca213842818e6f0af2118c42c885d0f1e1f6403d88d11b82074c0074039807e398401b8d330022367c01a8d8301f200cc00680450caa194c32880cd00f21e543c7880110b2010c270803908c6117c02c813900be378c148816701e208ec70d40438ca619540088d9f006a360c07c8033008a00dc69980790f1e1f443dc878d007e398402b804300922344ac889b308aa1e0c1418e1b272638041548e42809300340088d9f006600d46c180f9006e34cc02286530caa01e43c887b100b2378c64d95e4808700446cf80351b0603e40198045006e34cc03c80cd001a00e402c8048807f00dc69980111b3e00d46c180f90066003400c8e5d008a195432984232bbe39bc01f846d0aea010c6af807903ee4cfa021c05b0032397421180371a660034aef8e6f007e11b42ba939b1cd600446cf80e70a62128402181d303da057c6e0405b806e34cc00680191cba) (q (ReplayFast.packedGroup 6 0x90c1f398610132000c0cf81b7036638540b1808b011a00ac269961f18f604b436d84bb04cb056c63082a115aa2e941ad8c6882b7099420a82c516ea2a842e5815a811b000c29b808d082f294c132ca1f00b2017a046c08d091e30c2046c265011a0db65ba8059052502360b985c90119099664a828700ae183204cd86104860f9c0db970300061d540cf81b3022e385429a808b09a6587c2b4812d2c2a006410d809928623364214868704ca1a8c1b6841715aa221c50d4417882a0b145968aa10bae1cd4002441580b20444148436d86da294c0278a1e882332ac3c2828687ff1e143c4804f18e90ff614682c50f0a2e1a133c2a106720b520edc1db04ce43fa1f9c74b28d501f62d0807c83c316840f0420b8b42082a042c5a1010905e62d0817880bb168402e40cf8b42033a059c5a1016501ee2d0807a8173168405c40cb8b42032a02dc5a100b5021e2d0808680c31684030436d8b420db203fc5a100fd0fc62d0866c87d3168420843e18b420ff214bc5a1052d05ee2d0817a8203168408041778b4205da049c5a1012507d62d081f4851b168414643a38b420e8a0efc5a103bd0f6e2d0852287a716843b943c98b42369a1e0c5a127190ece2d097868763168464143a98b4254221d2c5a127290e862d09342873716849c443838b424c421bec5a126ad0dd62d0935886e7168495143718b4234421afc5a1182d0d762d08b7686b3168462043558b4229b21a5c5a114410d1e2d08a42867f168462d432b8b422a0a194c5a118c50c862d08cfc863b16845f543198b4229da188c5a116d50c362d08b3885f3168460642f78b42309217ac5a114a90bc62d08a8e85db16845b142e78b422e22170c5a119e10b7e2d08c7685bb168468b42d78b4233b216ac5a118410b462d08d0c858f168466242c58b422e12158c5a119910abe2d08d18854f168458f42a18b4231ca14dc5a119790a562d08d048527168468042918b42344a147c5a114650a262d08c7e850f168465442858b422d5a141c5a1192d09fe2d08c0684fb1684619427b8b423292128c5a1154508fe2d08a08840b168456b41f38b422c6a0dfc5a119ed06262d08a8882b316845be413d8b42337a08ec5a1179503fe2d08af881a3168462740a18b4232c204fc7570a9e3b82048c5a12cfd02368868941220d020e2d08ac70f122b12038c5a10c0a17fc67840138b2e0134009807104761614396800b056a037412c84090d6a1dea038c72d0b2e0134041823b0651004e2d080d10b12161c2c285490e5a1c942cb8117009a002c2c980a101ba06fc11d82b500e2145c04681a1034a062417e8409057e1dec6ab80ad1906004c048811d23f502462d0866d010e17e4044408d8b42088404684091aae1dec35a86b303f602440dd809f1906004c05f80ff023b47dc7d8903521560bdc8fa40ff8bf219b2046c321011a14dc04f918281a31614396800b1356522411082bf01fd0326253860c81331354af783d480d714ec39b80f8809f0e3c02c80c903e603241ec81d30f121e1402c80991a0601ac663838f019204f41a38c2307d20ce4027978b263e23ac09b8d0f0d020344683404f8c46125c3c2878907762c7412181832442107402783812c09026602c87850f1201ac663838f019204f461183e906720b0404c811d1a2a1a040748d0f1b421a14398823f000a5d4458e83b5244209441e0411d8f0a1e2402c8c2307d2032404c81d3068e034204ccc2306720e3c5498409070a0ed406e406b871e0164064813d0f121e1461182c10df608140358d0307b2090c04c888b111e204498f866526f20a2c3b18d15282625e204cd7c12dda33bc2c98ce080d71d6c3c2878900b2032410286fb09c2308c160874b07b254541218183083a132c1c081e10bf604749bc83bb163a5c242128cab0132585423e8ce102b249640358d14823b138441c8837263626bc68a86810852343cb0a864f0e6204746704205871e07ce20483d901b904f63c287890b96340c1ec827d01ff102406e40c98f121e1402c8c2307d20ce41c7875b019e0ee42f3883910da03240e983850812340c07f8cc70c0602c4a1f8cab046e178c0b493b50e0619247db40ff8f121e1402c8c2307d21d6c06783b9067203241c28d030bce20ec3f1849701fe17142ea863b0c9248fc67081e12482584a07fc7890f0a016461183e90eb6033c1dc833901920e14681873525da497c369827f1956338466e97e119dd03263c4878500b2308c1f4875b019e179c41c931b15264e1468a80c9198e03fc68185cb25da1a046d040ff8f0a1e2402c8c2304fa0c24a3792ec81931d6c02c87850f122a4c61183e9019e179c41c931b0e6a4e1468a833909c20324681827d25da00143698b1d000232aa064c7890f0a01641dc85cb05ce01ae3408d0e80b31e2403580c900b2022c60f8c6d2e025f5c60a8c131816172c16940598f12016403580c9068e03445469701050d03461f4833905821bd4a86837d2eae049c145938502aa0aac1c680ff115a20a43ce87b70f9e1f6c18e813d01a251d40d6866881934cac342807307b212a2035c06b0ce20322035c0590f1201ac37a81f318da5c04beb81c104f61cd419b83b9040a0fa46098c1505f2302a13dcb9517a22f640d68bbe840b1d2c39a83370bce20e441b931b270a304cb588c1483e70e3c04584c70a66) (ReplayFast.packedGroup 6 0x11e1ee840b26561d543be86a5056e1a24198821f008e15b42b280eb0cdd011eb808003243e5f5caaa806f26561d5408b94e324d614ac0ea8c1f1816304c4958c04808b102c3bf804500165064022800b0816045c03081e700c2032c178804720e63524038878903c1011e32486430362430a022c40b022e0f74023823504621e0402280978746308c3c28256808f002c81b80468113046c108404787ba01bc08b840b0466002c0a4815d021621e41598cd7078e0ff40ce83ff02022c4c3218046808b06c4021403d80160022007c0bb011100260b3859b008a091c0048243007a068c0ab89f9037a003c25683d9078e013415a80470103031c03080cb07d60172023c141033900f601e81a3008b002406e403dac3e0024121823e804f02f45b78b69143e5cdc5ba4009808a011c3bc80030486022c3aa800f048e02540048027081a0f9c08b81670b36013410d8687097628ac15a80530c6200f40408537130e025c0dd82fd04c9025e5ea85731aa20f6c04e854704b20d12040c6310006022c1f385e906c2099201ec56d0ace136c5ea84d1005612f401e405389ae027c2ef930908963542023c0450006090c04582470012009c20683e7022e059ca0282bf0ef606d42cd804d2efe09f415a85cb04c207ec0ad40458486009c204403f99c21e1409e4009819220c40d28243034205a4013840d07ce091c00781170472062400682f3007e423484d90ab21023f647658da300a62bac234804701ae1e8493086730f8a20bc1b7837901fa0e341a988cd0fc220dc1cb8045001201e4a5981fd0baa0bd2022cecb01ae011c02987a50f62025c2508537010100fe0c480c9034a059c0b4840d048e003c08b8045237240a476d91a101ae0a8c01f94cd1ac61f243d9859b009a12ec19391dd08ee477c15a8537039e45fa022c117001e10340648189106211a4022919724464074152838b10561f140ff4045801e1034418818908d2059c0648247055601141c58377202a4cf48b882b500990116007840d034206940c4882b0f8a011475b81ff807e5332022c82b0f8a4d3c4178045081a091c007816724c2166c0268555299a12ec193903108ee40cc15a85372012073e25088028313003c12380c9034a090c0d081170312073c1068155047607fc81290191d7a0c94ae38f3484770a94155919c841b469478791bf064a571c7d441cf8eca01fc0e782f083df341c92682ae839f000c16a813905ad062606488310342091c08b818920fe422c76483252b8e3d020c4c00f048e032441881a1022e06247ea8fd31d520c94ae38f248313091cb0f855500320a7c4df40c9848e059c11d4027848e059c11d8243081a100c106948b001e045c0c4961f039618cc0f7840d048e571c121800f2b0e073c201820d2916594c08b816700c2032c2cd804d056a072c2f4856d053e0b2c319853701922a1417483730e121a0c0138a028313090c2068403041a522c0079653022e09c40f78633051e06220f7d1c1204e42648e3919f03de0d3460e427188060ff4121840304e20bc603080cb05a704e414bc1e107c21e2417042718486100c206820d29160a5c319828f04e10a5e1ad9088851f003cb298117039606342388aff037653ec22e420d8be208344fc42718486100c1238167009a09c457f81cb13f109c6121948b0806003cb29840d048e059c0268aff039618cc0ce86191fbd09865288c3f18c20b4c62c425787460b5204ac167081a025211fd7410efa1accb0a40c9a15a47e48f98f15027203220c4c317033901fe03f806081230914123804c80ff017c001809105e2321c1aa834b068e4e1445292d500fe50b42c982f506325d5cb7681692e420caa03fc8ab2646229404882f10ca2321c1aa805f00fe1c24383834b0dde17c430e832b0e9e1214185922a8123321c1aa805f00fe1c1c1a586ef0dfa54ccb7e868105ea0cac0c482c10c9e098412b831880ff0a5c0c4868100be0a3c6438355052e062412b8319069601fc11f82bb0d960bc4138832b0c3a0efcb82972125860f9c0398595068e024470b92e1233e13a47c1429780be0a3c64383550a4e0d2c03f823f0d961bbc327829705e21c2c46092bd270a0d1a14bc28f190e0d5402f834b00fe08fc15d86cb0dde1bf4a9996fd068e0bd4195848504c2197418c80b5052d0a3e001805e80ff017c3aa800304ae121c2cb8c8700fe01d41aa841d09be149c6ab8347237a475c8e19095036e0ddc811919b069a293c14744258aae5c82124c4612afa2164124878e86ab0d543c48a6a85332d1414c84aa8423167c10841578bbe055a06fc0df014e02b21e1c18d079d0e4e0e88541038d07b6039819d819e1e243c3803a817f02fc0f6819c80d7193c03540aba5ee12141e185f50b4e1c6c1c980aa88471c6c38b874d0ab9105651a883687a314f42fc8d2484eb09d446d435b861e3d3a021c01f0c92010a13ec27d15010b2e1e882fc84fb33945ba8cbb022633ea0dac2d70116017c16282c702260a420b1c2c7035a0a4a0a3c06509b9044e14586f502250266618878904f9023616583af075a1ad416683431f09022603085f91a05003e123800e80cf42fc70390b8801f06d406e81b502c6045c1218147036606dc0cf808d00ce51144fc8633001e013411d82b5150a020c04480990f0e0a9c2e584b281332c242e581f2811b)))) (q (q (ReplayFast.packedGroup 6 0xce4205802307020ff402d806f07ce04c4071858f2a1a02e4340867f00620e9c358810c8073102c039802300ea016c0378061022e1024537833b049600e411288790932092c19d875907aa15a4115859b01c208841f284f309a60ec40834075aca6102202dc07307fa01d4011805b2ca60ffa03ac07304ae008c205832f065a01cc03a840928060184a2e95f3087e006470a81ab052e01c406f83cd02720ec431990c280eb0cbc196807307ce0c7c200801f07fa0b0403a82af0df21d0409382910d020b4421f8019052e00fc2fe806b2eb501d60398401003e0ff416083e7063e01d4093807c80eb1e1c0398401003e0ce43a8832f065a008c34084bb06e210fc00c80750c9e1b1414b817504b61d1c29d8737116e227c331402380e6102c1f38117063e008c2008079010a0cb4197825707fa027400c80b28183049c05cc07d1a0d02ce01f878702e9027604e843f052d02760ce873b003e1d1c29d809d055e1be406c85fd05221ddc34088f300d60b4204ec01f05821d440ce83350dde0274340807d05160c54bdb409d813a1e1c1b8409d8a761d1c0ce8555003e1d4419a806b106e0e540b487870166606cb8481f4810b01cc011840100f20c7c0ce8257003e02141fe93790582273441c8807013a0a9c16e93970d020dc204ec0c90f0e4e5c03dc0d70521007e080801e80f301cc0118401018d008e03d80cb0816045c01181c7174601e203dc0cb0816045c01181c700f204240e880730b260514204806f01360f0a03cc0cb0816045c01181c71aba074403d809d00e6202c2d8819d0c6603cc2ba85930566033405c84a10b2e126403c864b0d8501e67fb8ee91ede419c069963d268219f2011c0cb00f60274039840b022e517407a80790532076c0e680e5018218cc01185df2cd101e608b80f51aba01ec04e840b28ba202c03c811f00b60acc08193f9176607aa066d29d0d0249b203cc11700f60274205945d1aba06ac8a88649022e01ec04e840b28ba357425782a90356454407a80cb00e63ba47b7906702aa01e43d8882d05a60e2a03cc079019a57ac70a914c81eb01cc2c980f4823f44647bf81dd20f103d620487590a2d032e03d809d0816045cac380cb034e517414c40cb80e6067403d809d044a561c20581170f4603ccc0c80cb01ea0d4479681d71fc903d67bf81d721b503ce3d184af30020d4430c81dd1efd032e7d090f280f70274039840b022e01ec196832f01e603d41779587030a06740658019087e5064b34829702da04e430c811e81eb01ec079832f065a102c08b8019030a026c1ce966907864c1a079c073081101ee039808500f603cc04e807301ea05040ce8a250f0e05ec09e813b0525050607a807b01e602740398593052e1e1c51282c505261be429f8b4a81eb102c04e80f5025f0b640c68133088503d63c3807b81e60274039840b022e00ec1e482af054e01bc03d80f50282072c0c6849329f653b40fa850f0a523aeca2e812f1426008c07280c0828301cc157809d052a17e40a085e90b2653b40fa814b05e218cc6c44141852a0e0c01d82f7066a05d4059873b0a7a1a0416e865106020dd40f240f5822e01cc04e80f50eb2102c16c86071aba3eb413c8107093e18ca07ac2f70b8a192416c82950b8e05d42c98297029618cc6a440f380e61e140f683bd04790276039806080eb102cb98405b82ca01d200bc01701b9007603b877d0e021dfc995809d01e61e2402c8b6f17022d843a1845b00b60db4312801c80b7172c07a401d8efa1c0403b932b08e603cc3c4809d00b22d845b78b8108b60e3c3aa8a1f0a96016c00e808a823717a40af40f380ee0504995877d0e02000c16a82c502360a4204ec09d01e6050699580770efa1c043bf8625000606d208dc16305ad03ce03b9741013a1df4380932b2ff60cfc52882a106b20954194409d813a1e2403b877d0e024cac079810b817a29446308c3f18b206b45fb40f380ee5fecba0409d8efe1894bb0878900ee1df4380932b017a294461f8c5914a6044c0454081809e51cc1c240778016037202ec3c701b9016e03b805a808f0fe41fa8aa4802f005c20d404586e20a9c12f803a802f011c04e81d3078e020400b401f80ba31d200bc047022e102c1ee8045013a007c0e9806f2b6603cc085800b0b3618cc2ef9419002d042e324864522ad007e1ee809d008e011420581170f02002c0e980cb0c6e140c4a4837b0c96007a080c7870f0a0a8207ec3dd03e503ae1ec831c81af1a0416840c98f0e07ca05dc5290a4e0a2204ec09d0f0e011c1ee878503e601142f8831f076a0f640ce83c70542095c15e940d02c220e468388070d024e5c168409d813a011c06480bb0f120f7415383d9008e1a041b88117033a0f1c1ef82de819302ec3408047022e343c1ee8b1d07b206741e383df18e902ee05d8047055e0f1c063c3ff07f902ee0238045063e0ed4063807d0f120f7415383c707b20b7c0ce8751057a0cdc064829500160cdc3c482a7057a1d44374865105c214fc0c8837101ae05d405d8aed03e9035e29f87430ca2171c39d831504e6216c402851b10e20b6c36d831b0ab503263c4861f0c46060c17082b12fee11ecb0a81750e760e22063c6c70d960f7415340bb81aa00d4317409d80c2011e023840b2656011408b877d0e02121c4a4926b0116007c325955506f5) (q (ReplayFast.packedGroup 6 0x355cc0281c902d201340c097db1a0e0ff404b9757003d01361e38eb0806f00d408d40298052123491d82b50bd204a401b40298b2603540e08029024648ec13680508097100c00e4029809648ec15a803304ee00a44b3875903d5012e0198039009608241dc83bb156d012e91d82b5006609dc01282ad01aa1a042c98447094217a4094815f009a11ec35980a509a6147c078806901ce012c31797db0c61012e02581a904a6098c1b58a7b06aa0e44546404b860a3ecc78a82e3009500ce2f4923b04de0ad422386db00a654442a3806525fa00cc26e4053a47609bc15a81250256019410a405180ca17a4181815e807300e42c9805305260144150806b00be05cc02d813d02f6518c0298293111e4c7c02882a100d6017c0b982d511760b12035c0390b2601ac20282af05aa016c1f382c50df25f2c47a931b11e2014402982930dbe1e6c3a08267027a05ec29e85a30d3658e439b82d10d02021203ac3cf07d24852035c0770071014602882d50072100c26c831d066a5704163805305261d3c035813d0a7a5bb439d888928a20f02035c5930071014616a83c7007201d402881690855014619d82af00a60a4c1e3805100be01ac3ef9225027901d6028805f055e0b14029829300d61b7c3cd875900b600e418e8b7b027a01e40b48a05050e026c03a834109c501e6029829300a2017c035831d16f604f416286f9023223d498d86df26461e6c01c94fb00ea026c143943f058e5c440424075863a016c029829303e609ac1688399050e120405786d70845014602d8053052600e40c082d5078e10041c3924f058a101caa48051075e0c740f982af0d5a09ac1fb82d116f6111409e406b87f20b5202dc0530526016c02f83b30bea0abcbeb82c680b7014c14980390c1e184402d82ae80a701d4157806b00a6017c01c860300b501d603580530c0a017a035c07502d201ac1578053011601e41508217058901e60c6807580d60abc01c80750c360b1c37b805300be022c93188f510da0b14a1f8237050d01d603582af00a6017c01c854900ea0b1c37b808b24c623d443680790b861244143943f058901e603582af00ea0b1c37b805300be022c93188f510da00e42a4973b030e0a1ca94845313ca142a03ac2c5007248f40b48075031a0a8203ac06b055e085c16a406b8072321c02980390c3a0b1402f8549058e02c4b9d818b0a5e0fa4bd9405b990e0b1a029c03903065c840c180390c3e014c2a4949b058e3f1414385210a5e443caed82af09960c740cb82a1048645b423d82d50e82030c120920510de07cc07e805b29ba47649c981af2369014e01c972300721524157860129360b1a01cc2d500a600e4164805e80a70b5c03a82af05420fb403c828702860a4c01c805f00fa23d4479886d263601ac163805307d211f4435813d114601ea035d7d5027a01ac1688681058a02169c2829080fb0abc2fe82a10e8e01f2029c075055e0b5c03c828705420fb401c805f058e184c47a88f110da4b54435930d05220a4c34085430306177cb0984d7092a10a4aa8810500a501e603a82af054200e402f82d70bfa01e409e80850526022418482c681130fb430988f3264e01ac0ca807a810b0a8415783ed16f6090c07580238046107203cc2af0bfa0a841f697d30526021414881ef018a01e4163803505a1021634082d10bfa0a843a3807900fb22041624079854217a429f875111e623c41f180eb05420fb43a882670e8e090cbe982930a7e18246bc816924720c7203ac03900be01ce202801c8073074c03982af0072100c995877d0e0206d2039c2d70c2e1d1c162948311e64c9c03981c3027a206c16b86170e8e0b14a4188f3264e070c09e88f1246a0fe43ba81d30542099c21b8483052605a40ab407385ae0c7403c813d07f2185c3ba81d30e8e0b14a41807511e623c429f9327246a0a4c0e58073054205a41ca40798a760b1403ac3350c2e1d343a3948311e6208c1f189ed00f501ce16b805f0386055c09e403985ae017c150808b07d6099c01c9703052605cc20a8483058900e60da9405007218c2020c5df08da2fc4096809e8073022c150805f058a00e4b8182c701620104b90861d084a15249da94050b220a44301829d1f1d010609e808b00be0b5c0da868103720b4201cc2a1058a0b0402f826711f2177c01c82c72e2a05a437d80b105ae06d4b0a83ab0c5500e616088f90bbe0b1cb8a80b109860b5a018c05914a5008e06e8011804601cc20583e7022e0c7c02d80390802007c03783fd012e0e0419c82c1006204549fb8593002201a425890f9214a0d94396833d024e02e497180410996073410585c500f208bc2c7867f0dce53f42188085024221c492b807d2f1601d4027839a80fb23b400f83392f9601f2042c04f016501f600f92572f1601d61ff807480f31714971801f067217c46f5867f0dce53f421883ff0166048443888ed24ae5e2cbe58075854e0abc14a82b10d9602aa020d819044605fc220403180e600e41fe8401003e0b0404b805b00460f9c18f80310d020302008c07500e6016c01c806f0566126443c822507fa100400f82c10816008c1c0809703a60f9c08b831f0b26004409380b90d024b8c01883a70a1601e435880410cfe082c1d888f71d2e35bc7478d412c1a39fa03cc49f045e06ac044407580e600e404b8401003e) (ReplayFast.packedGroup 6 0x1203bc005048600fc034c04b051a0fd41d1406780de104a027c03f074a013a032c06505ee0fd4173406587f60fe41864059a5125ebca3c405782e610540e2401380261642029c5c508e2077a01bc1d3141a2e641fa8b308037006c2f480a7058604a40918036806b17a405386e3006a48ec223812304da051a027c5f90529013624e870915c10126153832305cd0106020803e808f090c00540418486010201fc0050f1201fa01cc4ef039100c605383928053011c041401b8b260022007d29f015a53a4227400d8f120016002804b0036074c0068039011600c402b80bd0062006c0e9800d000a00a404581390072015c00787550a96172c004803f2ea62944145804d210d00fe006801b03a60014014803f01d2003c15f8701007200c404580570b961d542a58139009256a4ac394a901ee4fa42b284db0ad248340338098809300342ce801b03a60014014803f01d20afc01c80310116172c00e80110eaa003c2a581390092013c84b8925061e3ac49f29086809f006c007800d03a600c4045803900ae0136305964710f617a496a8135013101267a68f3b0c963d2c2b295df01ed00fe01c8031003600340e9859d000a00a404580570c6250140854031805231640028069007100a62c9800f800a00e400d800d001e013c64380310092183c014805300c61d8c3b083488053012c002400f800a006c0e9800d0b3a00e42ba808b00ae196402940058072003400285cb001d001601c80c700721d7c002803f0036074c006802900ca033c1de804d030a026c0458411066a01dc02c8593029a07841788db514ad01de01c8065019e0ef402681850eca00a4002803f0036074c006859d0b2618cc0a682f121850196002881b007d01862fd81f88017002c03b405f8b66053a02cc1330035014e0028c4c809b013458e404f800a332a024c00516d100c60028cae803f078c189400f809a001467085930036074c006859d001e013400f800519c200e4677863300621d9c2e888df08224bdc92b85e9085a47ec1e38c748063013400d81d3001a00e4018825d18e9007e02680390da61b3400f4031800a013467080390e6a206c5f64029803617e4006401b803600c4014404187b2008a01bc3dd009100c6002970100c900a601c803100c1006e014801b006e00a60398039001a172c2ce819b03c21e1429f805f249e5bc41c38b1d012e0ccc5f6874706ad007e0028ce1195600a4687400d80f2007c029800c803f01e4006801f000a072c53a40378096018200fc2c9001900660c68156801b006402f800d00f25c0c00e83e700b2001400f8c59189a30fc05e87470272135c37d80b102264f9c52880278dfa19fc229887c803f00e4027800d0672017c03c9703003a004402c800516d22dbc5b08543001210741da83dd008200dc07b88392d862e0200cc0190037105c02f4019800a01cc01f8019003601e200cc07900e6006401397d3003e00e4a2b800d009a2fb465585d725da2e1a00cc24300e601e400283dd007e060cb8485df2c2a5dec0e682270d561afc24d85990246028c11482ff005e09a400c407980721e14681804b00f5016603c8059009a012c681407980b201e403dc36d18c101e602c804d1a05016602c800500cb164c01f405980b2177cb8a40598072064c0028c4d00b22da2006c00d1829016e1b1841e801b00340454027800a00fa00dc3d90bbe04b4bbd400d800a00e46078307275d0016013807300721e1401380390baa1ccc3a5800517da019463a8401249e0f1c0c08b1d184650541de88e511be003402d8cef011a10bc6838d030a7a0fca002c005004e006c02f407780f601da002c0390baa1ccc58e807919de308c0428c75067200141f38076810b01e467780270802136203cc02700f20e1c63a407980722c742ea87330776274447280390e6614ec1ec800d01f2308a032c38f00bf031c01c4027809a009c01c805f009e2e1a02fc02700c2022c013855500be0194026807903d202061e3807d81ba1a1c00884a880f30f1c013804d007217543999653022a01e4677842b059e067c03dc011083901e60e1931d29190196029805f803e009e01c85d500be00741f380110806022c013970300d6019405e8c59033230fc10c81c30272044c43d888314a21e643f28681040631a411c8137076a1072035c01d08065c0c00884250a921874b9094050b22002c237821d0839019601c801d07ce0194034c05916dd019619c85d50e66070c3a38cdd027221ec441869d0ca2194c32a923510e6209c0e28c57261e0dfc0b5816f00b20a9448f4027803a022c201805f00721ccc2aa8065004e016401c85d50e6631640cc8c61038621ec96a88730f322324a46868f0d3604543b380db076a0ccc1b3943080cb0074045840307ce017c01c85d50e6615d464382eb00ca02f44bd897718c230fc10c96d10df6317c22c888b111e114c23b931b0fca192c10080a9040e03ec0b88421270a09245284065803a0f9c19c8065007202041b64065803a0f9c01c800b149e12fc03289d700b20da2032cb75022233ea02fc0390063287c00e84030061016e29d953080a70f1c097405187ba0372026c785007100de1eb9523002d00ce6ab8ab2805300a401985e9006b48ec136839f2a2100ce01a803324760ad413b8029088e1a0401b86b3092217a400c80a509a6))) (q (ReplayFast.packedGroup 6 0x193c018953126a5004607c8030800720144f980268003011c3c487870006007c000800b007e05cc2c98035007a4abc447931f004e22ec018400380061e1c3c48001001600b4362864f0eb200a40188027005e00fc02e801125f6003c01d82bb12fe16dc00e80130dfe5c44971846b27d200942718014805f1e1c3c48001001600b41c385930029000e2c987890f0e001c0068001001600b401a8015070e00f49d94001805a1e243c38003001a001c1e382c9031a072c22197c3004e000401f80350be2004c058843501d9000e3c4878709263f140178003001d00be7e2803f0f121e1c249801f00620facbf080132a1e05a45af883910225c9c013402d8f121e1c01b802d0d0e0242016c0230f121e1c1ee803b076a009c016801f006e00c44e68681003900b63c48787010200da012c02d004a0f64a8a83c5005e09341b24017870e005a000c00100a500f6000804e8077000402440158002005201cc001079100de0008370806b00040ba403180020bda013c00105cd008600082e0803f000416f401d80020b72009c0010561003e00082a68017000414a4009800200ea001c00108120142000c005090e008c02587550486091c005801d0002067c001824f0b0a025408783d480030074000840d048600fc08b82450eaa00241098d570a0e0132004c00b0c4e0022005c00b081a0072005c243007e045c0008755003a0afc1098d57016e002c0be81f702a1002e12282430a0d0006001804b00025e9401e4001800202d400f83b50eaa007403982bf0ef6165c0058507280a00fc03e81530426025400981b7033e003c1d880be803f00740108011076a007c6ab841c803f093c2028631007e00441f38001016a0ed402587550b1a162c24f858501ee4b0c20e82470426025403e81b7033e06cc00f805500620ea4032809307a6083c3b2802680631fd409f8709142200da000c031007201043aa80010922178c380862100b500c60018039009600c4053803c8063321c01c80410dc60ed4b80804b0eaa00d400e80110ad60bf466c803108660bea018d5b5006100d637180350bd2045c19780428063355c0184043aec600ac27c83048083012c01ec78900ad00c62778030806b029c01a85e900da537c20740398006012c3ba8789000e00e4bd283f08073012c3c480030b3a00f401f85f9003a321c1f380870b2600e4020820501a20d6405e9697136101061be804111b60f4441c831101fe028440886ef01620c8ca304041857a0b04128403dae02000a01cc3f10b96171c1d480d1076e047200bc009002e002401c40198012000c00c8409002d00e60028023000622a2018c6e3006100cebe9938f2c56029c24885e30eae060c5208309084e00ccada83cb0071001e020800d00ae011401e8007004500f601e800900fa164c0218174808b01141da8023008222544458057001a14a416f8239048600fc56982952e7e0ac4301859302ee1932022c83900ae0b7c17b937905cd010e44f88af06e1010602b82df05ee003429482e1008201c4021817702ea070c43d9327246a224c326823900d2008c15383b5057a4c62021c057016a00ec170804100e20bdc09c82df07d61d1c19c800d00b24ba41bf8281008a0bdc0e987570bbe152c00484090085016617b81d310424b5491a8ad3052a055c0b488bb05cd011614a81df03e20d3c51c404180be015c17082f70e8e0b7c19c8751001a01140bb81750a7622e41b882e700921a0416e89cd00820f22022c05700be0a9c033803f05c201640c1800d0a520b7c3a880b50bbe5dfca5e9615079217c415881790a5e126c34b82dd08521a04156837108960114327918f0946464a02fc067007e015c170805903060b7c3a8800d00be02d42ef977f297a58542f882b100c61a5c16e405f80ae00fc170805903060bdc3a382df06721d44006817702ea018429d971f2936125c91088b90e5a017c1b892df0d025d4a033c05700ce0b7a031c49b0bbe1a0421484d7089655440918d5080c30ac417b82e10e8e05d40308c2f00c50166006805705be0a5402c806785820b9a02cc6c909024c3444582df0ea201648f8972f0ca2018e1b8868105b9016637782e680af015c001402786be009c17c405780ae5c040354057990e5c0401f805705f20a6c17683590b260b041e880a080af00343649701007e0e84376860300ae0ca41ae835f058202c4a27851506421a040df4057ae0200fc301801d001a1b24008852f01760f9c3aa85c9004e164c1e7807500ce015c05e845701a1015e00685c9007e1b240b9806301de0ce409f831104a209d40478c3d05722a740ac402785ca018c186400d800a01bc006851b00ee01bc006851b0096026413f833907d6016430687470272015c141828505821bbcb8182890162044c315827b0502009a02bc06f001a146c025809900ae0b04142405980de003428d804b013209fc19c81d300de003428d804b0132321c1428289017614bc058860300b20a0cb90861d302d01de039803e80df1e1c002406987ba008a033c779003901960498323075100de76990ab1e9a0c948434029878e012c03b806907ce4944a2583ad068600a401f84192a920ebc16683ad068600bc356806f056e43e490f822d038e063c95284450d1100a61f381d300ca00a401b83bd03b2019c0a2406980d2060401f406980d2) (q (ReplayFast.packedGroup 3 0x1cdc1ec80010042193c0188cdd007e090c01140078002005c001c7890f0e0004010802d0012004c005800305b2124c0e580310b8a003401a8747066a14a429d88a30d3e22e2001c7870f12004c0058001000e000c01a97d30031000e3c48787002a003c01c802d0012000c3c3878900120004010802d003e14ec39c864f002100563c487870012007c19b80130016001c2f1802d0e721b14b158033005610c401f802702d20fbc24194011071004e3c48787001200b400a8013001e007400d8006803b1e243c38009005a004c007873900020084327809b0062003419a8a5680271e243c38001004214fc3a7802d0e72) (ReplayFast.packedGroup 0 0xa1e243c38007003e00b400180b5006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38940 : (runProg 6 (evenMask 217) (s38940,get4 s38940 0) p38940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2733 := (m.upC 52 0 [60, 36] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h87 h91 h92 h96 h100 h112 h120 h122 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s38940 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7078,(R u1 Z4 1)⟩,⟨Z729,Z4911,Z7779,Z729⟩,⟨(R u96 Z1582 96),(R Z5446 u91 91),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u48 Z2409 48),Z6361,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3722,Z7217,(R u65 Z206 65)⟩,⟨Z917,(R Z5032 u120 120),Z917,Z917⟩,⟨(R u53 Z1879 53),Z5662,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6618,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4064 u91 91),Z7366,(R u65 Z415 65)⟩,⟨Z1125,(R Z5161 u120 120),Z1125,Z1125⟩,⟨Z2011,(R Z5833 u120 120),Z2011,Z2011⟩,⟨(R u117 Z2846 117),Z6821,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z628 78),Z4416,(R Z7516 u92 92),(R u78 Z628 78)⟩,⟨Z1367,(R (R Z5303 u87 87) u120 120),Z1367,Z1367⟩,⟨(R Z2214 u44 44),(R Z6128 u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3263 u123 123),Z6953,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,Z7111,(R u65 Z27 65)⟩,⟨Z746,(R Z4935 u87 87),Z746,Z746⟩,⟨(R u1 Z1663 1),(R (R Z5504 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2441,Z6418,Z2441,Z2441⟩⟩,⟨⟨Z264,Z3782,(R Z7245 u92 92),Z264⟩,⟨(R u4 Z973 4),(R (R Z5069 u87 87) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,⟨(R u53 Z2735 53),Z6719,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4182,Z7411,(R u78 Z472 78)⟩,⟨Z1185,(R (R Z5193 u87 87) u91 91),Z1185,Z1185⟩,⟨(R u48 Z2032 48),Z5962,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2929 57),Z6871,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4540 u120 120),(R Z7578 u92 92),(R u78 Z680 78)⟩,⟨Z1475,Z5332,Z1475,Z1475⟩,⟨Z2310,Z6194,Z2310,Z2310⟩,⟨Z3351,(R Z6982 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3602,Z7149,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u78 Z786 78),(R (R Z4962 u91 91) u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1743,Z5540,Z1743,Z1743⟩,⟨(R u48 Z2463 48),Z6484,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z328 u87 87),Z3828,Z7280,(R Z328 u87 87)⟩,⟨(R u53 Z1038 53),(R Z5094 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1961,(R Z5743 u120 120),Z1961,Z1961⟩,⟨(R u117 Z2752 117),Z6748,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z518,(R Z4252 u87 87),(R Z7435 u92 92),Z518⟩,⟨(R u121 Z1279 121),(R Z5225 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),Z6016,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3012 57),(R Z6906 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4630,(R Z7640 u92 92),(R u78 Z696 78)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5371,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2346,Z6253,Z2346,Z2346⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3672,Z7189,(R u4 Z158 4)⟩,⟨Z885,Z5000,Z885,Z885⟩,⟨Z1789,(R Z5562 u120 120),Z1789,Z1789⟩,⟨(R Z2581 u52 52),Z6541,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,Z7317,(R u68 Z361 68)⟩,⟨Z1101,Z5130,Z1101,Z1101⟩,⟨Z1977,(R Z5785 u120 120),Z1977,Z1977⟩,⟨(R u117 Z2788 117),Z6779,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z4368 u91 91),Z7464,(R u108 (R u68 Z581 68) 108)⟩,⟨Z1322,(R (R Z5264 u87 87) u120 120),Z1322,Z1322⟩,⟨Z2161,Z6062,Z2161,Z2161⟩,⟨(R u64 Z3172 64),Z6926,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z712,Z4702,(R Z7694 u92 92),Z712⟩,⟨(R u78 Z1543 78),Z5406,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2382,(R Z6308 u92 92),Z2382,Z2382⟩,⟨Z3463,Z7053,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7085,(R u1 Z12 1)⟩,⟨Z733,Z4919,Z7797,Z733⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5453 u91 91),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2413,Z6374,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z213 65),Z3737,Z7224,(R u65 Z213 65)⟩,⟨Z930,Z5045,Z930,Z930⟩,⟨(R u53 Z1888 53),Z5671,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R u116 (R Z2715 u100 100) 116) u120 120),Z6642,(R (R u116 (R Z2715 u100 100) 116) u120 120),(R (R u116 (R Z2715 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4106 u120 120),Z7377,(R u65 Z424 65)⟩,⟨Z1130,(R Z5168 u120 120),Z1130,Z1130⟩,⟨Z2016,Z5855,Z2016,Z2016⟩,⟨(R u64 Z2879 64),Z6826,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4498 u120 120),Z7533,(R u78 Z633 78)⟩,⟨(R Z1418 u60 60),(R Z5312 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u108 Z2219 108),Z6142,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z6964,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R Z7118 u92 92),(R u65 Z31 65)⟩,⟨Z750,Z4940,Z750,Z750⟩,⟨(R u65 Z1698 65),Z5523,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2445,Z6438,Z2445,Z2445⟩⟩,⟨⟨Z277,Z3789,Z7251,Z277⟩,⟨(R u4 Z984 4),Z5074,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1939,(R Z5703 u120 120),Z1939,Z1939⟩,⟨(R u117 Z2739 117),Z6731,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4196 u87 87) u91 91),Z7415,(R u78 Z479 78)⟩,⟨(R Z1203 u32 32),(R Z5199 u87 87),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u48 Z2044 48),Z5972,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2942 121),Z6886,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4560,Z7594,(R u78 Z684 78)⟩,⟨Z1490,Z5339,Z1490,Z1490⟩,⟨Z2320,Z6202,Z2320,Z2320⟩,⟨Z3357,(R Z6988 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,Z7173,(R u4 (R u1 Z92 1) 4)⟩,⟨Z811,Z4968,Z811,Z811⟩,⟨(R Z1760 u100 100),Z5545,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z6502 u92 92),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z333 u87 87),Z3833,Z7295,(R Z333 u87 87)⟩,⟨(R u117 Z1059 117),(R Z5101 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z5752,Z1965,Z1965⟩,⟨(R u53 Z2756 53),(R Z6753 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4298 u120 120),(R Z7441 u92 92),(R Z543 u91 91)⟩,⟨Z1294,(R Z5233 u87 87),Z1294,Z1294⟩,⟨(R u121 Z2121 121),Z6034,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3024 u60 60),Z6910,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u78 Z700 78),Z4642,Z7656,(R u78 Z700 78)⟩,⟨(R u96 Z1530 96),(R Z5378 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u48 Z2350 48),Z6266,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3417,Z7024,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,Z7193,(R u68 Z164 68)⟩,⟨Z891,Z5004,Z891,Z891⟩,⟨Z1805,(R Z5573 u120 120),Z1805,Z1805⟩,⟨(R u116 Z2599 116),Z6548,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,Z7334,(R u68 Z371 68)⟩,⟨Z1108,Z5137,Z1108,Z1108⟩,⟨Z1992,(R Z5803 u120 120),Z1992,Z1992⟩,⟨(R u53 Z2807 53),Z6783,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z599,Z4380,Z7471,Z599⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5273 u87 87) u120 120),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u108 Z2166 108),Z6078,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3204,Z6933,Z3204,Z3204⟩⟩,⟨⟨Z716,(R Z4714 u120 120),(R Z7719 u92 92),Z716⟩,⟨Z1564,Z5411,Z1564,Z1564⟩,⟨(R u78 Z2392 78),Z6320,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3470,Z7062,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,Z7092,(R u1 Z18 1)⟩,⟨Z738,(R Z4925 u87 87),Z7820,Z738⟩,⟨(R u96 Z1646 96),(R Z5472 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2417,Z6390,Z2417,Z2417⟩⟩,⟨⟨Z225,Z3756,Z7230,Z225⟩,⟨Z941,(R Z5052 u120 120),Z941,Z941⟩,⟨(R u117 Z1905 117),Z5679,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2725 53),Z6662,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4120,Z7392,(R u65 Z431 65)⟩,⟨Z1137,(R Z5179 u120 120),Z1137,Z1137⟩,⟨Z2023,Z5862,Z2023,Z2023⟩,⟨(R u57 Z2917 57),(R Z6836 u92 92),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z638,Z4509,Z7543,Z638⟩,⟨Z1450,(R Z5319 u91 91),Z1450,Z1450⟩,⟨(R Z2241 u123 123),Z6158,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3321,(R Z6971 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3586,Z7130,Z35⟩,⟨Z754,(R Z4948 u120 120),Z754,Z754⟩,⟨Z1712,(R Z5528 u120 120),Z1712,Z1712⟩,⟨(R Z2449 u112 112),Z6462,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z301,Z3803,Z7259,Z301⟩,⟨(R u116 (R u68 Z1006 68) 116),Z5079,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1948,Z5715,Z1948,Z1948⟩,⟨(R u117 Z2743 117),Z6735,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z493,(R Z4220 u87 87),Z7420,Z493⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5207 u87 87),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5986 u92 92),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z2951 57),Z6894,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4576 u120 120),Z7612,(R u78 Z688 78)⟩,⟨Z1498,Z5355,Z1498,Z1498⟩,⟨Z2325,Z6218,Z2325,Z2325⟩,⟨Z3375,Z6997,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3637,Z7178,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z845 65),Z4974,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u100 100),Z5550,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6518 u92 92),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,Z7299,(R u4 Z340 4)⟩,⟨Z1076,Z5107,Z1076,Z1076⟩,⟨Z1969,(R Z5764 u120 120),Z1969,Z1969⟩,⟨(R u53 Z2760 53),Z6758,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4332 u91 91),Z7449,(R u4 Z548 4)⟩,⟨Z1302,(R Z5250 u87 87),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6042,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6917,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4674,Z7667,(R u78 Z704 78)⟩,⟨(R u78 Z1534 78),(R Z5386 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2356,Z6278,Z2356,Z2356⟩,⟨Z3424,Z7039,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3707,Z7198,(R u68 Z169 68)⟩,⟨Z901,Z5013,Z901,Z901⟩,⟨(R Z1815 u100 100),Z5580,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2613,Z6560,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z378 68),Z3882,Z7340,(R u68 Z378 68)⟩,⟨Z1115,Z5146,Z1115,Z1115⟩,⟨Z2002,Z5816,Z2002,Z2002⟩,⟨(R u53 Z2817 53),Z6789,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z614,Z4388,Z7491,Z614⟩,⟨Z1346,(R Z5283 u87 87),Z1346,Z1346⟩,⟨(R u108 Z2177 108),Z6090,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3208 u128 128),Z6937,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z720,Z4729,Z7744,Z720⟩,⟨Z1568,(R Z5419 u91 91),Z1568,Z1568⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7103,(R u65 Z23 65)⟩,⟨Z742,(R Z4929 u87 87),Z742,Z742⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5487 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2421,(R Z6406 u92 92),Z2421,Z2421⟩⟩,⟨⟨Z251,Z3775,Z7235,Z251⟩,⟨(R Z967 u91 91),(R Z5061 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),Z5686,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2729 53),Z6713,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4132 u91 91),Z7401,(R Z462 u14 14)⟩,⟨Z1153,Z5186,Z1153,Z1153⟩,⟨Z2027,(R Z5871 u120 120),Z2027,Z2027⟩,⟨(R u57 Z2922 57),Z6852,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z644,Z4516,Z7569,Z644⟩,⟨Z1471,(R Z5326 u91 91),Z1471,Z1471⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6176,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3331,Z6975,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,Z7139,(R u4 (R u1 Z39 1) 4)⟩,⟨Z758,(R Z4955 u91 91),Z758,Z758⟩,⟨Z1735,Z5534,Z1735,Z1735⟩,⟨(R u48 Z2456 48),Z6471,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z306,Z3809,Z7268,Z306⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨Z1954,Z5724,Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6740,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z512,(R (R Z4240 u87 87) u120 120),Z7428,Z512⟩,⟨(R u57 Z1248 57),(R (R Z5220 u87 87) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6002,Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z6901,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4606 u120 120),(R Z7633 u92 92),(R u78 Z692 78)⟩,⟨Z1507,Z5362,Z1507,Z1507⟩,⟨Z2336,Z6234,Z2336,Z2336⟩,⟨Z3384,Z7006,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3644,Z7182,(R u4 Z153 4)⟩,⟨Z859,Z4991,Z859,Z859⟩,⟨Z1779,(R Z5555 u120 120),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6533,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3861,Z7304,(R u4 Z347 4)⟩,⟨Z1093,Z5114,Z1093,Z1093⟩,⟨Z1973,Z5778,Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6767,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4355 u91 91) u120 120),Z7457,(R u4 Z560 4)⟩,⟨Z1310,(R Z5257 u87 87),Z1310,Z1310⟩,⟨Z2154,Z6054,Z2154,Z2154⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6922,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z708,Z4688,Z7675,Z708⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z5393 u120 120),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2365,Z6298,Z2365,Z2365⟩,⟨Z3430,Z7043,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3713,Z7205,(R u1 Z176 1)⟩,⟨Z913,Z5021,Z913,Z913⟩,⟨(R u4 Z1831 4),Z5653,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6602,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R Z7350 u92 92),(R u1 Z389 1)⟩,⟨Z1120,Z5155,Z1120,Z1120⟩,⟨Z2007,Z5827,Z2007,Z2007⟩,⟨(R u53 Z2821 53),Z6803,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4406 u120 120),Z7506,(R Z622 u14 14)⟩,⟨Z1350,(R Z5291 u87 87),Z1350,Z1350⟩,⟨Z2207,Z6114,Z2207,Z2207⟩,⟨Z3257,Z6942,Z3257,Z3257⟩⟩,⟨⟨Z724,(R Z4904 u87 87),Z7756,Z724⟩,⟨Z1572,(R Z5429 u91 91),Z1572,Z1572⟩,⟨(R u48 Z2405 48),Z6340,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3528,Z7079,(R u1 Z8 1)⟩,⟨Z730,Z4913,Z7783,Z730⟩,⟨(R u96 Z1583 96),(R Z5448 u91 91),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u48 Z2410 48),Z6362,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u65 Z207 65),Z3724,Z7220,(R u65 Z207 65)⟩,⟨Z922,Z5034,Z922,Z922⟩,⟨(R u53 Z1881 53),Z5664,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u116 Z2696 116),Z6620,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4068,Z7367,(R u65 Z418 65)⟩,⟨Z1126,Z5163,Z1126,Z1126⟩,⟨Z2012,(R Z5834 u120 120),Z2012,Z2012⟩,⟨(R (R Z2857 u87 87) u120 120),Z6822,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z629 78),Z4420,(R Z7519 u92 92),(R u78 Z629 78)⟩,⟨Z1396,(R Z5305 u87 87),Z1396,Z1396⟩,⟨Z2215,Z6129,Z2215,Z2215⟩,⟨(R u64 Z3266 64),Z6959,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,Z7112,(R u65 Z28 65)⟩,⟨Z747,(R Z4936 u87 87),Z747,Z747⟩,⟨(R u65 Z1689 65),(R (R Z5505 u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2442,Z6426,Z2442,Z2442⟩⟩,⟨⟨(R u78 Z268 78),Z3784,Z7248,(R u78 Z268 78)⟩,⟨(R u4 Z976 4),(R Z5071 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1929,(R Z5698 u120 120),Z1929,Z1929⟩,⟨(R u53 Z2736 53),(R Z6720 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z473 78),Z4186,(R Z7412 u92 92),(R u78 Z473 78)⟩,⟨Z1186,(R Z5194 u87 87),Z1186,Z1186⟩,⟨Z2033,Z5964,Z2033,Z2033⟩,⟨(R u121 Z2939 121),Z6878,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4546,(R Z7582 u92 92),(R u78 Z681 78)⟩,⟨Z1479,Z5334,Z1479,Z1479⟩,⟨Z2316,Z6195,Z2316,Z2316⟩,⟨Z3352,(R Z6983 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3606,Z7159,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z4964 u91 91),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1744,Z5541,Z1744,Z1744⟩,⟨(R u64 (R u48 Z2464 48) 64),(R Z6493 u92 92),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨Z329,Z3829,Z7287,Z329⟩,⟨(R u53 Z1039 53),(R Z5096 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1962,Z5745,Z1962,Z1962⟩,⟨Z2753,Z6749,Z2753,Z2753⟩⟩,⟨⟨Z532,(R Z4256 u91 91),(R Z7436 u92 92),Z532⟩,⟨(R u121 Z1280 121),(R Z5227 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),Z6018,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3013 57),Z6907,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4632,Z7646,(R u78 Z697 78)⟩,⟨(R u96 Z1527 96),Z5372,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2347,Z6254,Z2347,Z2347⟩,⟨Z3412,Z7018,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3675,Z7190,(R u68 Z160 68)⟩,⟨Z887,Z5001,Z887,Z887⟩,⟨Z1791,Z5564,Z1791,Z1791⟩,⟨(R Z2582 u52 52),Z6542,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u68 Z365 68),Z3875,Z7320,(R u68 Z365 68)⟩,⟨Z1103,Z5133,Z1103,Z1103⟩,⟨Z1982,Z5788,Z1982,Z1982⟩,⟨(R u117 Z2789 117),Z6780,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4374,Z7465,(R u68 Z583 68)⟩,⟨Z1331,(R Z5266 u87 87),Z1331,Z1331⟩,⟨(R Z2162 u44 44),Z6070,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 Z3173 64),Z6928,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z713,Z4704,(R Z7699 u92 92),Z713⟩,⟨(R u78 Z1545 78),Z5407,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2383 78),Z6309,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3465,Z7056,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3536,Z7087,(R u1 Z13 1)⟩,⟨Z735,Z4920,Z7800,Z735⟩,⟨(R u96 Z1634 96),(R (R Z5460 u91 91) u120 120),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2414,Z6378,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z214 65),Z3738,(R Z7227 u92 92),(R u65 Z214 65)⟩,⟨Z935,Z5046,Z935,Z935⟩,⟨(R u53 Z1891 53),Z5674,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2722 53),Z6644,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4108 u120 120),Z7380,(R u65 Z427 65)⟩,⟨Z1132,Z5170,Z1132,Z1132⟩,⟨Z2018,Z5856,Z2018,Z2018⟩,⟨(R Z2882 u52 52),(R Z6829 u92 92),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4500 u120 120),Z7535,(R u78 Z634 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5313 u91 91),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u108 Z2220 108),Z6146,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u64 (R (R Z3286 u32 32) u60 60) 64),Z6965,(R u64 (R (R Z3286 u32 32) u60 60) 64),(R u64 (R (R Z3286 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R Z7122 u92 92),(R u65 Z32 65)⟩,⟨Z751,Z4942,Z751,Z751⟩,⟨(R u65 Z1700 65),Z5524,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,(R Z6450 u92 92),Z2446,Z2446⟩⟩,⟨⟨Z281,Z3791,Z7253,Z281⟩,⟨(R u4 Z987 4),Z5076,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1942,(R Z5704 u120 120),Z1942,Z1942⟩,⟨(R u117 Z2740 117),Z6732,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z482,(R Z4200 u87 87),Z7416,Z482⟩,⟨(R Z1208 u32 32),(R Z5200 u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2047 48),Z5974,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2943 121),Z6889,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4570,Z7598,(R u78 Z685 78)⟩,⟨Z1495,Z5352,Z1495,Z1495⟩,⟨Z2321,Z6206,Z2321,Z2321⟩,⟨Z3359,(R Z6989 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3632,Z7174,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u1 Z814 1),Z4969,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),Z5546,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u64 (R u48 Z2474 48) 64),(R Z6506 u92 92),(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z334,Z3835,(R Z7296 u92 92),Z334⟩,⟨(R u117 Z1067 117),Z5103,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,(R Z5757 u120 120),Z1966,Z1966⟩,⟨(R u53 Z2757 53),Z6754,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z544 u91 91),Z4306,Z7444,(R Z544 u91 91)⟩,⟨Z1299,(R Z5234 u87 87),Z1299,Z1299⟩,⟨(R u121 Z2123 121),Z6036,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6911,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4644,Z7657,(R u78 Z701 78)⟩,⟨Z1531,Z5380,Z1531,Z1531⟩,⟨(R u48 Z2351 48),Z6268,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3418,Z7031,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,Z7194,(R u68 Z165 68)⟩,⟨Z895,(R Z5008 u120 120),Z895,Z895⟩,⟨Z1808,Z5576,Z1808,Z1808⟩,⟨(R u116 Z2602 116),Z6553,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u68 Z372 68),Z3879,Z7335,(R u68 Z372 68)⟩,⟨Z1110,Z5140,Z1110,Z1110⟩,⟨Z1995,(R Z5807 u120 120),Z1995,Z1995⟩,⟨(R u53 Z2808 53),Z6785,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z611,Z4382,Z7475,Z611⟩,⟨(R Z1339 u122 122),(R Z5275 u87 87),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2171,Z6080,Z2171,Z2171⟩,⟨(R (R Z3205 u122 122) u128 128),Z6934,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z717,(R Z4716 u120 120),(R Z7720 u92 92),Z717⟩,⟨Z1565,(R Z5413 u120 120),Z1565,Z1565⟩,⟨(R u78 Z2393 78),Z6322,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3471,Z7064,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3542,Z7095,(R u65 Z20 65)⟩,⟨Z739,(R Z4926 u87 87),Z7827,Z739⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R Z5477 u91 91) u120 120),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨Z2418,Z6392,Z2418,Z2418⟩⟩,⟨⟨Z228,Z3760,Z7231,Z228⟩,⟨Z947,(R Z5053 u120 120),Z947,Z947⟩,⟨(R u117 Z1907 117),Z5681,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2726 53),Z6664,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z436,Z4126,Z7398,Z436⟩,⟨Z1141,Z5181,Z1141,Z1141⟩,⟨Z2024,(R Z5864 u120 120),Z2024,Z2024⟩,⟨(R u57 Z2918 57),Z6842,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z639,Z4510,Z7553,Z639⟩,⟨Z1455,(R Z5321 u91 91),Z1455,Z1455⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6160,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3323,Z6972,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,Z7131,(R u4 (R u1 Z36 1) 4)⟩,⟨Z755,Z4950,Z755,Z755⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨(R Z2450 u112 112),Z6466,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z302,Z3805,Z7261,Z302⟩,⟨(R u68 Z1008 68),Z5080,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1949,Z5717,Z1949,Z1949⟩,⟨(R u117 Z2744 117),Z6736,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z499,(R Z4224 u87 87),(R Z7423 u92 92),Z499⟩,⟨Z1235,(R (R Z5208 u87 87) u91 91),Z1235,Z1235⟩,⟨(R (R Z2079 u100 100) u120 120),Z5989,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2952 57),Z6895,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4584,Z7619,(R u78 Z689 78)⟩,⟨Z1499,Z5357,Z1499,Z1499⟩,⟨Z2328,Z6220,Z2328,Z2328⟩,⟨Z3376,Z6998,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3639,Z7179,(R u4 Z147 4)⟩,⟨(R u65 Z849 65),(R Z4975 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5551,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6520 u92 92),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,Z7300,(R u4 Z341 4)⟩,⟨Z1087,Z5109,Z1087,Z1087⟩,⟨Z1970,Z5766,Z1970,Z1970⟩,⟨(R u53 Z2761 53),Z6760,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4340 u91 91),Z7450,(R u4 Z551 4)⟩,⟨Z1304,(R Z5252 u87 87),Z1304,Z1304⟩,⟨Z2131,Z6044,Z2131,Z2131⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6918,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z705,(R Z4678 u120 120),Z7669,Z705⟩,⟨Z1535,Z5388,Z1535,Z1535⟩,⟨(R u48 Z2359 48),Z6280,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3425,Z7040,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3708,Z7199,(R u68 Z171 68)⟩,⟨Z903,Z5015,Z903,Z903⟩,⟨(R Z1816 u100 100),(R Z5582 u120 120),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2633,Z6570,Z2633,Z2633⟩⟩,⟨⟨(R u68 Z379 68),Z3883,(R Z7343 u92 92),(R u68 Z379 68)⟩,⟨Z1116,Z5149,Z1116,Z1116⟩,⟨Z2003,Z5823,Z2003,Z2003⟩,⟨(R u53 Z2818 53),Z6790,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z615,Z4392,(R Z7501 u92 92),Z615⟩,⟨Z1347,(R Z5286 u87 87),Z1347,Z1347⟩,⟨(R Z2187 u122 122),Z6092,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3209 u122 122),Z6938,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z721,Z4730,Z7745,Z721⟩,⟨Z1569,(R Z5421 u91 91),Z1569,Z1569⟩,⟨(R u48 Z2402 48),Z6334,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7107 u92 92),(R u65 Z24 65)⟩,⟨Z743,(R Z4931 u87 87),Z743,Z743⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5495 u91 91) u120 120),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2438,Z6409,Z2438,Z2438⟩⟩,⟨⟨(R Z254 u14 14),Z3776,(R Z7238 u92 92),(R Z254 u14 14)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5063 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u117 Z1914 117),Z5693,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2731 53),Z6714,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z464,Z4136,Z7402,Z464⟩,⟨Z1154,(R Z5188 u120 120),Z1154,Z1154⟩,⟨Z2028,Z5914,Z2028,Z2028⟩,⟨(R u57 Z2926 57),Z6859,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z645,Z4524,Z7572,Z645⟩,⟨Z1472,Z5328,Z1472,Z1472⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6182,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3337,Z6976,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3595,Z7141,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u48 Z765 48),(R Z4957 u91 91),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1736,Z5536,Z1736,Z1736⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6478,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨Z311,Z3823,Z7269,Z311⟩,⟨(R u53 Z1027 53),Z5087,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1955,(R Z5728 u120 120),Z1955,Z1955⟩,⟨(R u117 Z2749 117),Z6742,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z514,(R Z4246 u87 87),Z7430,Z514⟩,⟨(R u121 Z1268 121),(R (R Z5221 u87 87) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6006,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),Z6902,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4608 u120 120),(R Z7635 u92 92),(R u78 Z693 78)⟩,⟨Z1509,Z5364,Z1509,Z1509⟩,⟨Z2342,Z6236,Z2342,Z2342⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3647,Z7184,(R u4 Z154 4)⟩,⟨Z864,Z4994,Z864,Z864⟩,⟨Z1782,Z5557,Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6534,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3866,Z7310,(R u4 Z351 4)⟩,⟨Z1098,Z5127,Z1098,Z1098⟩,⟨Z1974,(R Z5779 u120 120),Z1974,Z1974⟩,⟨(R u117 Z2785 117),(R Z6768 u92 92),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4356 u91 91) u120 120),Z7458,(R u4 Z563 4)⟩,⟨Z1313,(R Z5259 u87 87),Z1313,Z1313⟩,⟨(R Z2157 u44 44),Z6056,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3158,Z6923,Z3158,Z3158⟩⟩,⟨⟨Z709,Z4690,Z7682,Z709⟩,⟨(R u96 Z1539 96),Z5395,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2379,Z6302,Z2379,Z2379⟩,⟨Z3441,Z7046,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3718,Z7209,(R u1 Z180 1)⟩,⟨Z914,(R Z5025 u120 120),Z914,Z914⟩,⟨Z1871,Z5657,Z1871,Z1871⟩,⟨(R u116 Z2645 116),Z6606,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3888,Z7353,(R u1 Z392 1)⟩,⟨Z1121,Z5156,Z1121,Z1121⟩,⟨Z2008,(R Z5828 u120 120),Z2008,Z2008⟩,⟨(R u53 Z2822 53),Z6806,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4407 u120 120),Z7508,(R Z623 u14 14)⟩,⟨Z1358,(R (R Z5299 u87 87) u120 120),Z1358,Z1358⟩,⟨Z2209,Z6118,Z2209,Z2209⟩,⟨(R (R Z3258 u123 123) u128 128),Z6943,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨Z725,Z4905,Z7763,Z725⟩,⟨Z1573,(R Z5430 u91 91),Z1573,Z1573⟩,⟨(R u48 Z2406 48),Z6350,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3500,Z7074,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3530,Z7083,(R u1 Z9 1)⟩,⟨Z731,Z4915,Z7784,Z731⟩,⟨(R u96 Z1589 96),(R (R Z5450 u91 91) u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u48 Z2411 48),Z6366,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7221,(R u65 Z208 65)⟩,⟨Z924,Z5035,Z924,Z924⟩,⟨(R u53 Z1885 53),(R Z5668 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6630,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4077,Z7371,(R u65 Z421 65)⟩,⟨Z1127,Z5166,Z1127,Z1127⟩,⟨Z2013,Z5837,Z2013,Z2013⟩,⟨(R u64 Z2868 64),Z6823,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4472,Z7525,(R u78 Z631 78)⟩,⟨Z1397,(R (R Z5308 u87 87) u120 120),Z1397,Z1397⟩,⟨(R u108 Z2216 108),Z6130,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u64 (R u48 Z3267 48) 64),(R Z6960 u92 92),(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,Z7114,(R u65 Z29 65)⟩,⟨Z748,(R Z4937 u91 91),Z748,Z748⟩,⟨(R u65 Z1692 65),(R Z5508 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z6434,Z2443,Z2443⟩⟩,⟨⟨(R u78 Z269 78),Z3786,Z7249,(R u78 Z269 78)⟩,⟨(R u4 Z978 4),(R Z5072 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1935,Z5700,Z1935,Z1935⟩,⟨(R u117 Z2737 117),Z6725,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z476,Z4188,Z7413,Z476⟩,⟨Z1189,(R Z5196 u87 87),Z1189,Z1189⟩,⟨(R u48 Z2035 48),Z5966,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2940 121),Z6884,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4548,(R Z7584 u92 92),(R u78 Z682 78)⟩,⟨Z1485,(R Z5336 u120 120),Z1485,Z1485⟩,⟨Z2318,Z6196,Z2318,Z2318⟩,⟨Z3353,(R Z6985 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3611,Z7160,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),(R Z4965 u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1746,Z5542,Z1746,Z1746⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z6494 u92 92),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z330 u87 87),Z3830,Z7293,(R Z330 u87 87)⟩,⟨(R u117 Z1056 117),(R (R Z5098 u91 91) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z5748 u120 120),Z1963,Z1963⟩,⟨(R u53 Z2754 53),Z6750,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z540 u91 91),Z4272,(R Z7438 u92 92),(R Z540 u91 91)⟩,⟨(R Z1282 u91 91),(R Z5229 u87 87),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2117 121),Z6020,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3014 57),Z6908,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4634 u120 120),Z7648,(R u78 Z698 78)⟩,⟨(R u96 Z1528 96),Z5374,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2348,Z6262,Z2348,Z2348⟩,⟨Z3413,Z7019,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3677,(R Z7191 u92 92),(R u68 Z161 68)⟩,⟨Z888,Z5002,Z888,Z888⟩,⟨Z1802,Z5565,Z1802,Z1802⟩,⟨Z2585,Z6545,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R Z7332 u92 92),(R u68 Z366 68)⟩,⟨Z1105,(R Z5134 u120 120),Z1105,Z1105⟩,⟨Z1984,(R Z5792 u120 120),Z1984,Z1984⟩,⟨(R Z2805 u120 120),Z6781,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z4376,Z7468,(R u108 (R u68 Z587 68) 108)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5267 u87 87),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u108 Z2163 108),Z6074,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u64 Z3174 64),Z6929,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z714,Z4706,(R Z7701 u92 92),Z714⟩,⟨(R u78 Z1546 78),(R Z5408 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2384 78),Z6310,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3467,Z7058,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3538,Z7089,(R u1 Z14 1)⟩,⟨Z736,(R Z4921 u87 87),Z7805,Z736⟩,⟨(R u96 Z1635 96),(R Z5462 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2415,Z6380,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z218 65),Z3739,Z7228,(R u65 Z218 65)⟩,⟨Z938,(R Z5047 u120 120),Z938,Z938⟩,⟨(R u117 Z1900 117),(R Z5676 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2723 53),Z6658,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4114,Z7384,(R u65 Z428 65)⟩,⟨Z1134,Z5171,Z1134,Z1134⟩,⟨Z2021,(R Z5858 u120 120),Z2021,Z2021⟩,⟨(R u57 Z2914 57),(R Z6833 u92 92),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4506,Z7536,(R u78 Z635 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5315 u91 91),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u108 Z2222 108),Z6148,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3317,Z6967,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3583,(R Z7124 u92 92),(R u65 Z33 65)⟩,⟨Z752,Z4944,Z752,Z752⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2447,Z6453,Z2447,Z2447⟩⟩,⟨⟨Z289,Z3792,Z7254,Z289⟩,⟨(R u68 Z999 68),Z5077,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1943,Z5707,Z1943,Z1943⟩,⟨(R u117 Z2741 117),Z6733,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4212 u87 87),Z7417,(R u78 Z485 78)⟩,⟨(R u96 Z1219 96),(R (R Z5204 u87 87) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2060,Z5978,Z2060,Z2060⟩,⟨(R u121 Z2944 121),Z6891,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4572,Z7599,(R u78 Z686 78)⟩,⟨Z1496,Z5353,Z1496,Z1496⟩,⟨Z2322,Z6210,Z2322,Z2322⟩,⟨Z3372,Z6994,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,Z7176,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z840 65),Z4971,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1762 u100 100),(R Z5547 u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u48 (R Z2476 u44 44) 48),(R Z6510 u92 92),(R u48 (R Z2476 u44 44) 48),(R u48 (R Z2476 u44 44) 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,Z7297,(R u4 Z335 4)⟩,⟨(R u117 Z1069 117),Z5104,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1967,Z5759,Z1967,Z1967⟩,⟨(R u53 Z2758 53),Z6756,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4316 u91 91),Z7445,(R Z545 u91 91)⟩,⟨Z1300,(R Z5247 u87 87),Z1300,Z1300⟩,⟨(R u121 Z2125 121),Z6038,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6913,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4646,Z7661,(R u78 Z702 78)⟩,⟨(R u78 Z1532 78),Z5381,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2353,Z6270,Z2353,Z2353⟩,⟨Z3420,Z7037,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z7195,(R u68 Z166 68)⟩,⟨Z897,Z5010,Z897,Z897⟩,⟨(R Z1813 u100 100),(R Z5577 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2605,Z6554,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z373 68),Z3880,Z7337,(R u68 Z373 68)⟩,⟨Z1113,Z5142,Z1113,Z1113⟩,⟨Z1998,(R Z5812 u120 120),Z1998,Z1998⟩,⟨(R u53 Z2809 53),Z6786,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z612,Z4384,Z7476,Z612⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5276 u87 87),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u108 Z2173 108),Z6086,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z6935 u92 92),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z718,(R Z4718 u120 120),(R Z7727 u92 92),Z718⟩,⟨Z1566,(R Z5414 u120 120),Z1566,Z1566⟩,⟨(R u78 Z2394 78),Z6324,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3472,Z7065,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z7097,(R u65 Z21 65)⟩,⟨Z740,(R Z4927 u87 87),Z7837,Z740⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z5484 u91 91) u120 120),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2419,Z6402,Z2419,Z2419⟩⟩,⟨⟨(R Z249 u14 14),Z3761,Z7232,(R Z249 u14 14)⟩,⟨(R (R Z964 u87 87) u91 91),Z5056,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u117 Z1909 117),(R Z5683 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2727 53),Z6690,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z440,Z4127,Z7399,Z440⟩,⟨Z1146,Z5182,Z1146,Z1146⟩,⟨Z2025,(R Z5865 u120 120),Z2025,Z2025⟩,⟨(R u57 Z2920 57),Z6845,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z640,Z4511,Z7561,Z640⟩,⟨Z1469,(R (R Z5323 u91 91) u120 120),Z1469,Z1469⟩,⟨(R u108 Z2272 108),Z6170,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3325,Z6973,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,Z7133,(R u4 (R u1 Z37 1) 4)⟩,⟨Z756,Z4951,Z756,Z756⟩,⟨Z1729,Z5531,Z1729,Z1729⟩,⟨(R Z2451 u112 112),Z6469,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z303,Z3806,Z7262,Z303⟩,⟨(R u116 (R u68 Z1012 68) 116),Z5083,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨Z1951,(R Z5721 u120 120),Z1951,Z1951⟩,⟨(R u117 Z2745 117),(R Z6737 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z500,(R Z4236 u87 87),Z7426,Z500⟩,⟨(R u57 Z1239 57),(R (R Z5210 u87 87) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5990,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),Z6897,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4586,Z7620,(R u78 Z690 78)⟩,⟨Z1500,(R Z5359 u120 120),Z1500,Z1500⟩,⟨Z2332,Z6221,Z2332,Z2332⟩,⟨Z3378,Z7003,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3641,Z7180,(R u4 Z151 4)⟩,⟨(R u65 Z851 65),Z4977,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,Z5553,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6522 u92 92),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,Z7301,(R u4 Z345 4)⟩,⟨Z1088,(R Z5111 u120 120),Z1088,Z1088⟩,⟨Z1971,Z5767,Z1971,Z1971⟩,⟨(R u53 Z2762 53),Z6761,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4353 u91 91) u120 120),Z7454,(R u4 Z554 4)⟩,⟨Z1305,(R (R Z5254 u87 87) u120 120),Z1305,Z1305⟩,⟨Z2136,Z6046,Z2136,Z2136⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6920,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z706,(R Z4680 u120 120),Z7670,Z706⟩,⟨(R u78 Z1536 78),Z5391,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2360 48),Z6284,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,Z7041,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3710,Z7203,(R (R u68 Z174 68) u100 100)⟩,⟨Z908,(R Z5017 u120 120),Z908,Z908⟩,⟨(R u4 Z1822 4),(R Z5583 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2634 u52 52),Z6574,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z384,Z3884,(R Z7347 u92 92),Z384⟩,⟨Z1118,Z5152,Z1118,Z1118⟩,⟨Z2004,(R Z5824 u120 120),Z2004,Z2004⟩,⟨(R u53 Z2819 53),Z6800,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z618,Z4404,Z7502,Z618⟩,⟨Z1348,(R (R Z5288 u87 87) u120 120),Z1348,Z1348⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨Z3211,Z6939,Z3211,Z3211⟩⟩,⟨⟨Z722,Z4731,Z7750,Z722⟩,⟨Z1570,(R Z5425 u91 91),Z1570,Z1570⟩,⟨(R u48 Z2403 48),Z6336,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3493,(R Z7071 u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,Z7108,(R u65 Z25 65)⟩,⟨Z744,(R Z4932 u87 87),Z744,Z744⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z5498 u91 91),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2439,Z6410,Z2439,Z2439⟩⟩,⟨⟨(R u78 Z262 78),Z3778,(R Z7242 u92 92),(R u78 Z262 78)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5065 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u117 Z1917 117),(R Z5694 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2732 53),Z6715,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z465 u14 14),Z4172,Z7405,(R Z465 u14 14)⟩,⟨Z1155,(R Z5189 u120 120),Z1155,Z1155⟩,⟨Z2029,Z5954,Z2029,Z2029⟩,⟨(R u57 Z2927 57),Z6865,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z651,Z4536,Z7574,Z651⟩,⟨Z1473,Z5329,Z1473,Z1473⟩,⟨Z2295,Z6186,Z2295,Z2295⟩,⟨Z3339,Z6978,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3596,Z7142,(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4958 u91 91),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1737,Z5537,Z1737,Z1737⟩,⟨(R u48 Z2458 48),Z6480,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z316,Z3826,Z7272,Z316⟩,⟨(R u53 Z1032 53),(R Z5088 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1957,Z5730,Z1957,Z1957⟩,⟨(R u117 Z2750 117),Z6744,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z515,(R Z4248 u87 87),Z7431,Z515⟩,⟨(R u121 Z1270 121),(R Z5223 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6008,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3010 57),Z6904,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4614,(R Z7637 u92 92),(R u78 Z694 78)⟩,⟨Z1518,Z5365,Z1518,Z1518⟩,⟨Z2344,Z6246,Z2344,Z2344⟩,⟨Z3386,Z7010,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,Z7185,(R u4 Z156 4)⟩,⟨Z873,Z4996,Z873,Z873⟩,⟨Z1787,Z5560,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6537,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z3868,Z7314,(R u4 Z352 4)⟩,⟨Z1099,Z5128,Z1099,Z1099⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6773,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4362 u91 91),Z7461,(R u68 Z574 68)⟩,⟨Z1319,(R Z5260 u87 87),Z1319,Z1319⟩,⟨(R Z2158 u44 44),(R Z6058 u92 92),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u64 Z3170 64),Z6924,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z710,(R Z4694 u120 120),(R Z7690 u92 92),Z710⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5396,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2380,Z6304,Z2380,Z2380⟩,⟨Z3445,Z7047,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3719,Z7215,(R u1 Z186 1)⟩,⟨Z915,Z5028,Z915,Z915⟩,⟨(R u53 Z1874 53),(R Z5659 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u116 Z2649 116),Z6614,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3967,Z7356,(R u1 Z396 1)⟩,⟨Z1123,Z5157,Z1123,Z1123⟩,⟨Z2009,Z5830,Z2009,Z2009⟩,⟨(R u117 Z2843 117),Z6815,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4408 u120 120),Z7509,(R u78 Z626 78)⟩,⟨Z1363,(R Z5301 u87 87),Z1363,Z1363⟩,⟨(R Z2210 u44 44),Z6122,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z3259 u123 123) u128 128),Z6947,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨Z726,Z4907,Z7772,Z726⟩,⟨(R Z1576 u32 32),(R Z5443 u91 91),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u48 Z2407 48),Z6354,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3501,Z7075,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R Z7084 u92 92),(R u1 Z11 1)⟩,⟨Z732,(R Z4917 u120 120),Z7791,Z732⟩,⟨Z1595,(R Z5452 u91 91),Z1595,Z1595⟩,⟨Z2412,Z6370,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z212 65),Z3735,Z7223,(R u65 Z212 65)⟩,⟨Z928,(R Z5043 u120 120),Z928,Z928⟩,⟨(R u53 Z1887 53),Z5670,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6638,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4104,Z7373,(R u65 Z422 65)⟩,⟨Z1128,Z5167,Z1128,Z1128⟩,⟨Z2014,(R Z5853 u120 120),Z2014,Z2014⟩,⟨(R u64 Z2874 64),Z6825,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4494,Z7528,(R u78 Z632 78)⟩,⟨(R Z1415 u32 32),(R (R Z5309 u87 87) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u108 Z2217 108),Z6138,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z6962,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z7115,(R u65 Z30 65)⟩,⟨Z749,Z4938,Z749,Z749⟩,⟨(R u65 Z1694 65),Z5521,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6436,Z2444,Z2444⟩⟩,⟨⟨(R u78 Z274 78),Z3787,Z7250,(R u78 Z274 78)⟩,⟨(R u4 Z982 4),(R Z5073 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z5701,Z1937,Z1937⟩,⟨(R u117 Z2738 117),Z6728,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4192 u87 87),Z7414,(R u78 Z478 78)⟩,⟨Z1198,(R Z5198 u87 87),Z1198,Z1198⟩,⟨(R u48 Z2038 48),Z5970,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2941 121),Z6885,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4552,Z7593,(R u78 Z683 78)⟩,⟨Z1487,Z5338,Z1487,Z1487⟩,⟨Z2319,Z6198,Z2319,Z2319⟩,⟨Z3355,(R Z6986 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,Z7167,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4967,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1755,Z5543,Z1755,Z1755⟩,⟨(R u48 Z2469 48),(R Z6498 u92 92),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z332 u87 87),Z3832,Z7294,(R Z332 u87 87)⟩,⟨(R u117 Z1058 117),(R Z5100 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1964,(R Z5749 u120 120),Z1964,Z1964⟩,⟨(R u53 Z2755 53),Z6752,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z541,Z4296,(R Z7440 u92 92),Z541⟩,⟨Z1288,(R (R Z5231 u87 87) u120 120),Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3015 57),Z6909,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4636 u120 120),Z7649,(R u78 Z699 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5376,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u48 Z2349 48),Z6264,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3415,Z7023,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3680,Z7192,(R u68 Z162 68)⟩,⟨Z890,Z5003,Z890,Z890⟩,⟨Z1803,Z5572,Z1803,Z1803⟩,⟨(R u116 Z2598 116),Z6546,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u68 Z367 68),Z3877,Z7333,(R u68 Z367 68)⟩,⟨Z1107,Z5136,Z1107,Z1107⟩,⟨Z1986,Z5795,Z1986,Z1986⟩,⟨Z2806,(R Z6782 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u108 (R u68 Z590 68) 108),Z4378,Z7470,(R u108 (R u68 Z590 68) 108)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5269 u87 87),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u108 Z2164 108),Z6075,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3183,Z6932,Z3183,Z3183⟩⟩,⟨⟨Z715,Z4708,(R Z7702 u92 92),Z715⟩,⟨Z1553,Z5410,Z1553,Z1553⟩,⟨Z2391,Z6318,Z2391,Z2391⟩,⟨Z3469,Z7061,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3539,Z7091,(R u1 Z15 1)⟩,⟨Z737,(R Z4923 u87 87),Z7812,Z737⟩,⟨(R u96 Z1640 96),(R (R Z5469 u91 91) u120 120),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2416,Z6386,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z219 65),Z3741,Z7229,(R u65 Z219 65)⟩,⟨Z940,Z5049,Z940,Z940⟩,⟨(R u117 Z1903 117),Z5678,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2724 53),Z6660,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4116,Z7385,(R u65 Z430 65)⟩,⟨Z1135,Z5178,Z1135,Z1135⟩,⟨Z2022,(R Z5859 u120 120),Z2022,Z2022⟩,⟨(R u57 Z2916 57),(R Z6835 u92 92),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z637,Z4508,Z7540,Z637⟩,⟨Z1447,(R Z5317 u91 91),Z1447,Z1447⟩,⟨(R u108 Z2224 108),Z6154,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3319,Z6968,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R Z7125 u92 92),(R u65 Z34 65)⟩,⟨Z753,Z4946,Z753,Z753⟩,⟨Z1706,Z5527,Z1706,Z1706⟩,⟨(R Z2448 u112 112),Z6454,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z295,Z3801,Z7258,Z295⟩,⟨(R u68 Z1002 68),Z5078,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,(R Z5713 u120 120),Z1945,Z1945⟩,⟨(R u117 Z2742 117),Z6734,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z490,(R Z4216 u87 87),Z7419,Z490⟩,⟨(R u96 Z1222 96),(R Z5206 u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z5982,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6893,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4574 u120 120),Z7601,(R u78 Z687 78)⟩,⟨Z1497,Z5354,Z1497,Z1497⟩,⟨Z2323,Z6212,Z2323,Z2323⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R Z7177 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z843 65),Z4973,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z5549,Z1763,Z1763⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6512 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,Z7298,(R u4 Z339 4)⟩,⟨(R Z1070 u87 87),Z5105,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1968,Z5763,Z1968,Z1968⟩,⟨(R u53 Z2759 53),Z6757,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z546,(R Z4328 u91 91),Z7447,Z546⟩,⟨Z1301,(R Z5248 u87 87),Z1301,Z1301⟩,⟨(R u121 Z2126 121),Z6040,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6914,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4648,Z7663,(R u78 Z703 78)⟩,⟨Z1533,Z5382,Z1533,Z1533⟩,⟨Z2354,Z6272,Z2354,Z2354⟩,⟨Z3422,Z7038,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3686,Z7196,(R u68 Z168 68)⟩,⟨Z899,Z5011,Z899,Z899⟩,⟨(R Z1814 u100 100),Z5579,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2611 u122 122),Z6557,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,Z7339,(R u68 Z377 68)⟩,⟨Z1114,(R Z5144 u120 120),Z1114,Z1114⟩,⟨Z2001,(R Z5813 u120 120),Z2001,Z2001⟩,⟨(R u53 Z2810 53),Z6787,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z613,Z4386,Z7483,Z613⟩,⟨Z1343,(R (R Z5281 u87 87) u120 120),Z1343,Z1343⟩,⟨(R u108 Z2175 108),Z6088,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3207 u122 122) u128 128),Z6936,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z719,(R Z4720 u120 120),Z7738,Z719⟩,⟨Z1567,Z5417,Z1567,Z1567⟩,⟨(R Z2395 u112 112),Z6326,(R Z2395 u112 112),(R Z2395 u112 112)⟩,⟨Z3488,Z7068,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7101,(R u65 Z22 65)⟩,⟨Z741,(R Z4928 u87 87),Z741,Z741⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z5486 u91 91),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨Z2420,Z6403,Z2420,Z2420⟩⟩,⟨⟨(R Z250 u14 14),Z3763,Z7234,(R Z250 u14 14)⟩,⟨(R Z966 u87 87),(R Z5057 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1911 117),Z5685,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2728 53),Z6692,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4128,(R Z7400 u92 92),(R Z461 u14 14)⟩,⟨Z1151,Z5185,Z1151,Z1151⟩,⟨Z2026,Z5868,Z2026,Z2026⟩,⟨(R u57 Z2921 57),Z6850,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z641,Z4512,Z7568,Z641⟩,⟨Z1470,(R Z5325 u91 91),Z1470,Z1470⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6174,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3327,Z6974,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,Z7134,(R u4 (R u1 Z38 1) 4)⟩,⟨Z757,(R Z4954 u91 91),Z757,Z757⟩,⟨Z1734,Z5532,Z1734,Z1734⟩,⟨(R Z2452 u112 112),Z6470,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z304,Z3808,Z7266,Z304⟩,⟨(R u116 (R u68 Z1015 68) 116),(R Z5084 u120 120),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z1952,Z5723,Z1952,Z1952⟩,⟨(R u117 Z2747 117),Z6738,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z506,(R (R Z4238 u87 87) u120 120),Z7427,Z506⟩,⟨(R u57 Z1242 57),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z5998,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z2954 57),Z6898,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4602,Z7627,(R u78 Z691 78)⟩,⟨Z1505,Z5361,Z1505,Z1505⟩,⟨Z2334,Z6222,Z2334,Z2334⟩,⟨Z3382,Z7005,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3642,Z7181,(R u4 Z152 4)⟩,⟨(R u65 Z854 65),Z4978,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z5554,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6524 u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3857,Z7303,(R u4 Z346 4)⟩,⟨Z1090,Z5113,Z1090,Z1090⟩,⟨Z1972,(R Z5775 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2763 53),Z6764,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4354 u91 91) u120 120),Z7455,(R u4 Z557 4)⟩,⟨Z1308,(R Z5256 u87 87),Z1308,Z1308⟩,⟨Z2143,Z6050,Z2143,Z2143⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6921 u92 92),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z707,Z4686,Z7674,Z707⟩,⟨(R u96 Z1537 96),Z5392,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u48 Z2362 48),Z6294,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3428,(R Z7042 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z175,Z3712,(R Z7204 u92 92),Z175⟩,⟨Z911,Z5019,Z911,Z911⟩,⟨(R u4 Z1825 4),Z5586,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2635 u52 52),Z6589,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z387,Z3885,(R Z7349 u92 92),Z387⟩,⟨Z1119,(R Z5153 u120 120),Z1119,Z1119⟩,⟨Z2005,Z5826,Z2005,Z2005⟩,⟨(R u53 Z2820 53),Z6802,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4405 u120 120),Z7504,(R Z621 u14 14)⟩,⟨Z1349,(R Z5290 u87 87),Z1349,Z1349⟩,⟨Z2204,Z6112,Z2204,Z2204⟩,⟨Z3237,Z6940,Z3237,Z3237⟩⟩,⟨⟨Z723,Z4732,Z7755,Z723⟩,⟨Z1571,(R (R Z5427 u91 91) u120 120),Z1571,Z1571⟩,⟨(R u48 Z2404 48),Z6338,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3495,Z7072,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7110,(R u65 Z26 65)⟩,⟨Z745,(R (R Z4933 u87 87) u120 120),Z745,Z745⟩,⟨Z1659,(R (R Z5499 u91 91) u120 120),Z1659,Z1659⟩,⟨Z2440,Z6414,Z2440,Z2440⟩⟩,⟨⟨(R u78 Z263 78),Z3780,(R Z7244 u92 92),(R u78 Z263 78)⟩,⟨Z970,(R Z5067 u87 87),Z970,Z970⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,⟨(R u53 Z2733 53),Z6716,(R u53 Z2733 53),(R u53 Z2733 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4174 u120 120),Z7408,(R Z466 u14 14)⟩,⟨Z1182,Z5192,Z1182,Z1182⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z6870,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4538 u120 120),Z7575,(R u78 Z679 78)⟩,⟨Z1474,Z5330,Z1474,Z1474⟩,⟨Z2299,Z6193,Z2299,Z2299⟩,⟨Z3341,Z6979,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3601,Z7148,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u78 Z785 78),(R Z4961 u91 91),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1738,(R Z5538 u120 120),Z1738,Z1738⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6482,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨Z322,Z3827,Z7279,Z322⟩,⟨(R u53 Z1036 53),(R Z5090 u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1959,Z5731,Z1959,Z1959⟩,⟨(R u117 Z2751 117),Z6745,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z517,(R Z4250 u87 87),(R Z7434 u92 92),Z517⟩,⟨(R u121 Z1271 121),(R Z5224 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6014,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3011 57),Z6905,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4616,(R Z7639 u92 92),(R u78 Z695 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5369 u120 120),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2345,Z6248,Z2345,Z2345⟩,⟨Z3388,Z7013,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3671,Z7188,(R u4 Z157 4)⟩,⟨Z882,(R Z4998 u120 120),Z882,Z882⟩,⟨Z1788,Z5561,Z1788,Z1788⟩,⟨Z2560,Z6538,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z353 4),Z3873,Z7316,(R u4 Z353 4)⟩,⟨Z1100,Z5129,Z1100,Z1100⟩,⟨Z1976,(R Z5784 u120 120),Z1976,Z1976⟩,⟨(R u117 Z2787 117),Z6775,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4364 u91 91),Z7462,(R u68 Z577 68)⟩,⟨Z1320,(R Z5263 u87 87),Z1320,Z1320⟩,⟨(R Z2159 u44 44),Z6061,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u64 Z3171 64),Z6925,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z711,(R Z4696 u120 120),(R Z7691 u92 92),Z711⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5404 u120 120),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u78 Z2381 78),(R Z6306 u92 92),(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3462,Z7050,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3721,(R Z7216 u92 92),(R u65 Z202 65)⟩,⟨Z916,Z5030,Z916,Z916⟩,⟨(R u53 Z1877 53),Z5661,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2665 u123 123),Z6616,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4056 u87 87),Z7359,(R u1 Z398 1)⟩,⟨Z1124,Z5159,Z1124,Z1124⟩,⟨Z2010,Z5831,Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R Z6818 u92 92),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z627 78),Z4414,(R Z7512 u92 92),(R u78 Z627 78)⟩,⟨Z1364,(R Z5302 u87 87),Z1364,Z1364⟩,⟨(R Z2212 u44 44),(R Z6126 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3260 u123 123) u128 128),Z6949,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z728,Z4909,Z7778,Z728⟩,⟨(R Z1578 u32 32),(R Z5445 u91 91),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u48 Z2408 48),(R Z6358 u92 92),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3503,Z7076,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38940 ok38940)
