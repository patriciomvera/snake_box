import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s27069 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 6493947550754970746902) (lf 155653)) (node (lf 12416589993) (lf 1135024762163740677) (lf 12416589993) (lf 12416589993)) (node (lf 5302181903) (lf 1026916379263418414) (lf 5302181903) (lf 5302181903)) (node (lf 7449927727) (lf 139654620708954) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 102258474057733) (lf 96767761055776) (lf 10403045515)) (node (lf 12148170899) (lf 102258474057756) (lf 12148170899) (lf 12148170899)) (node (lf 16443449493) (lf 7896134304032744914996) (lf 16443449493) (lf 16443449493)) (node (lf 2040053) (lf 1130522264061280282) (lf 2040053) (lf 2040053))) (node (node (lf 83417800140907063963435012) (lf 837768490630152197) (lf 14765572166) (lf 83417800140907063963435012)) (node (lf 9224218816401005428890) (lf 1117005965339246620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107619407) (lf 1135030259721961526) (lf 6107619407) (lf 6107619407)) (node (lf 3416479) (lf 7969660049559096819724) (lf 3416479) (lf 3416479))) (node (node (lf 270363) (lf 102263641817146) (lf 270363) (lf 270363)) (node (lf 4899528773) (lf 17046093868) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803303) (lf 1080976068271882316) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 84671925010446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 9060057116) (lf 91269531746326) (lf 1335443)) (node (lf 837765199679471754) (lf 138547391594586) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 53331750412365) (lf 918829987535618094) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 9298276031209849946212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112159649513604) (lf 125353251864620) (lf 7231916400593078714404) (lf 112159649513604)) (node (lf 101716973740181) (lf 963865983540641820) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 9298167918430513791028) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 1022420480512458788) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1026919677798285317) (lf 1253401) (lf 1253401)) (node (lf 138551150198964) (lf 17046388764) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709823778976) (lf 8855355991966666555450) (lf 123709823778976) (lf 123709823778976)) (node (lf 3227925) (lf 6051252709085342334988) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 139650460065850) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 1080976068271767596) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 8855401038958056620110) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457359) (lf 8560117990604973473806) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1171591) (lf 113258757996572) (lf 7674566195271317061658) (lf 1171591)) (node (lf 11142328842871013457958) (lf 1117018059967332357) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132505178595473) (lf 9298185929530488422446) (lf 132505178595473) (lf 132505178595473)) (node (lf 974947) (lf 1022407284762116108) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 810743599364210734) (lf 101166210285606) (lf 2214731789)) (node (lf 11437512781245968695318) (lf 1135006070465789980) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12691900403601495359512) (lf 1026922976333217846) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905641238713) (lf 1022420481854636088) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14563877013) (lf 139650057429044) (lf 14563877013) (lf 14563877013)) (node (lf 1597507) (lf 139654889177116) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 1035930175722438714) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391789) (lf 8560036924712169029644) (lf 3391789) (lf 3391789))) (node (node (lf 125906229469349) (lf 139651667558405) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 125351037190188) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056431) (lf 9298276019115222040654) (lf 2056431) (lf 2056431)) (node (lf 3391845) (lf 6789095454835348815892) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384581) (lf 138546786828293) (lf 7674692296060883664922) (lf 1384581)) (node (lf 26941189365777) (lf 139653412855910) (lf 26941189365777) (lf 26941189365777)) (node (lf 6107586627) (lf 7527109350565335220276) (lf 6107586627) (lf 6107586627)) (node (lf 2056419) (lf 1022401787874983958) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252850316) (lf 1008901982968873006) (lf 127555160834096) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 1080966172666970140) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 139651801792566) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 15235481688) (lf 2072701) (lf 2072701))) (node (node (lf 18143888236565) (lf 136348368306230) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369576645) (lf 927840484519739436) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 1144052856300470330) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522869) (lf 5682263785514463297550) (lf 3522869) (lf 3522869))) (node (node (lf 1384489) (lf 1080977169327194190) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 139654620708908) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 1144052858179518550) (lf 7315693613) (lf 7315693613)) (node (lf 3539307) (lf 90169885884436) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 3441021) (lf 8559982887014198624278) (lf 548883)) (node (lf 1400875) (lf 139652338728967) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 139649654112302) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 1144039664710877280) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 112159112134700) (lf 990895282852429856) (lf 13624369291)) (node (lf 1482805) (lf 6040158236) (lf 1482805) (lf 1482805)) (node (lf 990910679371776148) (lf 9298086853637220974644) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 1022413883174158368) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190675) (lf 918833288956182580) (lf 14765719640) (lf 99516071190675)) (node (lf 68723570860085) (lf 1008923970718318620) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 139653278367798) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 5903633720499123699724) (lf 3383707) (lf 3383707))) (node (node (lf 1812127759) (lf 1026922978548154426) (lf 1812127759) (lf 1812127759)) (node (lf 5436416069) (lf 102260621656108) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 8486511192379956658252) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 990879888481452046) (lf 3293509) (lf 3293509)))) (node (node (node (lf 106501) (lf 98964972404764) (lf 101165136543766) (lf 106501)) (node (lf 33538124849165) (lf 17046757466) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 9150512897748741242926) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 1144046262183395430) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5301985295) (lf 131948911886341) (lf 6936804524210208047140) (lf 5301985295)) (node (lf 101716973625493) (lf 1080959575597105180) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 9298185932829023305780) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1022420480646676518) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214797333) (lf 1035926879268028468) (lf 2214797333) (lf 2214797333)) (node (lf 17114292399) (lf 1135030259721961500) (lf 17114292399) (lf 17114292399)) (node (lf 843875) (lf 8265069188806141919290) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 990879888347234316) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 112159112249420) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 963883575726948396) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 139651801890894) (lf 909387) (lf 909387)) (node (lf 3178841) (lf 107761669537806) (lf 3178841) (lf 3178841)))) (node (node (node (lf 204807) (lf 8926216220) (lf 87971265249306) (lf 204807)) (node (lf 11879702699) (lf 1135032459349426276) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 1144046258425298990) (lf 123709085556881) (lf 123709085556881)) (node (lf 811059) (lf 1130488178395004942) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 95666571755566) (lf 118758396592166) (lf 5436088337)) (node (lf 31339772813337) (lf 117653515976732) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564384969) (lf 139650459451446) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521933496) (lf 1130511271226540092) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7969822190145161576596) (lf 113254932594693) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161600707) (lf 918829986595848236) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 8855446063959214129210) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522861) (lf 6936804511016068513804) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682161262724) (lf 963883578881130574) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12249124497688531386380) (lf 17046388780) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 1135024762163773526) (lf 1859755) (lf 1859755)) (node (lf 3539301) (lf 990876590349172756) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1646737) (lf 17046741020) (lf 990900780007997466) (lf 1646737)) (node (lf 11216124826914660876304) (lf 139654083944560) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728659) (lf 8264979113515059462196) (lf 1728659) (lf 1728659)) (node (lf 1859763) (lf 1022420479572934678) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 1035923580733145134) (lf 14765457464) (lf 10134659219)) (node (lf 11585104750433446281258) (lf 927853678659469340) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12765696388194831515674) (lf 1080981565829988406) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 15571116136) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 33537051025429) (lf 138547525812278) (lf 33537051025429) (lf 33537051025429)) (node (lf 56630687948871) (lf 1026919677798285356) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 8486430127586663841868) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 5903633721598635327502) (lf 3522871) (lf 3522871))) (node (node (lf 3288670245) (lf 1135020364721520718) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132676) (lf 7527082325669036064814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 1117015860944044122) (lf 16175177957) (lf 16175177957)) (node (lf 3441009) (lf 7674674278363839266836) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 7674566193072293806102) (lf 1335429)) (node (lf 3020251147) (lf 125353251864666) (lf 3020251147) (lf 3020251147)) (node (lf 131405532684431) (lf 837765194242801710) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 1144046261780742240) (lf 17114718415) (lf 17114718415))) (node (node (lf 42333143965709) (lf 117656804573228) (lf 114359947362336) (lf 42333143965709)) (node (lf 33538661720085) (lf 131948911886364) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854576788) (lf 1144031965176578100) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2023543) (lf 1022431475360464928) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 963869282075574277) (lf 1237015) (lf 1237015)) (node (lf 33538661785629) (lf 1135024762163740700) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332287299617) (lf 1135043453861691446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 1080966174076698682) (lf 1318945) (lf 1318945)) (node (lf 7047094345) (lf 1116994970222805036) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 8855464088253328293964) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260743) (lf 7674584203072756809742) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 9060139036) (lf 114359276273686) (lf 1155205)) (node (lf 90673421238059478307651596) (lf 1080987064797626464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 101553901350691461298454544) (lf 1144031964773924910) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367919587504) (lf 9298276037806919712880) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927820697673220230) (lf 136348502523948) (lf 103365099356196) (lf 927820697673220230)) (node (lf 9002857885867424759972) (lf 98959670804508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270019068054) (lf 1144046258827952180) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13872496543863466164312) (lf 1022435873809694758) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972959257) (lf 1116991672560844852) (lf 5972959257) (lf 5972959257)) (node (lf 1548449) (lf 139653278367772) (lf 1548449) (lf 1548449)) (node (lf 1859747) (lf 1144027567532654650) (lf 1859747) (lf 1859747)) (node (lf 3473693) (lf 6936714439023520940044) (lf 3473693) (lf 3473693))) (node (node (lf 8338730055520019054755) (lf 1026932871938015237) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893214411) (lf 1080977167783411756) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 1144037464479629390) (lf 614443) (lf 614443)) (node (lf 3359067) (lf 114358739402766) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605869320014184452) (lf 125353251864604) (lf 90170288537626) (lf 79791760605869320014184452)) (node (lf 16040468655) (lf 139653278654564) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906966728) (lf 837768490630168628) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056437) (lf 936826794463068174) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 918829986595848197) (lf 103365904662576) (lf 11879456911)) (node (lf 11511025036863824265240) (lf 136347495350300) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 136904298930391) (lf 1008918473160097846) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121530463204868280) (lf 1044959920737026108) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 50031738724379) (lf 8926216246) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681079912863791333380) (lf 1026916379263352876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 8855464078357723643962) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 103363488743436) (lf 3457327) (lf 3457327))) (node (node (lf 56628540203047) (lf 113258758094926) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 1135030259721961516) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 9298167937122211463254) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457383) (lf 6936696429023057936404) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7379454317793767374980) (lf 95666437472300) (lf 118757591285786) (lf 7379454317793767374980)) (node (lf 16174686353) (lf 139654620815480) (lf 16174686353) (lf 16174686353)) (node (lf 14564352197) (lf 1144016572013559860) (lf 14564352197) (lf 14564352197)) (node (lf 8389599349) (lf 1022407285701640218) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111059) (lf 1135002771930857477) (lf 114361826410556) (lf 10403111059)) (node (lf 11585104749883086422042) (lf 1117004865827602460) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16980353229) (lf 123151745499190) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 7674485122781442850828) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537319477261) (lf 17046757430) (lf 33537319477261) (lf 33537319477261)) (node (lf 118211393167559) (lf 102258474139692) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642343) (lf 8265105227498765598796) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 990874390923231246) (lf 3277113) (lf 3277113))) (node (node (lf 7046897705) (lf 139651802259534) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 9150395804158429397038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1080989262411497562) (lf 15906676941) (lf 15906676941)) (node (lf 3424627) (lf 990895282047123476) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1335431) (lf 138547525812229) (lf 87970996813846) (lf 1335431)) (node (lf 12550791339) (lf 131950321729626) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416656526) (lf 9150422825756193669166) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856716849) (lf 9298194966416557129828) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017446539126980612) (lf 123151745122309) (lf 6936723459416915230756) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 810743593928343580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401623) (lf 139650057060404) (lf 5973401623) (lf 5973401623)) (node (lf 7986798679) (lf 16845635616) (lf 7986798679) (lf 7986798679))) (node (node (lf 83573018345606) (lf 98965106933812) (lf 83573018345606) (lf 83573018345606)) (node (lf 12685107381) (lf 126450683035676) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 7896125300132025040954) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244301) (lf 7674539165976971395084) (lf 3244301) (lf 3244301))) (node (node (lf 10625756950164750401552) (lf 1135009369000722437) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270279) (lf 963882476215304236) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063176) (lf 1144040762880344140) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440973) (lf 91268994875406) (lf 3440973) (lf 3440973)))) (node (node (node (lf 122887) (lf 112155286536197) (lf 6051252716781923729434) (lf 122887)) (node (lf 26941189349415) (lf 1035953267547095140) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573321) (lf 1116988373153300526) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085497268139327664) (lf 1022399588180606988) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1140973581) (lf 17046741036) (lf 127554355527716) (lf 1140973581)) (node (lf 9002857885867424645268) (lf 98962086723612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 927843783054671926) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 936845486160740400) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393367) (lf 1135006071204577332) (lf 12416393367) (lf 12416393367)) (node (lf 12685090993) (lf 1135039055815114780) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280612) (lf 9298122885732774887482) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 90169349013516) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1117004865827602437) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893197963) (lf 1026938369496236076) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 1144040763014561870) (lf 2056429) (lf 2056429)) (node (lf 3539291) (lf 5682272796012252938260) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1384583) (lf 131950455947292) (lf 6936804518712649908250) (lf 1384583)) (node (lf 11745419407) (lf 1135033558256893957) (lf 11745419407) (lf 11745419407)) (node (lf 8855446076609906933904) (lf 98962086740020) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056439) (lf 1022407285298987028) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 963865986829303854) (lf 990906279042613296) (lf 14026940557)) (node (lf 12416622745) (lf 963872580610506780) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 1026933971449659446) (lf 15101272265) (lf 15101272265)) (node (lf 1007675) (lf 15235334214) (lf 1007675) (lf 1007675))) (node (node (lf 12483518610) (lf 125353386082358) (lf 12483518610) (lf 12483518610)) (node (lf 125907840311491) (lf 139649654046764) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726957799) (lf 9298239979323086733370) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309873) (lf 118756651761676) (lf 3309873) (lf 3309873))) (node (node (lf 8486285992611741450374) (lf 1035941170838618117) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 139653278367788) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 9150666042126304673878) (lf 7584194637) (lf 7584194637)) (node (lf 3359083) (lf 87970862596116) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9597722763) (lf 98965106622508) (lf 6789140497428692369440) (lf 9597722763)) (node (lf 3959857203) (lf 139654889267324) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 8412634130898297126964) (lf 16443482329) (lf 16443482329)) (node (lf 8389566517) (lf 846761398985261082) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 139649654759470) (lf 14765555780) (lf 14161240211)) (node (lf 103916399648923) (lf 113255738097692) (lf 103916399648923) (lf 103916399648923)) (node (lf 794715) (lf 138546787336246) (lf 794715) (lf 794715)) (node (lf 140204511772910) (lf 5903624713299868942348) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 10478020865789331144716) (lf 963872580610506757) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8486430125394151096454) (lf 6040240172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 9298122895628379537484) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440955) (lf 6493947546356924235790) (lf 3440955) (lf 3440955))) (node (node (lf 15637749927) (lf 1080981567239487574) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 927837185984872494) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 139653412601946) (lf 7584211047) (lf 7584211047)) (node (lf 3424633) (lf 14765162516) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155655) (lf 3375485) (lf 7231817313704694988822) (lf 155655)) (node (lf 15637815465) (lf 1135024762768031830) (lf 15637815465) (lf 15637815465)) (node (lf 100949364581849158054887438) (lf 1035923578652377134) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449731119) (lf 139654889177178) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 102263507337260) (lf 6936804522011184791584) (lf 11476787339)) (node (lf 12550824099) (lf 112155286667292) (lf 12550824099) (lf 12550824099)) (node (lf 14832672917) (lf 927840485325258804) (lf 14832672917) (lf 14832672917)) (node (lf 16712114357) (lf 138003474497562) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182728842672787832836) (lf 837768495663366196) (lf 118761215164496) (lf 10182728842672787832836)) (node (lf 1548349) (lf 1135020364117164060) (lf 1548349) (lf 1548349)) (node (lf 745559) (lf 139653009899574) (lf 745559) (lf 745559)) (node (lf 3482023) (lf 990873291277369356) (lf 3482023) (lf 3482023))) (node (node (lf 2214780943) (lf 1008908577555300357) (lf 2214780943) (lf 2214780943)) (node (lf 5436416071) (lf 918836583665713196) (lf 5436416071) (lf 5436416071)) (node (lf 132506789404873) (lf 1117004865827717196) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 6125039686479826386958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 95666437472284) (lf 7674638250666331865110) (lf 1597587)) (node (lf 33538393350181) (lf 138547525812314) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434573) (lf 8265060175009817395246) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 1144050660095754340) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112159850864772) (lf 126450682658821) (lf 7674638258362913259556) (lf 112159850864772)) (node (lf 103915996995749) (lf 95663551791132) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 1144037462734798900) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 1130506871569350692) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910037) (lf 1026919680013271092) (lf 1677910037) (lf 1677910037)) (node (lf 1532079) (lf 1035951066443415580) (lf 1532079) (lf 1532079)) (node (lf 123709555343520) (lf 9150503897146556252218) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277077) (lf 6789122472035066576908) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 963882479369502796) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1117004865827602476) (lf 14564335817) (lf 14564335817)) (node (lf 9150666052578913616040) (lf 1144031966921408590) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211601) (lf 101164599672846) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 117656670355484) (lf 7969714100451206758426) (lf 1237127)) (node (lf 11142328842871013457934) (lf 1117018060839911524) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 123709085556937) (lf 1144039661355434030) (lf 123709085556937) (lf 123709085556937)) (node (lf 974931) (lf 1022418279878557708) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 95661135872005) (lf 7231970444888118886438) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 139650056749084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297584074776) (lf 1080966172666970166) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905641107641) (lf 1130506872911527992) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416458905) (lf 102263507337270) (lf 12416458905) (lf 12416458905)) (node (lf 4765294659) (lf 810743593928343596) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 1080966172667232314) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440941) (lf 7674638245168773726220) (lf 3440941) (lf 3440941))) (node (node (lf 810740302977712260) (lf 139651668025420) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12249124497688531386436) (lf 126450683035692) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 1144050658619359310) (lf 1958091) (lf 1958091)) (node (lf 3424613) (lf 6936669407425293664276) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646725) (lf 138547391594524) (lf 990895282449776666) (lf 1646725)) (node (lf 62125695688749) (lf 139653412872294) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586579) (lf 7600896326860307644468) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 1022405086409916438) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1008901980485435399) (lf 7674692312553558081592) (lf 1204243)) (node (lf 16711622809) (lf 1116994970222805020) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930377) (lf 117653784674358) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711436586065756268) (lf 16846094424) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 18143888236557) (lf 136348502523958) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369609413) (lf 963869282075574316) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394310) (lf 7896134317226884448332) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408183) (lf 5903624714399380570126) (lf 3408183) (lf 3408183))) (node (node (lf 3288670247) (lf 1117005965339246597) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629957) (lf 139654889177132) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 1026943867054456922) (lf 8389501005) (lf 8389501005)) (node (lf 3285391) (lf 7674638249566820237332) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 84672461881366) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 139652339130454) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 7527109347266800336942) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 8855473106447699329120) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 112159246352428) (lf 103364830920736) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 123151745122332) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854691476) (lf 1144027567130001460) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2007269) (lf 1022418281220735008) (lf 2007269) (lf 2007269))) (node (node (lf 12147925139) (lf 918833289090400308) (lf 127557845188696) (lf 12147925139)) (node (lf 33539064438813) (lf 1035945568885194780) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288977) (lf 139653412601910) (lf 6510288977) (lf 6510288977)) (node (lf 3178761) (lf 990874390789013516) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1026922978682372154) (lf 221207) (lf 221207)) (node (lf 5973286981) (lf 1008908577555300396) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 8855446073854818779212) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 87970459942926) (lf 3342661) (lf 3342661)))) (node (node (node (lf 172037) (lf 98965106622492) (lf 990895282181341206) (lf 172037)) (node (lf 90671650296583557193433100) (lf 1026943867054456837) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843418129) (lf 9298086850338686091310) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 9298276032309361573990) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113811198713999) (lf 131950321729580) (lf 7674674287159932289060) (lf 113811198713999)) (node (lf 134702591025317) (lf 1116988373152940060) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 1144039661758087220) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050661371723990) (lf 1130506871703568422) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3825410069) (lf 1080962874132037637) (lf 3825410069) (lf 3825410069)) (node (lf 17047175342) (lf 139653009899548) (lf 17047175342) (lf 17047175342)) (node (lf 1876195) (lf 8486430117691059191866) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 87970325725196) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 112159246467148) (lf 11476983971) (lf 11476983971)) (node (lf 5302231115) (lf 113255738097708) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 8486511193479468286030) (lf 909355) (lf 909355)) (node (lf 3211609) (lf 990900779202691086) (lf 3211609) (lf 3211609)))) (node (node (node (lf 335879) (lf 123151744991237) (lf 6936714446720102334490) (lf 335879)) (node (lf 97318524510351) (lf 1135032459483644004) (lf 97318524510351) (lf 97318524510351)) (node (lf 132505178579089) (lf 9298276001523035996206) (lf 132505178579089) (lf 132505178579089)) (node (lf 679987) (lf 1130491476929937422) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 837765192095219717) (lf 127554489745446) (lf 5436219409)) (node (lf 66524279136309) (lf 6040240156) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885015) (lf 927853678659469366) (lf 16711885015) (lf 16711885015)) (node (lf 1121531563521802424) (lf 1022425979681292348) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 113258623778870) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 963865983540641836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 9150593969139103825978) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359023) (lf 7674674273965792755724) (lf 3359023) (lf 3359023))) (node (node (lf 1026919682362613892) (lf 963883579015348302) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12249124496039062568972) (lf 1035951066443415596) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056395) (lf 139652338761814) (lf 2056395) (lf 2056395)) (node (lf 3359079) (lf 84672327663636) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384601) (lf 17045880839) (lf 108861986488346) (lf 1384601)) (node (lf 16174686383) (lf 1135043453861691397) (lf 16174686383) (lf 16174686383)) (node (lf 14430134467) (lf 8412553066105004310580) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 10067140630) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1080959577006932014) (lf 127555697705016) (lf 10403094675)) (node (lf 11585104750433446281242) (lf 963882476215304220) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101305037) (lf 1117010363385823286) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 16846225512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025421) (lf 17046093829) (lf 33537051025421) (lf 33537051025421)) (node (lf 98530627489893313900199942) (lf 1080962874132037676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243941) (lf 8855365009061525962828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178809) (lf 6789077437138304417806) (lf 3178809) (lf 3178809))) (node (node (lf 3825541157) (lf 1135020364855738446) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 810743596478529582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517101) (lf 1135030259721961562) (lf 16980517101) (lf 16980517101)) (node (lf 3457393) (lf 990893083023835156) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597573) (lf 9060057093) (lf 7969714098252183502870) (lf 1597573)) (node (lf 3154468899) (lf 126450683035653) (lf 3154468899) (lf 3154468899)) (node (lf 1071971074416656582) (lf 8264979110216524578862) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114718383) (lf 9298276029010826690656) (lf 17114718383) (lf 17114718383))) (node (node (lf 42334217805837) (lf 6040158213) (lf 118757993938976) (lf 42334217805837)) (node (lf 64324987297813) (lf 136347495268380) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1026919677798596660) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 138003474546720) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 963869285364187188) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810925) (lf 139652338728988) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890961617) (lf 139654620708918) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 1116994970222804997) (lf 2214830105) (lf 2214830105)) (node (lf 7047159881) (lf 1135009369000722476) (lf 7047159881) (lf 7047159881)) (node (lf 136904835899561) (lf 9150611993433217990732) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342663) (lf 7969732108252646506510) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1220741) (lf 102258473926661) (lf 118757322850326) (lf 1220741)) (node (lf 90673421238057828838834188) (lf 1135030260326170720) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085573325) (lf 1008901980485795886) (lf 123709085573325) (lf 123709085573325)) (node (lf 8892402629997261095088) (lf 1144050660901060720) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7600842263877932630150) (lf 138547391594540) (lf 114360215797796) (lf 7600842263877932630150)) (node (lf 9002857885867424759956) (lf 837768490630152220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 1144050656874528820) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164280) (lf 15235072038) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5973155865) (lf 1116991671687872519) (lf 5973155865) (lf 5973155865)) (node (lf 1515697) (lf 1117019159478976540) (lf 1515697) (lf 1515697)) (node (lf 1876069) (lf 8486466146488078221370) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 7674584201973245181964) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 1026932874152804428) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 1117005965339246636) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 1144039663502917710) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440987) (lf 118756785979406) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1106053) (lf 126450682527749) (lf 8560036932408750424090) (lf 1106053)) (node (lf 131403519221903) (lf 1080990361923141637) (lf 131403519221903) (lf 131403519221903)) (node (lf 8265082710607389065360) (lf 918833285130797108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007267) (lf 15234875406) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 918829990421299246) (lf 7674728336952530599984) (lf 14026940559)) (node (lf 11511308765289750265880) (lf 138546787041308) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 139651667558454) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056315) (lf 15235252284) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 9060433974) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 1080959575597105196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 9150611983537613340730) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522863) (lf 990899679556829196) (lf 3522863) (lf 3522863))) (node (node (lf 88858040197222780681601030) (lf 1008919575154917454) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849541) (lf 139653009899564) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 1144037465016500310) (lf 1941613) (lf 1941613)) (node (lf 3539303) (lf 7674566191972782178324) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1006739467) (lf 95666571690028) (lf 14765211674) (lf 1006739467)) (node (lf 1080961229026295952) (lf 139654620708871) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564352149) (lf 7600977391653600460852) (lf 14564352149) (lf 14564352149)) (node (lf 8121131109) (lf 1022408385213284378) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 1135002772535476270) (lf 118759872987196) (lf 12013723795)) (node (lf 12685107379) (lf 1135019264605519900) (lf 12685107379) (lf 12685107379)) (node (lf 138553499295948) (lf 125351037190198) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054572732) (lf 990869992742436876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537050976269) (lf 918836583665713157) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 112155286749228) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 8412679180088710447180) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 82472901722126) (lf 3309881) (lf 3309881))) (node (node (lf 11342766245) (lf 117653784674309) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 1144013273075974190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 139653278367834) (lf 16980484301) (lf 16980484301)) (node (lf 3252619) (lf 103364025614356) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 17046757381) (lf 6125057705276382412822) (lf 1204363)) (node (lf 11745452171) (lf 136347495645189) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416623758) (lf 9297996778346138517550) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129454063665) (lf 1144040764490956900) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112709673787531) (lf 123154228576300) (lf 7969741127546529169444) (lf 112709673787531)) (node (lf 93091568007182266614972436) (lf 95661135872028) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 8412724202890844700724) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1022408385884373028) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 1008905279020367877) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091067) (lf 131948912263196) (lf 16980091067) (lf 16980091067)) (node (lf 123709823844560) (lf 918836584605384762) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260685) (lf 7969687071156861091852) (lf 3260685) (lf 3260685))) (node (node (lf 15100813465) (lf 1135009369605242938) (lf 15100813465) (lf 15100813465)) (node (lf 15638012103) (lf 112156226453548) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063144) (lf 1144046260438564940) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457357) (lf 7674638246268285353998) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 112159112134684) (lf 6125039693076896153626) (lf 188423)) (node (lf 26941189349391) (lf 1080989262411497477) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178595529) (lf 1135002771931217966) (lf 132505178595529) (lf 132505178595529)) (node (lf 958563) (lf 693631315072991244) (lf 958563) (lf 958563))) (node (node (lf 2214731791) (lf 17046011911) (lf 8560081975002093977638) (lf 2214731791)) (node (lf 31339772796967) (lf 1008905279020367900) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 963872580610506806) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 936845487771353136) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877015) (lf 139650056749061) (lf 14563877015) (lf 14563877015)) (node (lf 12685090977) (lf 139654083772444) (lf 12685090977) (lf 12685090977)) (node (lf 107598382910851810972958756) (lf 1144031965579231290) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326245) (lf 6494001588452941152268) (lf 3326245) (lf 3326245))) (node (node (lf 88253503491431971867082756) (lf 1117004866700378188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 927853687049044106) (lf 1080981565829988396) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941707) (lf 9150666037728258162766) (lf 1941707) (lf 1941707)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1646727) (lf 136347495137285) (lf 990893083426488346) (lf 1646727)) (node (lf 16040452239) (lf 1135033558861054054) (lf 16040452239) (lf 16040452239)) (node (lf 8855446076609772716176) (lf 1008905279020384308) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023651) (lf 1022418280415428628) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 95666437832750) (lf 114361021104176) (lf 11879587985)) (node (lf 16711622837) (lf 102260621656092) (lf 16711622837) (lf 16711622837)) (node (lf 16711950553) (lf 1080977167783411766) (lf 16711950553) (lf 16711950553)) (node (lf 2072827) (lf 16845946950) (lf 2072827) (lf 2072827))) (node (node (lf 12483518602) (lf 126452763508790) (lf 12483518602) (lf 12483518602)) (node (lf 15369543875) (lf 98959670804524) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 1144046259230605370) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375413) (lf 1044956069225103372) (lf 3375413) (lf 3375413))) (node (node (lf 1035920284480454790) (lf 1035941172919189582) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 139653412601900) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 9298239994716249522262) (lf 7584194605) (lf 7584194605)) (node (lf 3391851) (lf 6936714443421567451156) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10403029131) (lf 3624239109) (lf 6936714450018637217824) (lf 10403029131)) (node (lf 3959873587) (lf 95660598984732) (lf 3959873587) (lf 3959873587)) (node (lf 14832836757) (lf 8486421107193269551156) (lf 14832836757) (lf 14832836757)) (node (lf 7852564533) (lf 1022420479841370138) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 139649654775854) (lf 127556503011396) (lf 7748434236364146507923)) (node (lf 12550824107) (lf 1008919572671741980) (lf 12550824107) (lf 12550824107)) (node (lf 6510272591) (lf 17046388790) (lf 6510272591) (lf 6510272591)) (node (lf 3195139) (lf 6789068428839538032652) (lf 3195139) (lf 3195139))) (node (node (lf 10478020867438799912972) (lf 963872583899070522) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8486466154191170060422) (lf 123151745204268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 1144031966787190860) (lf 132506789404901) (lf 132506789404901)) (node (lf 3473723) (lf 6936669404126758780942) (lf 3473723) (lf 3473723))) (node (node (lf 11879653541) (lf 1080981567373705302) (lf 11879653541) (lf 11879653541)) (node (lf 7449747535) (lf 963865983540707374) (lf 7449747535) (lf 7449747535)) (node (lf 7584211023) (lf 1117024657037197402) (lf 7584211023) (lf 7584211023)) (node (lf 3449251) (lf 127553281785876) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548875) (lf 3391869) (lf 7305604289999667413014) (lf 548875)) (node (lf 15637881001) (lf 139652338728965) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300615) (lf 1116988373153005614) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 8486529217773582450784) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 102263641554988) (lf 101165807632416) (lf 13624270987)) (node (lf 12550824083) (lf 113254932512796) (lf 12550824083) (lf 12550824083)) (node (lf 16443285653) (lf 8265069185507607035956) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 16845586458) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836929063844724740) (lf 837768495797583924) (lf 14765654096) (lf 10182836929063844724740)) (node (lf 33539064504365) (lf 139651801792540) (lf 33539064504365) (lf 33539064504365)) (node (lf 745551) (lf 1080989262411497526) (lf 745551) (lf 745551)) (node (lf 3514795) (lf 81373255860236) (lf 3514795) (lf 3514795))) (node (node (lf 270359) (lf 1008908580038639674) (lf 270359) (lf 270359)) (node (lf 5973286983) (lf 927843783054671916) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404841) (lf 139651667673164) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 6789122473134578204686) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597603) (lf 95666571690012) (lf 96767089967126) (lf 1597603)) (node (lf 26941055082509) (lf 17046388741) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 1144026467215704110) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 1144052859119042660) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1171471) (lf 126452763508780) (lf 7969786163542802956324) (lf 1171471)) (node (lf 103915996995733) (lf 1026916379263352860) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 8486529193584326639668) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 15235055652) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 1026919677798285319) (lf 3825410071) (lf 3825410071)) (node (lf 2089147) (lf 1080987063388209180) (lf 2089147) (lf 2089147)) (node (lf 1013430876934635680) (lf 1144026468021010490) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293461) (lf 6936696424625011425292) (lf 3293461) (lf 3293461))) (node (node (lf 11208532131) (lf 963882479503720524) (lf 11208532131) (lf 11208532131)) (node (lf 15638077641) (lf 1135019264605519916) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 1080977167783510094) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 990895281644470286) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 117656804573212) (lf 990879889286758426) (lf 1368199)) (node (lf 11142328842871013425166) (lf 1117018059967332359) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 132505178579145) (lf 1144040760867078190) (lf 132505178579145) (lf 132505178579145)) (node (lf 1007667) (lf 1130506869958737932) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 95666437537838) (lf 990895283255083046) (lf 5435957261)) (node (lf 1515577) (lf 102258474139676) (lf 1515577) (lf 1515577)) (node (lf 12691900407449987383320) (lf 1116994970222805046) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136904835801273) (lf 15235219512) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563942553) (lf 102263641554998) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 95661135872044) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 1116994970223067194) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 990888684440387596) (lf 3457325) (lf 3457325))) (node (node (lf 1026913085091496068) (lf 139651667558407) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12248998395249496195084) (lf 131948912263212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 1144052857642647630) (lf 1958059) (lf 1958059)) (node (lf 3457381) (lf 7674539170375017906196) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 138547525812252) (lf 103364428267546) (lf 1253521)) (node (lf 11215841098488869093392) (lf 1135039056419192944) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761491) (lf 7896044232040197341236) (lf 1761491) (lf 1761491)) (node (lf 2056371) (lf 1022408384944848918) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1026916381478387758) (lf 103366441533496) (lf 1543675923)) (node (lf 1116994424494424216) (lf 1135009369000722460) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 1008923970718318646) (lf 136904298930329) (lf 136904298930329)) (node (lf 14020088513050675347516) (lf 1859804) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537319477275) (lf 138546787041285) (lf 33537319477275) (lf 33537319477275)) (node (lf 8412634141899923931268) (lf 98962086723628) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 8265069198701746569292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424567) (lf 990873291411587086) (lf 3424567) (lf 3424567))) (node (node (lf 3825541159) (lf 1117005966212005966) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 810743594062610478) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 1035951066443415642) (lf 8389500973) (lf 8389500973)) (node (lf 3375473) (lf 96766955749396) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 6789122477532624715798) (lf 1138821)) (node (lf 3020251171) (lf 123151745499141) (lf 3020251171) (lf 3020251171)) (node (lf 131405666967695) (lf 7600896323561772761134) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718439) (lf 9150621011627589025888) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 113254932512773) (lf 107762877497376) (lf 1155085)) (node (lf 33538930286613) (lf 125351036813340) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070428668052) (lf 8855401024664405458996) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443547829) (lf 1022420480244023328) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 927840484519739397) (lf 15571058792) (lf 12147957909)) (node (lf 68723570860077) (lf 1080981565829988380) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288929) (lf 1135039055815114806) (lf 6510288929) (lf 6510288929)) (node (lf 3211529) (lf 82472767504396) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1035930177802911802) (lf 221199) (lf 221199)) (node (lf 7047028805) (lf 1026922976333217836) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 9150593979034708475980) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 6125057700878335901710) (lf 3162439) (lf 3162439)))) (node (node (node (lf 303109) (lf 3624108037) (lf 103364159832086) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1026943869269082208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 1144027566727348270) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 1144050660229972070) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113811198697611) (lf 136347495268357) (lf 101166076067876) (lf 113811198697611)) (node (lf 103915996881045) (lf 1135002771930857500) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 8855473082258443518004) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2039929) (lf 1022425978204897318) (lf 2039929) (lf 2039929))) (node (node (lf 5972893717) (lf 1080962875541815348) (lf 5972893717) (lf 5972893717)) (node (lf 1548473) (lf 1035953265466703900) (lf 1548473) (lf 1548473)) (node (lf 1892579) (lf 8855364999165921312826) (lf 1892579) (lf 1892579)) (node (lf 3375389) (lf 6493992581253686394892) (lf 3375389) (lf 3375389))) (node (node (lf 12013854883) (lf 1008918473160097797) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 1008919572671741996) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 8855446074954330406990) (lf 811083) (lf 811083)) (node (lf 3227993) (lf 108861181181966) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598023) (lf 123154228576284) (lf 7969732114849716273178) (lf 598023)) (node (lf 11879702695) (lf 139653278367749) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353737) (lf 1144050656471875630) (lf 132506252353737) (lf 132506252353737)) (node (lf 111830139851395718072385586) (lf 1022407284896333838) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956877) (lf 837765197128482862) (lf 101166881374256) (lf 9731956877)) (node (lf 66524279136281) (lf 123151745204252) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564384921) (lf 963882476215304246) (lf 14564384921) (lf 14564384921)) (node (lf 9187586568371679461560) (lf 1130522266342981692) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3959660571) (lf 117653515976709) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 95663551791148) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 9298167921729048674362) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408175) (lf 990893082486964236) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 113255738097669) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531337228) (lf 1080987063388209196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2056363) (lf 8855446079352376918102) (lf 2056363) (lf 2056363)) (node (lf 3408231) (lf 6051252713483388846100) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646745) (lf 17046757404) (lf 114359544709146) (lf 1646745)) (node (lf 132503030849681) (lf 1135043454465704056) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 8855274923874838855732) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 16845553686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 1116988373152940037) (lf 107764756545596) (lf 12013707411)) (node (lf 11585104750433446215706) (lf 1008918473160097820) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980386013) (lf 1135024762163740726) (lf 16980386013) (lf 16980386013)) (node (lf 139104127525053) (lf 5682236762817187397644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143888187405) (lf 17046741046) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 1135006070465789996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1144027568740614220) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211577) (lf 6936651389728249266190) (lf 3211577) (lf 3211577))) (node (node (lf 7046766629) (lf 139651801792517) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 8264952088618760306734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 139653009899610) (lf 16175177933) (lf 16175177933)) (node (lf 3482023) (lf 101165002326036) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 98965106622469) (lf 990879889018322966) (lf 1138823)) (node (lf 3959808043) (lf 126452897726554) (lf 3959808043) (lf 3959808043)) (node (lf 936862535504150670) (lf 8412553062806469427246) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040714415) (lf 1144050659827318880) (lf 16040714415) (lf 16040714415))) (node (node (lf 80999653353768227677749252) (lf 8926216236) (lf 14765260832) (lf 80999653353768227677749252)) (node (lf 93089501971846011145191444) (lf 138546786959388) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587207) (lf 1080962874132348980) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1044959918857977888) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 98962086723589) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570810909) (lf 123151745499164) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890961569) (lf 139654889177142) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326217) (lf 6789095450437302304780) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 1116994971095728186) (lf 6509830173) (lf 6509830173)) (node (lf 13490512069) (lf 139650459451436) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803273) (lf 1144039663368699980) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375437) (lf 90169483231246) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1351813) (lf 102263507337244) (lf 14765178902) (lf 1351813)) (node (lf 90673421238059478307602444) (lf 139653010202720) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132505178595533) (lf 1026916379263713326) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919390896) (lf 1144052859924349040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 927837190414786694) (lf 138547525812268) (lf 118758262374436) (lf 927837190414786694)) (node (lf 9002839869819446395028) (lf 927840484519739420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270018969750) (lf 1144052855897817140) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872496543863466033208) (lf 16845684774) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893333) (lf 1135006070465789957) (lf 10268893333) (lf 10268893333)) (node (lf 1515681) (lf 139653412601884) (lf 1515681) (lf 1515681)) (node (lf 57731139018789) (lf 8855401027962940342330) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211553) (lf 7969732107153134878732) (lf 3211553) (lf 3211553))) (node (node (lf 29140078370853) (lf 1035940071326973957) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980235) (lf 1135020364117164076) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 9150621001731984375886) (lf 1958125) (lf 1958125)) (node (lf 3473755) (lf 14765113358) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1187975) (lf 126452897726492) (lf 91269800181786) (lf 1187975)) (node (lf 96218744414351) (lf 1080990363332509798) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855378520966094717072) (lf 927840484519755828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007251) (lf 16845488142) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 927837189676056622) (lf 990899681972748336) (lf 10805715085)) (node (lf 11511308765289616048152) (lf 17046093852) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 113255738097718) (lf 136903762043081) (lf 136903762043081)) (node (lf 1024123) (lf 16845865020) (lf 1024123) (lf 1024123))) (node (node (lf 102264984453258) (lf 123151745204229) (lf 102264984453258) (lf 102264984453258)) (node (lf 11953940561512800755716) (lf 1116988373152940076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798886) (lf 1144039662160740410) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 8560226075896518934540) (lf 3211569) (lf 3211569))) (node (node (lf 127005338427555) (lf 1026933971449659397) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849485) (lf 1035953265466703916) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194661) (lf 8855464093750886432854) (lf 7584194661) (lf 7584194661)) (node (lf 3260777) (lf 7969714097152671875092) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1812045835) (lf 98959536521221) (lf 127553684439066) (lf 1812045835)) (node (lf 1466419) (lf 139654889177093) (lf 1466419) (lf 1466419)) (node (lf 14832787605) (lf 7896125296833490157620) (lf 14832787605) (lf 14832787605)) (node (lf 8121131061) (lf 1022413882771505178) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1135002772669693998) (lf 14765490236) (lf 14161207443)) (node (lf 12685107371) (lf 139651667558428) (lf 12685107371) (lf 12685107371)) (node (lf 6510305367) (lf 131948912263222) (lf 6510305367) (lf 6510305367)) (node (lf 1139548160517701820) (lf 78074720927756) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478020867438799962132) (lf 918836587491065914) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 127008023109831) (lf 113254932594732) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 8855401037858544992332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 5903651735997144842254) (lf 3359035) (lf 3359035))) (node (node (lf 11879653543) (lf 117656804606038) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 837765192095285294) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366860) (lf 1080990361923141722) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3375481) (lf 990899680093700116) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335435) (lf 2953019397) (lf 6936714444521079078934) (lf 1335435)) (node (lf 12550758563) (lf 136348368306266) (lf 12550758563) (lf 12550758563)) (node (lf 1071970524325265550) (lf 1144016571610906670) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992464) (lf 9298240002412830916708) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79174300680324) (lf 123154362794028) (lf 91270471270436) (lf 79174300680324)) (node (lf 93091568025196665124454420) (lf 837765192095219740) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839052823) (lf 8855446060660679245876) (lf 5839052823) (lf 5839052823)) (node (lf 7986667575) (lf 1022413883442593828) (lf 7986667575) (lf 7986667575))) (node (node (lf 117657945956486) (lf 1008905281503756340) (lf 117657945956486) (lf 117657945956486)) (node (lf 139100906021045) (lf 136347495645212) (lf 139100906021045) (lf 139100906021045)) (node (lf 1013430876934635680) (lf 8265060181606887161914) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178773) (lf 990876589812301836) (lf 3178773) (lf 3178773))) (node (node (lf 15100813457) (lf 1135009369739460666) (lf 15100813457) (lf 15100813457)) (node (lf 14027399365) (lf 1008918473160097836) (lf 14027399365) (lf 14027399365)) (node (lf 8855486620552901755048) (lf 1144050658485141580) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 96766553096206) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 113254932381701) (lf 6493974574551758274586) (lf 319495)) (node (lf 26941189316623) (lf 1080989263820882020) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353743) (lf 139649654407214) (lf 132506252353743) (lf 132506252353743)) (node (lf 958547) (lf 1022401787203895308) (lf 958547) (lf 958547))) (node (node (lf 3288473615) (lf 17046757420) (lf 96768163708966) (lf 3288473615)) (node (lf 31339772698647) (lf 1026919677798285340) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 102260621656118) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775325369) (lf 15235153968) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805780629) (lf 139650057412660) (lf 10805780629) (lf 10805780629)) (node (lf 12416589985) (lf 1135043453861691420) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076771388835266596) (lf 1008908577555562554) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 6936723446222775697420) (lf 3162407) (lf 3162407))) (node (node (lf 88255274378863047984037892) (lf 1135019265209892940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679437) (lf 1117010363385823276) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 9298239990318203011150) (lf 1941675) (lf 1941675)) (node (lf 3514795) (lf 7305586274501646270484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 136348368306204) (lf 101165404979226) (lf 1187973)) (node (lf 8781442908838841073806) (lf 1135033558995271782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1035926877187260468) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1022420479438716948) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 95666572050478) (lf 118759067680816) (lf 14027071633)) (node (lf 136901614280873) (lf 1008908577555300380) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272217) (lf 1117005965339246646) (lf 15101272217) (lf 15101272217)) (node (lf 2089211) (lf 15235416144) (lf 2089211) (lf 2089211))) (node (node (lf 102264984453258) (lf 126452897726518) (lf 102264984453258) (lf 102264984453258)) (node (lf 13758963909) (lf 837768490630152236) (lf 13758963909) (lf 13758963909)) (node (lf 135805324288199) (lf 9298276008120105762874) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424565) (lf 14765096972) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583082487942) (lf 1080977167783411717) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960662733) (lf 1135039055815114796) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 1144046261109653590) (lf 8389501029) (lf 8389501029)) (node (lf 3441003) (lf 7231862348601457147924) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11476770955) (lf 8925921324) (lf 90170691190816) (lf 11476770955)) (node (lf 12550840499) (lf 98959536521244) (lf 12550840499) (lf 12550840499)) (node (lf 16443449541) (lf 8855355988668131672116) (lf 16443449541) (lf 16443449541)) (node (lf 16980582645) (lf 1130506870898262042) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 98964972421172) (lf 990906280519008326) (lf 1220629)) (node (lf 12550824091) (lf 1035941170838618140) (lf 12550824091) (lf 12550824091)) (node (lf 794711) (lf 1026943867054456886) (lf 794711) (lf 794711)) (node (lf 3260675) (lf 6936642381429482881036) (lf 3260675) (lf 3260675))) (node (node (lf 2214813719) (lf 102260621656069) (lf 2214813719) (lf 2214813719)) (node (lf 8486466157489772093574) (lf 125351036895276) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835916005) (lf 1026932871938129996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3506491) (lf 990876589946519566) (lf 3506491) (lf 3506491))) (node (node (lf 12416524453) (lf 1117010363385823237) (lf 12416524453) (lf 12416524453)) (node (lf 5436465167) (lf 95663551856686) (lf 5436465167) (lf 5436465167)) (node (lf 7584210991) (lf 1135039055815114842) (lf 7584210991) (lf 7584210991)) (node (lf 3473785) (lf 5903651740395191353366) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 990876590483390486) (lf 286739)) (node (lf 8560118009301034123428) (lf 139652339114070) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912858300559) (lf 1135002771930923054) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 8855464099248444571744) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476885643) (lf 112155286667269) (lf 7674692299359418548256) (lf 11476885643)) (node (lf 837768498751226002) (lf 117653515894812) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1098999269854691524) (lf 9150512901047276126260) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 1022407286104293408) (lf 2072821) (lf 2072821))) (node (node (lf 10182836931263069331460) (lf 918833285130780677) (lf 127557308317776) (lf 10182836931263069331460)) (node (lf 33539064504349) (lf 117653784674332) (lf 33539064504349) (lf 33539064504349)) (node (lf 712783) (lf 1117018059967332406) (lf 712783) (lf 712783)) (node (lf 3547567) (lf 5682272791614206427148) (lf 3547567) (lf 3547567))) (node (node (lf 270351) (lf 1026922976333217797) (lf 270351) (lf 270351)) (node (lf 7047028807) (lf 963872580610506796) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 8412724216084984234060) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 7969714093854136991758) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7158066364012550996100) (lf 98959536390149) (lf 6936804516513626652694) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 17046741082) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418185) (lf 8265069182209072152622) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 9298240003512342544486) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3154255887) (lf 126452897726508) (lf 96768029491236) (lf 3154255887)) (node (lf 99517816152213) (lf 1035923578652311580) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 8855464075059188760628) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 16845668388) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 1035926877187244037) (lf 5972893719) (lf 5972893719)) (node (lf 2089135) (lf 1117015860944044060) (lf 2089135) (lf 2089135)) (node (lf 827491) (lf 927843783860142138) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 7969714092754625363980) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 112156226453509) (lf 11476967587) (lf 11476967587)) (node (lf 15638143177) (lf 139651667558444) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 1135020364117262414) (lf 892971) (lf 892971)) (node (lf 3342673) (lf 103363622961166) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1630343) (lf 6040027141) (lf 8560009910810986151962) (lf 1630343)) (node (lf 11142328842320922066958) (lf 1135032458745249797) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 132506252353741) (lf 9298239972726016966702) (lf 132506252353741) (lf 132506252353741)) (node (lf 811091) (lf 16845471756) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 95661135872007) (lf 103365233573926) (lf 3288604689)) (node (lf 31339772813353) (lf 113254932594716) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272279) (lf 1135009369000722486) (lf 15101272279) (lf 15101272279)) (node (lf 1121531563521933528) (lf 16845832248) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14564139161) (lf 112159112134710) (lf 14564139161) (lf 14564139161)) (node (lf 13624729795) (lf 837765192095219756) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 139650459713594) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506477) (lf 96766418878476) (lf 3506477) (lf 3506477))) (node (node (lf 8412526037914533249156) (lf 139651668041804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827885064449117683724) (lf 136347495645228) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 1080981565830021206) (lf 1859787) (lf 1859787)) (node (lf 3506533) (lf 7969687075554907602964) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1384593) (lf 17045880837) (lf 990899680496353306) (lf 1384593)) (node (lf 11216124826914795094032) (lf 139654083772421) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728707) (lf 837768492777685044) (lf 1728707) (lf 1728707)) (node (lf 1859795) (lf 1130494776001740822) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1035923578652311557) (lf 118759604551736) (lf 1812111379)) (node (lf 1531963) (lf 139650459451420) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 1026938369496236086) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1711436586065756220) (lf 2056412) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 15944730714125) (lf 138547391594550) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 1008905279020367916) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 8412643151291691417676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473719) (lf 81373390077966) (lf 3473719) (lf 3473719))) (node (node (lf 7046766631) (lf 1135020364117164037) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629901) (lf 6862999539014284247086) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 1080987063388209242) (lf 7315497005) (lf 7315497005)) (node (lf 3408241) (lf 6936804515414115024916) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 7231844335302459260950) (lf 1204357)) (node (lf 3959791659) (lf 125351037190149) (lf 3959791659) (lf 3959791659)) (node (lf 113813078204559) (lf 7896044228741662457902) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1144040764222521440) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 113258623778860) (lf 108862389141536) (lf 24740957921293)) (node (lf 31339638464533) (lf 126450682658844) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269451923604) (lf 9150548929844295155764) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007221) (lf 1130506871300915232) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 927840488210939956) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570860061) (lf 1117010363385823260) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223393) (lf 139654083772470) (lf 6510223393) (lf 6510223393)) (node (lf 3227913) (lf 5903651734897633214476) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 1080966172666970117) (lf 188431) (lf 188431)) (node (lf 5973352521) (lf 1080966172666970156) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 1144037464345411660) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211591) (lf 6936714440123032567822) (lf 3211591) (lf 3211591)))) (node (node (node (lf 565253) (lf 8925921308) (lf 108861718052886) (lf 565253)) (node (lf 90673421184014633310388236) (lf 1026943869403299936) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 101553310987325458780586000) (lf 8265105211006091182126) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587536) (lf 1144052859253260390) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783705509597364358) (lf 136348368306220) (lf 7674692301558441803812) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 139649654046748) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972895731106496662) (lf 1144040761269731380) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66527500640313) (lf 936839988602601510) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825475609) (lf 1116991671687872517) (lf 3825475609) (lf 3825475609)) (node (lf 1548465) (lf 1117018059967332380) (lf 1548465) (lf 1548465)) (node (lf 1859779) (lf 9298086856935755857978) (lf 1859779) (lf 1859779)) (node (lf 3440925) (lf 6789140486433576091660) (lf 3440925) (lf 3440925))) (node (node (lf 12013887651) (lf 1008918475643289676) (lf 12013887651) (lf 12013887651)) (node (lf 6107553867) (lf 1026933971449659436) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 9150593980134220103758) (lf 811051) (lf 811051)) (node (lf 3277145) (lf 990906276760911886) (lf 3277145) (lf 3277145)))) (node (node (node (lf 598057) (lf 125351036682245) (lf 990882088310046746) (lf 598057)) (node (lf 11879702671) (lf 139653278638180) (lf 11879702671) (lf 11879702671)) (node (lf 132506252353681) (lf 1144052855495163950) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 1022420479036063758) (lf 2023669) (lf 2023669))) (node (node (lf 10805715087) (lf 837765197262700590) (lf 990895283926171696) (lf 10805715087)) (node (lf 66524279119913) (lf 125351036895260) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509769) (lf 112156226453558) (lf 123709622509769) (lf 123709622509769)) (node (lf 1121531562716496056) (lf 138003474776124) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6107144219) (lf 117656670355510) (lf 6107144219) (lf 6107144219)) (node (lf 11953832472922519257092) (lf 1008901980485435436) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 1144037463137452090) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 990895281510252556) (lf 3440943) (lf 3440943))) (node (node (lf 30239724216359) (lf 113258623877198) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510062301387) (lf 1117015860944044076) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 9150593984532266614870) (lf 1663147) (lf 1663147)) (node (lf 3424615) (lf 6789122476433113088020) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646761) (lf 95660598984709) (lf 990910675612794906) (lf 1646761)) (node (lf 16174686377) (lf 139654620708869) (lf 16174686377) (lf 16174686377)) (node (lf 14832836819) (lf 9297996781644673400884) (lf 14832836819) (lf 14832836819)) (node (lf 2007157) (lf 1130491477735243802) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1116988374025961518) (lf 108864268189756) (lf 14161191059)) (node (lf 94905178115550791936065562) (lf 1080976068271767580) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139103322218701) (lf 139652338729014) (lf 139103322218701) (lf 139103322218701)) (node (lf 1139548161054703836) (lf 5903597691702104670220) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537319477269) (lf 17046093831) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768226848774) (lf 139650056749100) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 963882476483821644) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227961) (lf 7969669057857863204878) (lf 3227961) (lf 3227961))) (node (node (lf 3825606697) (lf 139651802243150) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 8486313017503677579310) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 1035953265466703962) (lf 16980484325) (lf 16980484325)) (node (lf 3539313) (lf 7674692292762348781588) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 136348368306183) (lf 8560009908611962896406) (lf 1204359)) (node (lf 3154468875) (lf 131948912263173) (lf 3154468875) (lf 3154468875)) (node (lf 8781587041621250719886) (lf 8855274920576303972398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 1144052858850607200) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 9060433964) (lf 127554087092256) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337380) (lf 17046011932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401671) (lf 1116991671688183860) (lf 5973401671) (lf 5973401671)) (node (lf 8121147447) (lf 15235022880) (lf 8121147447) (lf 8121147447))) (node (node (lf 118207768879251) (lf 98964972716084) (lf 118207768879251) (lf 118207768879251)) (node (lf 68723570745373) (lf 125351037190172) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890896033) (lf 7600977394952135344186) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195149) (lf 6936669403027247153164) (lf 3195149) (lf 3195149))) (node (node (lf 6509830161) (lf 1116994971229945914) (lf 6509830161) (lf 6509830161)) (node (lf 14027399367) (lf 927853678659469356) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803241) (lf 8855473095452583051340) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391821) (lf 7674593210272011567118) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1613957) (lf 102263641554972) (lf 127553416003606) (lf 1613957)) (node (lf 1433647) (lf 1035953265466703877) (lf 1433647) (lf 1433647)) (node (lf 114912858316945) (lf 1080959575597465646) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367650955440) (lf 1144052860461219960) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 927837190347636870) (lf 17046011909) (lf 14765293604) (lf 927837190347636870)) (node (lf 9002857884217955877012) (lf 963869282075574300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 918836583665713206) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113643491687329514818043960) (lf 1022420481317765168) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805780631) (lf 1135006071070359604) (lf 10805780631) (lf 10805780631)) (node (lf 1450145) (lf 1117024657037197340) (lf 1450145) (lf 1450145)) (node (lf 107598678076773038304280644) (lf 9150548933142830039098) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 990882087370522636) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 1080976068271767557) (lf 55528894308389) (lf 55528894308389)) (node (lf 13893198019) (lf 139651801792556) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 9298194954321929224270) (lf 1941731) (lf 1941731)) (node (lf 3490139) (lf 127552879132686) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1253511) (lf 131948911755269) (lf 96767358402586) (lf 1253511)) (node (lf 11745452175) (lf 1117019159478976517) (lf 11745452175) (lf 11745452175)) (node (lf 8855446076609906966672) (lf 963869282075590708) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007219) (lf 1022401787740766228) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 963865986695086126) (lf 107763951239216) (lf 11879456909)) (node (lf 12416622761) (lf 927843783054671900) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 1008919572671742006) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007707) (lf 16845930564) (lf 1007707) (lf 1007707))) (node (node (lf 10403070090) (lf 125353251864630) (lf 10403070090) (lf 10403070090)) (node (lf 13758931139) (lf 1135002771930857516) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563297027211302) (lf 1144040761672384570) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 114358605185036) (lf 3244337) (lf 3244337))) (node (node (lf 783718705347707014) (lf 1026933973664432206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301381) (lf 1135032458745249836) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389533805) (lf 1144040763551432790) (lf 8389533805) (lf 8389533805)) (node (lf 3309929) (lf 990879888884105236) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1812062219) (lf 98964972404780) (lf 6125057710773940551712) (lf 1812062219)) (node (lf 3691421747) (lf 139654889250940) (lf 3691421747) (lf 3691421747)) (node (lf 14832836805) (lf 918833286070501428) (lf 14832836805) (lf 14832836805)) (node (lf 8389566565) (lf 1022418280818081818) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 139649654046725) (lf 127555966140476) (lf 12013756563)) (node (lf 12685107355) (lf 963883575726948380) (lf 12685107355) (lf 12685107355)) (node (lf 6510305359) (lf 136347495645238) (lf 6510305359) (lf 6510305359)) (node (lf 9335178535360133824700) (lf 5682263784414951669772) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478020867438799962124) (lf 927843786745823290) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 7896134315035445444742) (lf 117653515976748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 9150548943038434689100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 6051225688587089690638) (lf 3391803) (lf 3391803))) (node (node (lf 12416524455) (lf 1035945571099918422) (lf 12416524455) (lf 12416524455)) (node (lf 5436465223) (lf 918829986595913774) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 1135033558256894042) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 114359142055956) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597579) (lf 8925839388) (lf 90170020102166) (lf 1597579)) (node (lf 12550758539) (lf 138546787336197) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 7600977388355065577518) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 1144046262049177700) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918813498284261508) (lf 125351036813317) (lf 6936768495413189017636) (lf 918813498284261508)) (node (lf 101716973740197) (lf 927837185984806940) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 9150593965840568942644) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114800375) (lf 1022418281489170468) (lf 17114800375) (lf 17114800375))) (node (node (lf 117657878806662) (lf 1008905281637974068) (lf 117657878806662) (lf 117657878806662)) (node (lf 16980091061) (lf 138546787336220) (lf 16980091061) (lf 16980091061)) (node (lf 123709823844512) (lf 8412634134196832010298) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195157) (lf 84671790792716) (lf 3195157) (lf 3195157))) (node (node (lf 123156108083344) (lf 139650459451397) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270277) (lf 1035940071326973996) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 1144052857508429900) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539277) (lf 6936804512115580141582) (lf 3539277) (lf 3539277)))) (node (node (node (lf 581639) (lf 113258623778844) (lf 6936696432321592819738) (lf 581639)) (node (lf 11142049619144025096206) (lf 1080989262411497479) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 123709085573265) (lf 1144037462332145710) (lf 123709085573265) (lf 123709085573265)) (node (lf 958515) (lf 1022405085738827788) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 810743593928343557) (lf 6936804525309719674918) (lf 5435957263)) (node (lf 11437512781245968695334) (lf 1080962874132037660) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12691792317210438467608) (lf 1008908577555300406) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 136905641238745) (lf 16845766704) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12416393365) (lf 139650056749063) (lf 12416393365) (lf 12416393365)) (node (lf 103366442483872) (lf 139654620708892) (lf 103366442483872) (lf 103366442483872)) (node (lf 130307766132933) (lf 1026922976333479994) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 7674593209172499939340) (lf 3375405) (lf 3375405))) (node (node (lf 125906229436579) (lf 1135019265344110668) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 139652338729004) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958115) (lf 1144046260572782670) (lf 1958115) (lf 1958115)) (node (lf 3375461) (lf 5903651739295679725588) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253509) (lf 136348502523932) (lf 7305757414586021543962) (lf 1253509)) (node (lf 1450033) (lf 139653412601861) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 139650056765492) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 16845537300) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 1008901980485435397) (lf 14765391920) (lf 14027202705)) (node (lf 136901614280857) (lf 1026922976333217820) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711885001) (lf 1135020364117164086) (lf 16711885001) (lf 16711885001)) (node (lf 2056379) (lf 16846028880) (lf 2056379) (lf 2056379))) (node (node (lf 102264984453258) (lf 131950321729590) (lf 102264984453258) (lf 102264984453258)) (node (lf 125907840344261) (lf 918833285130780716) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1144050657277182010) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473717) (lf 127552744914956) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583015338118) (lf 1080977169192976462) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 139654083772460) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 1144050659156230230) (lf 7315693645) (lf 7315693645)) (node (lf 3457387) (lf 7674584206371291693076) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13624254603) (lf 9060139052) (lf 91270202834976) (lf 13624254603)) (node (lf 12148170915) (lf 3624239132) (lf 12148170915) (lf 12148170915)) (node (lf 14564237461) (lf 1144026467618357300) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 1130517866014703642) (lf 16712114405) (lf 16712114405))) (node (node (lf 29139004497941) (lf 98965106638900) (lf 114362497499206) (lf 29139004497941)) (node (lf 12550758555) (lf 1080977167783411740) (lf 12550758555) (lf 12550758555)) (node (lf 794703) (lf 1117015860944044086) (lf 794703) (lf 794703)) (node (lf 3326211) (lf 7674512144379207122956) (lf 3326211) (lf 3326211))) (node (node (lf 2214813711) (lf 102263507599418) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 138546787041324) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 1035940071327088716) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522875) (lf 8559982882616152113166) (lf 3522875) (lf 3522875))) (node (node (lf 15637749925) (lf 1117010364258517078) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 1008901980485500974) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 139654083772506) (lf 7449927759) (lf 7449927759)) (node (lf 3187075) (lf 6051225692985136201750) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p27069 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b6c259823d093623628f1c7ab0e3f200438f51db889e112c8ed51e186122e2a8eecb6f06122e528edc4f31dcd2326464844f0882132c75148c98d8a18b42cb84e100e2170402085cd008a09740218ec71d7e39b472a8eb5057a08f44644ea38dba3a8c8ecd1d909ea13dc6d151d99b6214046e94ea38dba37b436e8e179b9613ec6d44db3951a16042cb8a510b8236cc31a8ea30cb2194436585c10b9a1b7453c86630b96476c8ee825d03b6009401091d906f2385c8efc13b0231477632c865123ba1b2a8edc6590ca21b2c36e8a79189e476c8eec0d309c201c28edc6dd14f2077475a8e55047a3afa70bc4b71c2d4766220807109ae475e1bd841ca3ab13948e9c44f00e13a8e546859713160b6c29981cb0dba47545f18ea323a5475636e8cb49d470c140dc832d1d45474e36f8c6f03723a9a8e4c7fb0ec9454e33d87f18ff61fc43264e178dba380c6e285011bc136ce5288db30cb2194470b86ca9dd746f43bd4e178dba29e417191c49b672a3431685970dba36cc70b86dd1c06172c2e084f709ea37146f084130832135c06891489b67294454685970dba29e4701862d0b96170427284d100e2378406884190a02371238bc8010e2d32a60a28bd781b601c2546c98b14a21704318862f151a00d401b8eeb1d4e14d476b4b69861a0c2443b4a8d81be194432c86c90402472436e86610b8201c48a980470aca298c7758eb50aa23b6a4c5ca510cc219642e0865123a6262c2c586310c5e151436485470402037c01b80710032080416d81c294a319642e086510b2a18bc1d186c69317262c52886df151a3b5416d8b691b6631aa5b4c30916d12a3636e8e2494970374038498ba3a6294432c86510d92165c2ca8ed51316292c182830917ad262e2e086df131626248ea8ca900e1292e33285c10ca22da41598033151a292c03891c5195318d406e833e951b0c341878a8c96d32da465451d394a2199432c86df0ca247242c58ed505c61b2c76381410566397c1468ca918d62da61868b68a393196432886c7028e1b226d9c3131719294632c865123a61b2c27086dd2392194432c91d30d92165c2ca91cb1be6294452786cb0b82475c8e28e090c6a110427b8db2a3af1b745288a4f0b8213948e591c5089e18d2517ca2d145e01c28eac98b131247123b1d11d0ec5474e16d86df06411c4602887110f5d473e8e7870ea3a31eb48e7c7f30f49473619c86308e731fcc39c51cb949e294403851c98cb21704328858b0c620ce436451c781a601c20adc14700e105660ad801b02b14716138826f00e11246107830d05d912262448655092146e634e91b8a2d71b6c8b551c3992e16e42da8503191e201465951c1828e08048dfc0df00e144e636c815122711dfe3c1877e8ecf1d9c8dec7ed0fa145be2d9916f0ef546ee36c827b05d13b6622b880286d30da476c51b982260b0a8dbc3690aa546d604081568de317ac378512b8bce024c89551b3886a105a8d8c3b107d146be1d08070a35b1c44028476f8fe61dba8d5c1ff0b411dce3dd8772a33f131c8cf47098e121cfa8d4c5ed0c5d469e30586348fbf1f7c2d951a58c0e1be2402c6a70df11c063808804a34708642e851a186c60fa28cfc4650961467632b866b09151ec640887b0a33701a4036819ea3331824317516580a2459416a519781e2047a8cac687091512d62338469004d12be25a865d095d464e1dc83b7004d155e2948556a32314b430783750d52159a8c7c1f903e6151a3ecc7090fb216ca8c6c6eb0b66200c40887d88f6f1e743de87468e0b1c143db43b3876a0ecc013518b8046055a8c4c52f0a62009a8c3c80b0f371fb43cd518589de17cc37a51838bb6108c1d580930791460633b86e4a2ff187c40288070fcd45f62ed91730c3e45ee3a588110fc91dde2f885d08ea714ac34285ef0a8d1c0e131862087ff14a43bb877b0e021c0c3a687cd0fbe091c2ab83ff0b651c1e3838752a2f315548bbc74f0f9f1fec3e75175842a09028b9c20b04c609023edc7db0b6545c62d987b522df1fb43ef516d842a09ec178516b89da1a1c37751698f62204440151678fda1d42169c2d300a245963b887118fc61c428b1c34506f10ae601a81f3034a071a157c2af0cae0ae2077c04503ea09340eb40ed81de03b433651618cbe19ac256515f806604fc038515d8abe0e6c8a6515b834a07128acc047068e0ec41bb5157872a0e5c1f451558c1e0ec42e8514d808a45328a9c04503ee01c28a8c0eb021d453e075813f021d45360ed802506f5452e1918b94a293011c1cd8070a28f425c30d9090a28b14b436e86a50cd90276018809c8e6f200439b514383e601140d281daa283093489fc04503ea07723c6c7ff0f1944f62218070a2771c2440186eaa2730bbc32584e8a26f1b6c2f786850de144d617082e300e144ce1d28070a2631fc43fd8778a25f1d0c3cc912da23616c41e5445790221dd2228c45100d2115a895c42107560f2288dc5e722354456293867b0bc24452894c27d056d449e2958544a24b0b6c159439f873e1b1a891c15305e11bce36d86f2a24314ac1b1854ca23f19e42f283130dc944764038776a237024c119511984f20ba288bc6db0de144560dc853c8fb7201c3ed51138ce2178c372511184f60bba887c6d702a60bb25aac09302ed166e10a820f16a916662cc806f0b35) (q (ReplayFast.packedGroup 6 0x70e01a81c2839700d40e541c7806a071a0e4c03503910d9601b836486031b7c180511f8daa447a2a4c52b0a911536295854c8def1b6c37b46f58db61bd2377c6db0ddd482602092088cc317a43305227844e088c79c5225864a0562911c4bb1f65488675f8246a43f0e0c218521d815e020c04285d0a4373edc0bf9074a43307442b890caa06712ec81952179e123eec0b38ffca42b172410f821d0cda484e235846d004d484684590f10a2243ca904c0d3080e4822202c405241f0d1c1bc5209810a02c28f9c041008a09728f8c67f23df162c36351e98bc206e411651e5808e12ba2a2c68109c21b2a1cfc67f073e15128ebc6a30d02132c3655181803e0ee48eb46d188ca1232332c6810cc91b3e367864f0da144ee2928bd789c62f5a78ec16102da3c7280ac13b02721b2a7b1c60907621062777cf751dde059c7b14f8da08a40540c48f889317005400b81568fa3182421a863488771824220863487ff18242ca843b0c5d014e01a80331316014c19183ff0606484c375c2db055d0ffe0298327131600dc33083ff0d06232413a88b9149e179419386770fa2083c37547758daa47ba375c6d510d21bac40188110eea0bbc0a88a268fa30c8c19389a087ff014c193898b006e19841ff8a4f0da615a419386770a4e179436a893d037247a21ffc053064e22e2029c98b006e19840198053002200d40308f8d07fe1a0c16d88c9055e09d432f81d706061b2480d85690daa1d442f2913b041e0ba43ba877b10221fb440187d123ca460447251e5a3ca255c51c91798a5245e28f2c6d5230145e6300869b242944ee2f286d5131223344a1898d0a4e19dc0e886010d36155489d87ca8ea3229443e8871110614a4300869b03a208548bc43ff93163e3490986d5006e1984029801100c248440eb901b23ca230449189031252149c2ee821504f60ba40e8869b0c021dec1ff87ed0ea2243a8f2c05300c200444c58f8d242648440eb901b0daa00dc330920f0bca479447289891472082c88c852903a21a6c300877b07fe1fb44eb87518ea21f443048241241215528f2c98b1f1a484c908920f0bca09dc33c86d523ca233410791f0a3cb262c7c692132422483c00885e50cf2014c03081d70daa47cc0dc901b006a47944c6520f9f1a483a90ac1d10aa9484e5b489030626220a902c033006e4812384c7090ee948467c69210a41f19e436a80370cc221c4441920f1141128632a84a10d95484647e86d5006e198433c894312ae2314907d1190bba47ba7c6cf8d0d0609f4464520da2ee09027c6c0370cc20184008805303ae406c7c651ff8a4e1efc3ad8539052e15a416286c8a0ef19dc2ee86e58daa1b927c6c325001e017c0298119001a017405780610022075c01a88f9127a293c4b688b914c20c4c0dc81d11f19406e29691fe9f1b426480d8f8d0662060c83b520b9e4a3f0a3b2c1130ff61d9416052098ad2097c318501da152407415e90988e8b1fb43a25207a1623fcc14790e4a40b136c2445203806200dc22383f2a403182421e841a8dcf1b543735119842a44628ffc5810d4229428fec25f048147ee7ec8f2b02ce41228fcc1b9216147de304843d0c6940fe2c086050c611e863f687a09e4b47d47928167207d47d60b0816d1e2d47ce10a827923e30ba48f7d13b0ee9127e24f866c919300cc01a88c8a3db0a1c33651eb8db20854174498b93160c9c53b5131852e1f163e287ed0ebd262e898806100a6262c2c0801103b223cc52d803512ce47960e8909ca39f1f0c3fd8742a263262c2c08a5b11e618042b480370cc229242938033006a473c49b868305b60abc15a896706060c6413a869b03a222cc4cd855504161b6489851cf806e198452481b9116545e62aa91319dd60ba2763c5c50c693afe8b3877a8c9b44c43264ea38c021a6c0e8917904891d2e408874a9c8f06e47504db38c1210f4317498b9316193c1fc91a514ed2a360dc909894a318142b2498b94ee1a7c30386c9066618c246cc6a309a21b1a369c60b04d618c2330c52b0cfe162c2a243f987f22a34369866091930b6c15a46d38c5a1b4a3d6c4cb09591b4e36e88b9006200d4369470f8fda1f12369cebf1d4e0894723466187f200c401b86dd0b960fb44e18031006e1982332c4db0919198676f8ed70782391a328c7f30e1e0142218c431239e01421fccea30ca219645288a8d0b2e17044648635131636cc1fc88d90b0215a429986d30cca19842e686170d5a3b7c74c80c90f5a1b14138807109ae04ec0a08e5f0056479476d838323d609ac0e58ec7227e06c28f5c6770bba149c15a82b303660c0c8f4c5390dca479e3e187fb1011479672f802b01920dec01283451dae0e241358ec79cda00ec763812f03b23ad415e81e505a51eb676f86510cb2236474c80c90d5a3b8c1c781310a2210c43d287f30f5a13128edc13900e13a8e1fa8a8d11920fe42e0863514a219643288271238a44d436584d709ca3a8a46ccca911b21b2a393c7ff0e4d2f5e272807091b3050c5eb43f98b82172c0208047082e236436291db23ca3b7c76d83f91ca947963318043008e196425989cb1dc6126c76d51db808639b246cc0430dba25c473688d9057a3b1a46cc0451d6923265468a5123b6196432888c90d9618b489a8ee31d7e198c32c85cd0b82010c0208045008e39b472a8eb504ba) (ReplayFast.packedGroup 6 0x19b298ec1a9038d4c6e153810ea63307cc0eb53178a82168a98ac4a502354c4e36282e4a62301ec04f530f80f20334058517fa2fe1b8a8d7c037235d4c361c78511019210c2733c03d0076399a985c68f096a12327eed1e70a6d1e16015802f005a3f722bcc70d0f0a15e2909d21309614c2632f866b09614c1e10a824290230e54408530581aa028a981c13702393e3e0dc8f8ea603033c05a52ff8c1e174297ec07b02ad4bee06680a285331d7414c47238ce21b9a38dc71b0e454be61d683caa5ef178c37452f584ee0b02979cd2d08423482978c1b3069a1532977c68f0cd94bb630786a906ea158a975c3a70b454ba60dc867b0a714b9e18487dca5cb1a2488b52e38d261fc2970c689063e445a96fc2150fc14b760dc8296a5b71a7c26d86c685f30be433651b983a246e296cd1930ba14b5e05483ab048e4b5638385b2a3eb132c34084650d46475c258866d05c647d2966c4d125994a4e3079292a5a71a3489352d18bca1b8a967c0a90fd54b363518682a4f319e493c52cb8d3e1a0e34182db0d954b2609a8118a58f0c4c90852c58d3607448bc87678ece0afa751c6031d454b0e2b48564a5830c5433c86e6a57f02a43018242a57b09ec8dc52bb868a1232892c68322494ae613d82eaa56f04ec08e52b581aa0fb2959c1f703b94ac6033806b033d4abe232848aa55b019422d52ab829a0baa954c27d05654a9e17b8158a54b04dc08c52a3841e0bb2950c6150ba14a7e13e866ca53b177433b86e2a537087c25a529980fa027294bc14300e14a563998176a5270dd4209523b8afa48ea948c6a5251f183437c528d85b61b22945c01d050d33a6350852d06ea11948eb84cb19d14a260a78b54a50f06a40e152858dca3b64175528381523e8a924c4ef24914a062328486a4ff07e40eb527da45a0d94246813f24f703b4150810e99d319b425980f324cd336e67a927b19d2336a93dc50519e933a62818ce9245e343a93cc3150dc949de2f786850ddd1fd63de87f4a11f423c24d9018873f16441cf435f8be20d7c893524f8bde493a93ac081015d49ce33e921d074e1b2a938c68109be1b2a937c7010fed49b692f86c6a4d713ac28d526981e2499e09c8118a4cb10fc2915263a302008c1bc5261833a44d292fc2050b39497609f810ea4b706e44035259810202da91dc5f12475495e2958363091a4956076810e8eb3425c84986af2109099e386875904cd494e2758524a4a31794372524f8d0a449a8bec6a300d6135c367917d0d954936275836308ca131c3458486a34310cc1d885f109d64682925c5f1234149262f986eea48f0204058524588660ec420952438d3e1be2920c27905e12d560ca8b54a47f178c371523d8be21a2c91dc363224d48e618d9136a46f17bc8b552359db20bb2919c0d3016948c62f99116a45f1844402522d8be613c4377522b81ba067a90fc1fb0395487633e86c8a3ff080c2ce51f581e604628eac379004604628dbc0f1023109a6386875904d1460625784ad08da04628bec67f0b3945ce25d86b0a273085417851238d3e446630886f8a223034405a4ea384161f5a20ac5c3082920461a2837a900f19ec8ff4801807e487a3ffc04124391fee00a91808ff311348ea47f3875a44e23f6c26322f90e7e295839e8fd714a475147e38d3246da3f0c6d92245128632e84a08fbf05bc8fa47dd8db24462248c6d909211f562fe917285db1b6417645378a4e14da080c02b0201154e2948552837b00b40de41bb805a06ea1a8c02f06a10d3e017834e86a700bc1a940998052026204ac0290129025e0148096822b00ec08a4105805604120e9c03d03a5041e015810686ab00bc1aa41038056040a3e5c6d922210db601f836c86d700fc1b5436f807e0dba2aac5290aa91d0640387408f2f201c3cb47c1900e1f023dec8110f951bf63f186fc8e371f8c38d47918fc61f523c3c7e30f211e0e3f987868e431fcc39047698f061da23b0c7830ec11d263c187488f3b1ef43ce47338f7a1cca3ebc7ed0fbd1f0e3f687ea8f771fec3fc475d8ff61d723c5c7fb0f851e063c0878a8f4f1e043d347938f021e4a3c2c7bb0fad1d663dd87588df7200437d473d90021e1238ac7ff0e7916ce3f085b28e271f742d940518e2a0142386c71300a11c2e38680508dff1c2c028400b8dfe002a37ec6fd00151bee37d800a85d31b6417442f18db20bc2175c6d905d50bbe36c82ee8dc71b5437146e98daa1ba2889c6d5222513a636b84e88a73149c29c453b8a4e14ea29ec5270a79483e023920e880b011c20251df8086477a464c683119129462968a509ec710d47b147d18bda1f42901c5ed24050fe636d83f88de31b6c37851a58dba4692402c6dd1009463e295918ea2c7011c8b151978086465a8c2c6db2309456e0f9915aa29f00cc8a7515d83f245728a8c03322a148a603d809c83af01140eb41d9808a07620edc04503b5077e02281de86f7011c1bd4379808e0de21bbc04706ed0df6023837c8df31b7437c41dd808a07720e2c0350389028601880a0836314c40d8434b8a5e0d2a087c033021d02ce02080b2816f010405b45678a5a159a08dc0430235047e021811e823b010c08e40b5808202d2057c041015d02c602080b0813f00c404f40a38062028a08cc0430231151e29585468a9714ac2a545658a5a15922b1c52d0ac5))) (q (q (ReplayFast.packedGroup 6 0x4c5e1d09316a78f00f49e2c70d27871dcc16851e38206478c25f53c188ca132c340848ca267037c89947df8fbe3bdc0b28efca77f14e43e087cc9d3f396474f8ec10522396a748c61b1d214ef606693bb80f202ba721cec102e2390a3b8d1ad0d5e1dc416a4e59a77639741458e58a7770a341478ea0a773034c03c83df013d4ede385871f020d4ed63299116a75f18b492f53ad8fae1dec177531585d605d48c4c7330ef945362b88573165932b6653856d1959012609a80488ac314ac29885608eb7115c3ad4e578036027a729ce771ce20a3c72b4b378036043a539c65b0cce12c2522c2ef126716c427448178a5614c40ff81c68f2320a441580708f0f208c41280708e2b3b8476e85111d2d1c461ce8364895700cc25546bd965e2cdc2b58b328aef14ac296805b00b216722b0c1fd038d131633d8535052d12ae075807b23111216295852d06e701b4035859c85730e94316813981be1162001c03b00063dca026c711097d012e3c387ae80073954729803f007a3eb47cc81390abe158424280030d8e1b2425286bc8007394c72a803d1f3200fc7d681390ac212149a4800306e63eca001c2b90a66000c01e8f990e2a3e8c7298e55007e3eb409c8561090a4d242af8fb70a9e013402586af0aee1e443d78817098a046a15cc003007a3e6438a8fa31ca6395401f8fad0272158424293490abe3edc15c8f9509563ecc3578933275a2496147810f1ecd06b60d68286895700f47cc8e531caa00fc7d681390ac212149a48372890b00fc7d6803d1f3204e42af8fb70ac2000c72a8e530cae1a04345871505723e8c7ca84851f664c842408fa9124a3d9a09cc03d1f3200fc7d68e551ca604e40ed8021035a12ac254914d023512ae01f8fad007a3e6409c81db00420dcc7d991431f2a000c340868b0e2a3e8c2428fb70736167a242c68b0d0229143578fa9126612141478f6686e704ec98a4139807a3e648a18f95007e3eb4037806b02723ecc252837b0046046a09cc03d1f3207dc7d181f91f6e01ac00184b90d5e1b3c499828f1ece0126074810e800700fc7d68e531caa000c34784ab2692046401e8f991ca6395401f8fad0d1e000c25481ad094a01ac53981da800700f47cc803f1f5a000c1b98139027645347d18fb30abe1abc7db40038512000c0248373021a13147b387ab0e3e04121b9c3730d1e00f47cc803f1f5a395472993ae898b0124026813702763e2c7d9850d0989205e01f8fad0092013424984a509823eca1b9c373007e3eb41cc839500da1a3c246846508d2046a1b9c06d0d1e00fc7d68e551ca603a41b98fa30542205a1b9c03f1f5a0e64037806d00d21a3c1b94a458d5e14d45224925851e14d449253af8236008c9a4856106f50dce01e8f99007e3eb472a8e5306e6076c01081ad102f12a408d43739f6600f47cc803f1f5a010c72a8e530abe15849d78fb726921abc08d881706e601c2254c4a9095619b2539c03f1f5a394c72a84ab26923ecc01e8f990abe4ebc9488fb714e61abc9338fa2a29b01b4035914ca76707dc0ed53b181d204d408d53af8abe158436353ad826a04e47b3828f1f454eae0d281c2a45b1a1c916527f8ace49fc2b153a98a9a07fc89353a7a0963cc40b38fdaa6af19cc9ab52b581ba4ad29d2c5ed089603541f753a3819e49d29d0c62b0c4e17429cfc7bd0dc94e7631b833d0d9d4e6e89a80710b2e1b3a9ccc119095d4e5e29686a925dd0f9624683e509154b962f5831d863a4b92977c46525dd18e68e286378c7216d431b400b8f02002a9cac5ed088e18ba3f1c5290fc54e4e33e86f0a2d345a427453918dc649be93786b0a71f0dd49769387096e159c8ef81f9271b00840eb538b827204723dec7bd10054e2640587c30c394e1e1ba86a909594e162b986b0a7071a1c88b538189e21bd29bfc325155d45562969154a6fb0d3429b53558d0248b2890c68b22411d569aa8538812b030c13280950e2e1d529bdc57b0c0a18ba9bcc60710094dde3ec873ea6eb1e743e3537383fe072a9b8c48709121974234936fa4ba1b2a9b6c65d08ce1b1c9b5c3a106c94da618f86f2a6cf083c17453658be64b8253dc20f14f54d8e1b18660a6c31a1c379529b8cd64cfc94d8300a6bf197c158535d8bae1ba29adc5730a724d54359535988ca139a9abc5730a6d2fc6338867917e14d563e087f68fdf1d243f753538bae1b8a9a8c67906121b929a7c363091d4d368bc81d10fa61da416140f581ea477a97fc59700a601c2909c45108b6034c20e40f581e603d435f515981ba14640cf46bf8d7e1ae433641178042006c08b921283770a3c0dd46c386f60ddc8ac92fe8d7b04e436186bd2697046c9a4c0f501e619b29a3c079019a02729a2c02125494d0e072810487e716d42e183ec87d70fcc2dd83eaa6830f9c1ea85d0a67f0a0c10e83008203040416887258ee61c9238ac13903ee0b920e9c71503a608dc057533d8a7e0f641b2533b8aba128c1bd5339804200740ae53378e7a0d5429981caa66b039c0b08102a63f0e842f6931e8d1b17a42cf441b8d1a153220ac41508354cce2d0933180d6139a997c06509cd4cb606c8458a657193c32e848aa65316d42e183eea64f01bc0338458a64b1b142d0532381e2477a8bfc5d722fd1bde34486f687c30f441f085d0a64311c423e866ca63f14fc1b240f781ee) (ReplayFast.packedGroup 6 0xa8c3364e0b806a00cc15b4e079c0e15b470554c786ea1aa4307927ea98b37b42828db0a9873e9c0c3908aa347182c8d154c1873612ba235c4b1095e11ac1bc54bfa12a3fe40b68f5ca97b3e9c0c7902ca97702a47d354758bda10d4a3a54b9886a52de1d883eca96b05cc78745638c1a158aa59c6850bde1532a58c037006a1532a57c6a7095917fe29485ff075e1f5a971c52925c552b63b0880ea957107c1e45089a1120bbaa54c153029a2c82a53c5f107d90d4629a8350a94b19fca2c54a397b215ac5ed4039807a00e412254a18c061f5aa4fc045008e159aa38c5f928e152761d683c8a93707443ea5499834a07622aac5f90ae21a4c2aa54978ae21a4c35954958be21522a49c179053a1d743974e5780ca395a8f6c023004a47b2a48c7cf22f1523e8de87e2a91b14a42ff87d686b300941ac9458a91713a42d882eca913058c3ef4a458f62115c52246158c2a104aa43c7ef0c415216036806b0b45520e2ea85730c39520639987468b5b1de427485ad0fe151fe30686a50ac951f63088e30a8f73afc95f54798db21ecc3dc87f10efe16bc17853078fca1d2c9834e31876238c2a3bc14d02a62c7aa39c01f28e551d61d883eea8e7008c0af50898c921f5a118c0930bce08c2809cff11e9e05b4844500d8bce1f5a7c3d013031e3e1a7c2c17321113db60c281871ed93dae7b5900d031e3e127b5c185030e3daa3fac1d10fe951c62b8861e9c6310cc20c4e278ae21faa70ece311c3a15b47134e2b8ae638aa9adc5d526b551be1d684e8a8db4f4404f546b81ae028aa34c5b50b860fa28c5c5fd0c3d416e7d29089030640aa7f5c01f23151e9e02887a7085d3d367f5905b02ce3d328b8d17109d1519e06c9228a8cb15ac71754638ae2386aa30cdbf1bfe14046ee545f81264ddaa2ed3a90b42449a3fac6930bf215c42aa87f50d65516e2ed8230a8b315349d481c2a8af0eb42d987d70efe1ed43f9545580f602829afc64f26bd514e2b4861ea8a3020c180544f82fe3e9a95cd38b023a04d4159464d84f6054c22f864d2571513612f8636a897177433b8538a27b112489e54498dca3b648dd52d5875e4b5495f5433a8824cfa906c1d1241a50ca9d6c6d92759511e2ef85270372082c18887d90e7e446a3b3c1d10ece51162b69178a8870e6c1bb5441803a00840ab543f8c9e4692a1ec6d9075a1f5c2fb86f8a6ef098c105937704613cc604983111e614efe2ea856b277e50caa1dc3130416098c88f9439a3d250de3a4880ea3a711348e954358d3607443b39432a6a34d4476c92e6a86715ac8bc543184f20c1c955536784f20c149b3541f85961a5c35952d78c064b5a9b6c203283d4bfe2ca92fe99d31a0467452578d16495a238c47126d904060958100a61b04c498652158dbe485208bc05f022d4b2607492c8a6670e9c999534d8d364d328bec06d22f91fb62fe87ec9497010c5255159827a4562a17c127268506ee0f581baa64b081499253ed83fe4fb299ec3a5267910261cd840887b30e741ec53db828a4f6a985c10b26154c5e0ff9316a627081498953cf87424f3a9f5c1f927d54d5e2ea93568fc717fc3f1533b874e4cea9bdc5e926f550b60fd81c4a47719fc91d516d8db245b254ed37f15394b4e06692d2800700e400153818be64e02202c39708090fe62dc83f8a2c70e548b1515b806a456aa09c2812825478e09691e2a8571a7c8d2435f8b1a0d7a0adc20102b550a60fd81c2a84f0e9431694258406168aa11c0d901455086345854aa83f47142d053ed87424fb2969c079261e079e30a80ae8097125c28581e7009612fa0f3c49707ee0daa0dec1c325a607120d1c1e70a6a068c0de45478cfe151aa0ec5bb0831506e06b9228a83303641ef9310a267080c89940878112021c2e8541781be080c3168272a82b037422d44098ab610241bc53f181b24fc2a09c27f004d0f661ec854306c9504601281c4a633069498c540f8c120ec4a06c5ed0ba1502e2f183ad0785292e09b8a4a8ec709ec161876305d14a7e36f929e8497092c06887fea81319f492454078caa197436544a1895e1a8c25084ac9b47501c6d185051b95501e28385031b51184e36e86130df2196c2e854058bd645aa997c069265d090e2fe8242a3871bcc37a867d0d12470aa01c5810d9d50061868adca7ff202c387853ca48f033c92353f9884a4fe29fec30705d54fee06a9228a7f302a47d851ad8bda080c31691af07d1130e04e83ea81f346b43d784c281ef03e407b53f78b3244862f89120a7eb0e6403853d9819e4f629f9c39708160dda9f8c3db013d4c2e00d8017001e008498553ef828a4f2a9f6c5410b3d4c4e0a39312a7d7157c0ed53e987360dea9f3c0d5013d025e06283c1012d4f9603a8096a7c7081403847738ee61caa9f0c58b0bd218c239ac38d0e15066639a8198a7bf07fc8a453dd81d2046a9edc3a30a32139a9ecc00f002e01c29ebc1a9050d0aae006801500e10a7e155829f0cd91c963928106a7ab043c34080eca7a708142cf533582524cd29e8c07d00fe17429e7c54106c94eae0f993aaa79b13b49b053cb806203540384407880e10342e853c987020d0c1b5873d869e1cf43c753bb882a0ec420993290c2a4eea208c6710dc90f462f48db284a7103c20885d08497092c12985d0846b03641e8807f013d08ae11585a70469)) (q (ReplayFast.packedGroup 6 0x38564f089df004d384e0498d9a9c1b011c9fa4dfb89f238026f4c30b01264a546e74dd984f24ff26e7c30b254536ee18f93cc8b570c6c9e642459bf638cc1228dbb245e140c6ec42458a0a37ea11fc2450b5608fa120c601048136be2f283170dc9363640187b128dd352e2ec85fd04c6521c1184cffa9c20bba593cb271bd11d8e0898762979f1a6ca794b27964e38520d6c52d0d520dd430795130cda159c9a481ac964f2c9c70995991a96567c3828bcf0be636346d78cff1b9d36be282922f1b5d33fe22f95a6993f085495f8ebf221d2f3e5e795a9164e384cacc8d4b041e4b8464f8279060a38342828daf19fe1de41744cffab32352c36c922f1b9e117c3f8869d19fd383629492911c1956a6acf87052b32352c31e95a92b4e3632ad4cb27245a384a593cbcf164e33fcacc8d4b02a21794186820f2b4a1f2aad3d515164d56963bf880f0dd10f3610a82ec878b0f342d283c4ab4714b4295859ea95752ac8d355a18bc65272acfcb272b3e1df4acc8d4b179e083c18582e8ab3f56646a5827b19fd56762eb86e4868f159c2b2834728850906a9981d11d7e0902acdc1ff038956661928e14ab2f178c93c55958d1e00d401982b49c2f476470b559399be141467c559189fe337a8d4c607235151e613d9478a2e71a548b9527f8c0a49faac7c39b06f13a8e2938ea2ab1b0534177558b8bba3f7494e55898646313aac3c31906010fa62e783e8ab0b459c8ba53d1a7a20272ac1c4ff1b5156063048412a19f024c7ae4ea38bc23a8a5bfc30b16fd4316191937e9f4b433c7d2823d218955fe10587daa9430854a50557d8f361cc29c7c60f271d55ee31485d0aaf31a4c2eb857127211ef62eb85550f7a1b8aabbc125278938862b8856b1c4155d626d95738d021b2a1cfc67f073d55c613b875d05390e7e303869f073d4f8e3088412a383104c6abc39906f50e7e2f4858b27c247c41cf862f23821b226a0c2271eb934ae6958d569a670e949f14d2b9a6634ac2828d409a6748bc69985031a8147be34586a3099647baab7c43d0a4555b638086e887e711dc1f9556b88ca132c2585569823a04643519348aacf19f43775565875a179c04983c907124be2ab1c13d22a144be04985e7225d55861d8843507d1557e0509455043e0c02aaec01b2ab701940875559862244c2025c385009553e688f8313037253e440452a184324a82a25d44b23ce4a72aabc151293a143c0bb47b38bda1eca233c48908ce0d92aaac3ad0fad53963a993ab0ac953562f094d4a9a714aca7251a38cd2534a1c6c6df23450d461c683509f0b05b47c243598be20d6208bc057022d52e62f694b8a5d317849745325874e4c9296dc68125b5554e2f592e0a4fb197c93e53c7805a4f1aaa2c2d72a89554603385a2a263178497481b92261553e2f68630aa9b15b470f47758eea4aaaaa5c30706162dbaa79c27b29e654caaa4c21528f64b9aaa3c32f0c6929ee10a8a7a8ac71a942b147b3888e18d22d7c7b30f721fc43bf85af05dd55160ff82aea9f71794a7d5543860a2f8aa9ec06d2a7929f61848a7ca6d307ec19f4ca78ae215b465346f78be61bda344c68926d10bc613d817d05e155062f794b08a9315ec2a45189829a4aac8c48b54aa7f1c2488d5479861e51e237bc31f0ded54f60328454aa7713fc57c4b038a0a2c0a955c27b255554e62fd84250c3954de2f792e0a2c315cc59844b78dba1a9c33684b722c204eca9ad349023154ce13d91eaa90717ec2129482aa271aa4a89537d868a0d92319c63307d215a49be52d98c124b62a93c68f090e122c1ae9526a7fb05449fe55318916123c26c8364aa5f170c1f8552d8ce609ec16581b926ce0c14a7c8778a83f19d4a0f52f1a5e2446aa95c34d0972121a9c2c673270954a621e8520aa4f043403855258ce6177c29c5523898e146aa90d52116d60c1c5485521860a0c2c55f551f8d0e1bc2a8ec4b10d52458aa8dc465098e12bc258864f0d5254668b1848caa2f11942639386aa2b0544a37551386ea12daa78c60929e154467f98fd902ca05c47e593111e094a5694a877caa1f019c03282e4aa1b0c2c556550b82d63caaa84c0ef067d541e2238636aa0b1aa425855038622082c1318230a5eb0b2c97a545b842a0c2c049826305d21c24a2d47ed8ae207443f65501842a53f2a3cc14d25094a0e1058263045d24ce16592828b5b09ec36b815328f216b449954ff81e6047aa7ec77505d153ee18694c8a9b31814a6c54f98eba0a5aa7bc5b526520fc41ce8458a5af14a496b54f580ca09caa5dc31329750a6614c8808a9e707443bc91c9057d53c621a91a8a9df4d2408f54ed8ae253ae8b68eeb9dd645e2a6cc5e929b14b5e0e892d6926724cc17854e99db20ba2806c3ab201907760fc81dca8f309ec0a99478a9cf15c42a950898616083c2ed9088a9cb14b42cc8ee8a3d3175413192e9239f473c8f453e780f64f9aa71c1b925d21f163e2829c8eb709e410781b905de1d6c14e544d883e51327edc1b906223f6a8d3c26b234d53868c48178a9bf098c30f46f58bd61bd2a6ec2ef29b7115c3df54d98af618c2a6bc60307561f62a50c3af2941449e2f49126a9ab15b49745235a46a1b9a702c5731c09534e329852b22b60ac2a68d0f321ee1abc87254cf81263d1aa66d42328d618d2a65c6a70cd9532610794488547) (ReplayFast.packedGroup 6 0x38e07481c71cd22fcc638856f1d6e038c0638e8d026e04640788e631cf5038e1b48ec101d22fcc0e38e690ade3adc0f78cb50a5632ac2ee867718e2038c3ab94c904c9038e1b48ec117e615bc75b81ef25923974095893f127614ac3b787210aa2194416a8ed106fe1ab4ad1810500d6038c08c456f8a5632ac1b4833704d656bc5398cb08aa324ec655856f0ca1071e07483691d8219a4295852d0a62194c01d82bd024a3aa40ed81df04b245048a181e103f2393c75b82b11da202f449d8cab2b7615bc13340e986d214b42988289038e3aa40ed81df04b2450c0358e4f1d3e03a4734818922a239ea074c0e90231071e1b48ec105960a242958531057a39a42a8811900d604d40e38e588aa30a241b48ec10cb614ac298865301d203c472c8e7b102e071c768806f0aa23b2cae086cd1c02054c6af4e4d9c9a12ac2bb8e610646396a731c153193139866278bf3062a2aba72dce751ac2550c65a4e4d8956194c2db8e4d1cb60c3c185911717c5396e298852b0ca60da433482b1038a01ac033806f2b363a5472d8b59062e313c6dd93812aa630fc0cf845b189206547484e5b8ca616dc1918b95222e572a726ce4d15ce0c8c5574e4d9c9a194c2db9117168139361868a969c8f2b9c0a98b208e2b39cc73082bd1ced199629685771c5e12ac62283690cd2194c3328ec10e2a0acc8d18e43a59246ba70dc2bd1cd11c562968bdb0a56386c29881c91c8e32ba332c52d06463a6c69545778b6e4ed2255c52d0a6208dc0ef8eb3095615dc295852d0a62074470d866505ee0c641988caf166a07245ed81b91d3a3a1c738823d02c639349a38e408ccb14b411b83690b9219a42db8653222e0cfc1808e2f27462cd43328eb7047a393a332c52d1c8512ae2bb823706d2196c2e486690b6e14b432987150cca07441978337222e0c047178b3509560af47318e890d964c8c7348e43862e2f6a255cec11d1605bc72184ab1cb5398e2968b350cd2172418083690ca60af41658caf25524b242558e691cc605c471c47158a5a14c438a45779d6214b4298823703be15dc75951af9cd20af47544eb185ce3a8611b832a9d370c3c59a471583be3aca2bbcd2b03a230722b0d5cb152d0da61b48ee90e2a0da42df852b0b6e14b42bb8ea1066618c45318e291a1e0b6c0e885611cca3a6a750c3330aee194c2db832d222e0da42df852b0a6218c453191af18920b8416d8323038e32c46ad83091cca3a822bbc32d0c2e518c16d8eb11d5a0c8c32985b7222e47742bb4eb1a8c60b6cadd86530b6e0cb488b857706663ac28eece751da53ac6a518eb106263ada8d7c5771c693ac613194a29d5b14ac2968c45189215ac6214e899c5a344c0e88c4c94e715ac7684a63a8c614ac29682452a9a38a247dc5dd0cee4ffc94e47158a5a14c49d9466592e2298c0e888fa8aef14ac2969464890b492405143698a5a1214ae786c50a560da492f83a50e2a0cec2914485ab9e0b6c40b83690aee56e41028485235e1c542db8653222e19945398ed29ccb387cada8cb094e714ac744466585b6199c2e48669060245443324369ab9e1b142db865314e64ebc1b482e304e24774ae843698cb616fc2e386670a5a010c020804714c6105c25989f106d2282a539d5cf0e2a1b142968531040a076c2db91f72b1e56ccaea852d008625c453188fb14e607445058eb11cca126c75655d5ab9e14ac29785950e2a16fc3d983650b6e18d422782050cce457c33255b38e2a16fc2db95cf0c6a113c2e4865323e60b8c19695d08e2b14ac38a8e092b66573c2b482db0646328cae9cd4f29b62f4a9d7c52b0a5a4eba38ac7152b654ebe1d293ae8e2b573c362852d0a6208140ed85bf0b9214ac2db865305c60ccc196833523e6097488b871501a60e9497f925eaba3445c97f55b3ab9e0b6c40b95b32b9e0b6c40b852d0a6208140ed852b2ba63acc75281d12ba2310aae9c52b1a12573c16d881718be3a940dc8b80ab6714ac2968e1b195e56cc5ed4e899d123a92ae8cbf303722d62ae7c52d0a56166410295a90b7e16dc1998634ab9b572c5f18a97061e2e52ae5d5cb1ac20c5c57355cb861a0c2c5a04e5382b2394aae4c7490465536e97494db26cd571e06b95bd855602728eec5bf0b6e0ce431a4e899cea56f465a4e75a3ba0c4c1868c709c7f38fc74482251d0d38f67388e75044a38f2ae2c34d0919570e2df85b70c615706296852f094a0deaadfc3131c8d5196a328e24ab7b38940dc8be2ab7714ac2968cab0ad632baadcc52b0a5a56de03480670b39563e296852f2b1d518e2969462a94714ac29694a2a8c7518c2b9856b1c59518e295852d28c6388a74ac52b0a6250b2748ce951d223a22adac1b917bd56ce0dc8ea4ab6315b4a6955af8a5a14ac2cc865b0ca60cfcad6c6cb074e47faad5c3a308b147a610591e8ab530e94ad155a7967e2cc42b68b34ab3f16f42e28630a38f0e8c8e347418e821d32accd0950a1e4412a0ec5b5283955fe4318311126d55e618983170f210a6614c86e4a95b132c36354878bc619c42b89389247d51be2ca859700e14ff62198414a7eb3ec487fc40121fd4f7e3389578a36718240238041076246ca960c60d0d4a527a90dd21b212d4a8e1cc83a308254a5618a959c9e970c5496094ad05393cfe2f2957e9d7f00d49ef4e339e7e3d2c0fbc1f703ad)))) (q (q (ReplayFast.packedGroup 6 0x29dc72e8033006a3fec85c935310121eec0d181c68c470c9c39d8a6900c2393403187f30132168c5388e5d0c460a24538805f00c225b417282cb21d5188e0308e4d00c61cec3f980990b4639841938a71149e19cc53485d9077a397402e8031127a071c3fe870f0f8654946dd8a3508b610a47aa88b9044a188a730c3271c9a398453847f38fe60c9c39d8a691c9a29c453b86711cba48fc40487bb038e398634b896c838f24f43478033006e1ac435984b9058a123433581c68fe70c9c39d8a691c9a29c453b86711cba48fc40487bb0fe5397602f805d006a00dc03080630ad215cca1091ca8fe70c9c7268a71283e25b239dc3270e761a3c343893d1cba29da39dc3271c9a00c401b873b138652e44f78a270fe613ac27b8a348fe7017c019803700c61224247920326b11cee19388b91c9a29c402f80610fe629dc4b69553127a0b94165873a8fe70c9c72c8a4f144e22e42f08e4d14e219cc19189a1061a15bc10788030f62115c3f988689cbb0c9c7268a711cb2293c33988b912da09dc16594f89cb300d401b868b1ca717a42a64e4f8a4e454a726c327006e00cc9e08a070a06289a71fc05f006600dc031864f1c7d391e327848c9c873f547938167208539060198031241538fe32e86a709ce123271ec18b1ed138e683c82912105388e335848e9c3700cc01b8daf8c9e19742474cab8cd612325f9c31102a21d6a59bc09302a23c7a539cefd1fa2058c7e14a63931202644cd49718bba1794450495192a2245c1658a1c8f03259c49b82cb14d91cee01880350132293c43481b90e73024c7974719a5d20c148e74351812621a20d1c28f0d6502663429540800b030c11281a30e761ce43c0871906a2001404c4395872a4df24b7c06700d62cdc04e493fa2324a441be481788e6120433647f995ae141456d47f7893a4f223b7c13d033d1d5e12780ae8e370d0c1b546cd81824cd438d86cc8333041c38f819884cb034413247158e161c5c366c16327c9199633d94e28ca70e3c21791d1097d194624d804c8b9308148af407780ee078c113823d0129171e28c85308aef196c2df86f901c515be18686e48aa319dcac5453781ba14c60a2819e8a5f03540cf452d8086011c259448582820e8c273442d81b20f7c0514369819e067a132c24f24e9076e2b6856b048903a62b486c881c714ac0718d0906d2196c329826501d21b242b481db085a0c7c18d8b8118be536c664442d81c609940748d15085a196c32983690d92165c365896d12e216fc2db86350ff2340c8eb854519de4bfc27d843b19c110b629580e31a1219dc2ee826501d2076c181865b0ca60da436486cb074e15a4356852d1a1625ac4b785bf0b8e14bc687859d03c21214298842d1a06134467793e90dca104c405948f19c110b675e8ec51d2e3b74063812f085a0b4a298c52d1a1617e42958d090bba15a420f938920ed1216071826501d20cc40edc65b0ca60da436486cb074e25c42958d090cd216dc2969117067e34540a281db090a16720edc5bf0b6e18d406e92fe81d3099429580e31a120da42df86690b6e194c0ed91171a2a03a431886352b5212160ff82b1170256fc62f41db8a5a038c685852b1a12344c2b694d30662038c68982650b7e16dc30b95c30c6a076cad481e103fe14c4181852b1a1219cc2968d0b0ada25ac4b783691d7a3b147528eb31d2e3b84063812f090a34542ee907710161c3c29b838b278e06e413444858a5612146844531860614b40718d0b0d2614ac68486730ada12e475286b10fee1c0483b8d15090b0c7c5c081b918bd0996071832f12da25c41b4865b0cd214ac2988653090a1b243658265040616541388071038a05041588e9f18bd121632985b7222e345429583690cd214c476980e904de2e040e283130562317a074c52d1a1614ac68495b11a25038e071832f01d1099632d852b0a5a194cad686c8838f565449e40e98b9216fc0e3855101c6071c1328323066217242df81c723e603a407183690cd2194c1909347056a4b242428e47029a2e5471f817d02c638e2132c26506d2196c2df852b0b6e14c4329959b0d9218c4a69455184ba076c1328ee889572b9c0a78d46890b121412c8714890b00cc298852f010203ac013426586d2196c2db86530ad21b4c3648a62838f12ac0748c4f0a56310c2ee867701c60c0c5ac8265038e2fca132c4ab16b203a4627852b188619dc5578daf10161c3c2df85b725d215a43188eac838f0c64a648c1c81d3038c18f80e906d23b12074c5b70ca61bbc071831b01c6071c13b82cb06060cbc19885310a5607241b4865b0b7e1724329832b04ca15a40ed825d268e03a48a58be1152e1b2c0a6847b1ca503a62958e3f01d23554573867b0bc206e4a71816d1c8103a629594db1662053407441db8a5a14c40fc81da84cb0da432d852b0b6e194c36486d31abe388c5f08a6329b5071e0718303095616fc2e4852d0a62194c6388b6f17e609ec107832f05d22b0c3be814d0e66071c046934702ee09740ca81db1946019c24241c798e22b0c0a68b6f0a6214ac0e480e982b238f2071c4ab0cca39342bb80e30cd2172418083691d8203a4165865b0a5a14c4329832303be31343658ea92646386a074c36901d20c8c5f940e98cd23b04296865305620acc8a18e4281c70da43348653038e39a407192c90565) (q (ReplayFast.packedGroup 6 0x7444c48f3d2132089441f4099806a47e203bc035000a068c02f800f0022018403b8931115e29b418981d705ca258472c8a430372046480e407780be018403b82e511fa21dc002893700be017403080632af201840d1801103ae017c00790e5218e0af408c902c80ef018402f807705ca003c00693790236055c04c815f05962544281894e82bf00340d1805d015e409c7cf818920b1026600280992afe22ca04cc3131cc101de45c800514ee0c4c0d188f900be0174008803500c2018c0eb896d05ca0b2c85490bf037207448e5854914c100164148033006a0014375805d105200149c981a300c209cc03b88c110ee3b04428400582be188c0028ea506a20264370803300c2018caa985a3115e39ec4268ed11ff5188e002882906a2217404c86db00be01740198013006a0184031815f0d1e554c1578e0b26ca168c334866b08b6213493e84e7245e210c3118ed1038e28f2311c0311ebe1fcc0b9883a82bf01dc1a88325120624c404c8923000a20a4343922d0de224243fe9520800b01dc4148099006600d401b806100c642c48768005055e248c29a90f72a3e168a002c829006e43b40188f51006a42c442e809903460174008806100c6057caa993650b46075c139845b21ee431c86890f1078200120afc05f00c20b9203bc82900be00d4030828900ee057c31190b1051e0b94872462380ee0a24756415f80ee0a24414805f006601847548ff280ef20a402e80330cfa445c2f98823112a0cd403b95111d4a207a03bc8290cfa445c2db83510d3e1b6c0088325001e0a24143866d0de617cc42e8823112a0cd4237800d02be0174031939308b601840d181d7015e09cc3118035052241f403b85112165208e14488290066208c7f9462380ba20a49c981a300c209cc356885d11c228c4311889a80ef00c401a8f35209a3e4c84d90a502e601da411c85d00be01740cf8351064a003c006882902be00c47928822912b3a7c74e4851905200c401a8229a1a23d1c11490a690530c7c414484d8346004403081d728fd210e42e8b2709fe279241fc2150481071e76881c6905f19ec96e482986060d4442e81a300ba00cc018800f001a00440308325107e19f434f8823065a0cbc19880af02aa1b240eb85691052230448e882f120520a602f800f023200340d1805d015e21743708033006200d44148a63130a220c0ca81b91dde485c0c49038905301840d1801103ae003402e80af10ba026402f80330062018c41488e5145e20be0ca814d1dde40f411e903a905309e436c83510346536c948875090470d4434f867d064a02640d1882310a220a441a881f04f217840dc880708ae54cc417483f86060d44192805f00ba00c4007800d00c2018c916815d107e1e444818877122e2cdc484483f801e0d44192800d02ba217471f922d107e210c1a886e103462334531897512fe220c1d686d7288e180c88c897690870d4404c803104f2212442689b3114228442f3809302a238ec421484d86a200c401a884d112a26a40dc8e72909b212413c803502a2213444481b920a1213629385df108521260d18215041e21c2421c15105de50f43bd483f86a22174426884909ea210c91784ff107d0d461a8922d13850d46469893d0132293c0188035117206e41a88f388ffb0ef442e809900ba018403186170ae61ff2469c8d314e2217404c8a4f00ba0184031955326ca168c22d8a69138615cc3f948d3944e217451a803700664f0427a8a0690bb39c4a02809910ba21440d188e500c2017c02e8063239600c451e922d136613b470d911904e622844eb845504c6024c2118f4290bb02640d1805f00ba0184031885d11de1e1ca0285a3137648b446949bb834650144758573006213b47ad809310e1217604c806100c63b4c5388a1d10ba17ac9bc89ff234a1a942cf8db30a02279242eced30a4e09142ea85fd143a1b5c42e922d279a26ec18183ad28be22ba769d4051da629a49e68dbb0ae60c0c49e91e911713b4e8b584ed1c3616d437c4ed18ae615b452a4ecb8dae515a762c5eb0c0e18c2516c30b037254fc9b349af84f6516a311c0990c2e01740188035006e018c1318623145a24740dc8f2d214248b422d89af0782428a311c0991ce2290c49881b90c4648b44dd4623806a00c43118f2c9d8324b413188769d7b098c4594eb782ce415a759c035006e52c42a585d328a53ac634791289d5b017c0308ea99d3e0b9474e4ea5806600c401a8fe104523c1274fc033006a0a2c1468fe09d3b00cc01a90ad05223fb274dc035006e525274bc56922fd3a5618985e30a4e06e474b9115223e202c3a28e950fad3a5e3c58809223d3a561df82329d2313ac9014e8d8ce219e449845498bd215225b4c033006a0c0c3758b689d1700cc01a868f063244a22a4c035006e15224fcc1a30022277c4fc94c714a928e601b8661203628e2744c2771c9d3a1e347928c9cf722cc04c88a09cef00d401b85f10a9939d62f595669c8300cc0188e411e4a3f440198031291139ce0498f389ce313b49024e69aada1f9a731c16302c23c12452c8ab20362292730c315103d3936524857314c91ff62d1845b0fe700c401b8f5f21f60f04883473b8372512a262c4c52229188e049885c838f15c451c41a3864e393439d862313863984538922d006a4484527867300c2018c2d18a6914e2) (ReplayFast.packedGroup 6 0x1445980051336017c0078119001a068c02e80af00ee26f401880b30662218c0aa8093029a3c3c0eccf0703063bb2059c0b3000a004c019800f001a00d4157833510c6055472040b3800a266c459830b10c501de0098033006a01dc1978333055d014e002805280ef0014009868f1cee01dc53285ed14ee181c03080632a9e014c1a84077800a068c4798ebd000a292430b806100c601dc2d18005034623cc2fe8a77002600440308e8b1336075c4b3821528fe483452d40778c2e068c02e806104e6001453b869f1492185c030806300ee4a3c2ce4077800a259c03081a30022075c4798a7728fe296c2b581d12175004e0ec800d00ba068c33480b300ee001402f803500c2018c11c82e50476004c4f489bd14da1e0405491211c9a168c7d040138476018402f867504720b941498325001a01740d186690166188c009897712662652009c0130bae08ec9a886228477018402f867504720b94311829304ee003c08c83250026003402e81a30cd202cc00288f311de2fc446685d705960c249428fa3031240a211cc623052609dc33a805f001e04641928013001a01740d18669016601dc00280630476116411c88f311aa238446686790bae10941849031250a06247d842398cd208ec311829304ee19d41928013000a08e44f484ff146508e633486230bae08e44bb84ff130908e633c8238847719d40ec8535240a13ac4d4823b0a02268a149c675064a004c31180050346259c46287fd1285004e03b8011001a003c33480131c2a141450c4239861254020ecc66903b201dc4ef82390852274c02e8063077a115433a80612522276c11d89e50b4215c43f9423b8c46001433489e90cea4a44447831313b614a433c86d50a6a2724192869912ee273c326894a847319a40ec888f0cd2068c0ec88d500ee277c2fe800513d2178c31186790daa017403183bd08aa00c401b806104160c4c13182731e86434c75c83bf231907660d1807703b223ac211805d00c619a41de84550cea004c948837921fe068c006805d0cd202cc7d841d983b2179c10583ab0cea188c03b80050472108c53286d5223e202ca46929114a908e602e80770346018413980630cd20ef422a800d0166188c01882930472089411d8ef08527179c105805d00ee068c03082730c060eac0318669077a11543118005006600d475d8fe321463ae414982910fb640343f3880b0c421b9453241d980ee001445581d9116508ee0d180330062004401a8eff1e663d0c147823d1c6508e603b805d00c619a41de8455001a068c059803501523e420ecc5d90c461b5433c86e30846176430183ab00ba018c03b8669077a115433a800d034602cc00880611016200c3d087c30c4218742b4823b080639441b394d70ac608e40ec8f968477108c2ec81a30022018411d823d29ae075c75746758c4601dc534866913de19d440487bb000a29dc33c8033006e289c2808a07278225b453882cb0d2e3974359467580ee29a40028a770c4619e494a88688cd301dc3348a690c461bac33a8a351172001453b85d7034623e42fe911f2876202c52787c30c42187c21485691d36270a375c1a311f2098c45c4675800a19a453b81a311f2188c02f805d006200dc03080630cea270c21983b107da22e42f883130416447ca1c91ca8ceb01dc33481a300ba00c403082731172533c4344669834619a4311800511e619e439c46698cea1d9431180050cd2448c5364669a246175c3344675864a001433a922f1406140c51046758eca175c31186750346017c02e806100c6201c13b87870dd623323c3c5d7100e0b2c33a87f526a21e1c4c64807834623149a889428ffb175c9a8476580ee448c122800514ca068c47583f50c46257c13b82cb0d2e0c944c8830925ce53cc3bc876513f11e1e35291188e73068c192922f118a233446b88db0b5b1a7422f85ac8dd70c24942814d0f0d19a69a883251329188e31181a3118224f402e800d0022018488c80b3121e4a440ec8929015223f40e88f988c4701dc49681a3118224f4008806100c61a9434f81d9125224c42d0921911f914d634f911900c6004c948837900be003c268939882bf117c2744099a6ce06e422b880680ef14d400280530bda00dc330809900ee068c02f805d0022018403181d720360c8419288f914ee22e48e589c302be298229ac09900be018429a82e5064a396402f805d006200d4030806314e225b445c88692396188c16581b90e72270a311ca27006200dc74894b9146a13dc4f74549834623e42b4856d28fe23a229ac077000a0c821a8d2910b3d026643b893d0132001449b8e8d11fa068c4608077060617941058351064a240a1a8c005289224da04cc93d11fa001449b80370cc20c9449189030cee53ec43b4077800a00dc03b8661013224f449b887712460c9433b88fd29f6240a04cc00501320d4453b88b3064a0c144cd435196d20c4c44183251171026600280530bda00dc33081a3002201840eb901b0132259c462887d12ae251c4ad815f8daa082c3008e94813301840d1801103ae406c01b8661006a001404c88f31166292452d81d11519026613b8061034600440eb901b006e198401a86170daa026445c8871114a228419281d10ea2426429a90c2813301840d1801103ae00dc330805f00ba00c401a80630132472c51c88e5064a))) (q (q (ReplayFast.packedGroup 6 0xb401786770a791fbe18b88a284131fbc4da820914251fbe30b87ef11d234aa3f7c8a311e6202c3f788e12b391fbe1d885d70aee19dc51b85f1100e228c47388eb0fde23ba479c3b10aee1f0c4798677146e17c4475880711cd23ce3a2870f0762175c0178577005a14f451b85f1100e239c45188ef805200b494148eb8bfa175c91e856929be228a104c61711d234ac2eb8029005a00bc1d683cb0f2a1e7c3cd87b10e92202c374923f060618f433c84e9124e052c13e83011146082410c822f04c6239a474c8e9061e214a474ca530bae00a401688a3041e0036006823291cb0eb437491870795238618b885291b70a340804005800a471a46bc00528dd23560028e0c873f00141cf4639800a18e2469c0052a4d233600292d89193001489e48c5800a474a460c005149522e60029412916700149b648af800a44ca455c00527352296002929a91430014930489b800a485244ac0052275223e0028bd6911300148e24883800a464a1d9c005076512d600284b490fb00148a44027800a009a038c00500e11946093865090ef3d1486c83c121a921a660f8505184119863478331066a21a40758157066a0cdc198866090e32e145da830f1509218eacd86ce8cc30074438866110c61b3a330c47f22b21984acd863690e30ac413e815890d34494157865f04fe1b24431c58b2b3521767a882252161214604483ba909b1b74a6546678cce1974331865529dd212600283a3237d1e062fe87808cd303ac3344367828a0d9a421c67b17e520ee1078a2c906b1b5479f482f8a12385a414c6d72941208e33c94f8903f19ecaac46658bc21992403c6df25411c6610787188feb04dc0cf456f8bca15ba1a3c5c3068d1ef633887bc8dd70c14375429381a60a4a38dc3810e351d5e06887568fe71a3c95447ad8d1e4a7a158c68f05610ade34782b685671a3c15946338bda18ca3d0c6d725a91e1e36c90888f03176c9bb47678b8653da3b2c5f924191d6e34d87668ea31a3c95c47398d524e3a38ac30b23111c0633d91308dd719ec3ad46b78ce64d6a238c65508e119d600283a7040632a2334c32302a91936635831115bd188e18b83131585158e18792348a970c3c95543cd829a0f322a4d03503123ed22a3c17f1ee114d60be903488a7119426580e8882f16d42dd8416883710cc922841525a64ca215ac68f056910461f883ef073a034c22c4403800a44d2058d209016a02c422c84530106182ca0643bf800a34ca1b3d19b09cd0d4601487148527102c058423b8416098c3ea8741046108e623286a30f59071e36f827d272d068e03480670b41056e002865d0d8e501c102929681d31a0424540b38d2a12ec9c2407783c60e3c09980cb0099018e3518681295901862ed820b04c608b202ec277059620ba029cff302da3d4201bc429084634a201ac67d0ad215ac36386a11a5500ce3be877f0e0a203c27485a50dd100c6002807102b6080c36440138bd2162c2a34011800a010c8ed400f8d1e0ccc15782b303f606a40e240058026001413a95950d1e0cb47054005800a00c433b85dd0346003c00888c5042a53f4008800f000a0c3443e4011801e0014019830d002100ce008800f04760012008c00f0062001483b880308ae00cc40487bb006a0b1403081a30022075c33b95330d2e1524359403380a6068c477953312c1003e0078005253a00c2007c013001e250c02989950d2e068c46689a1006a0b14030801103ae001401886770a4e1b543478033006e202c40491bd0f761fc4a22845d1a5651fc2b486b70972123201ac01300a6001401886770bba003c0d18033006a0abc181805d134223344a189950dca202c8de944500bf4a44695405d802600d401982af06060014018884900b9014e0298849006a004c01982db055e0c0c464827500a60014018805d8cee1774a7e405380c2068c008801303ae001401886770bba003c3478033006a268446689430d3e0b6c36482af0ad20c0c0298991203634ac9cf917880a7003c4d080310a660184031861725221672018c00f00261a3c0d1805d0062004401a803700c2014c4668989083639dc2a585e903ae250c4ba888304e62644131805f132a15f441a8d2b0126074479d405f801e068c02988cd006e004c4c48883006a106c2f4899104c617f4347854b0ad20014338917e80a708e40028013006a00dc059805f0836228418689572a661dec3bf87c3101e01dc5218053147a17f413180e880ef1044002405f84720014009868f00be228473b887d111201dc45781c704770c3c40f41c7aa663b648894077802621f413d8035006e1a3c2a58569001e001436a81a316d215f43a8405f816608e4002830d00be01dc2fe82631cd203a600988c90cbe0b6c34780e90c3d01de002830d0472071cad2953280bf001418682390346004403081d704761f9c02f81c72a661dfc40786e50ce201dc52141c792ae17a44af405f80261a3c02f805d00c2018c30b85fd04c6187c75985692396290ca3f81c68477001488e87012a661b9433889608473004c0d18035006e239420d85d310e22124002830d0346231413d94e9000a0c3437440b3800a004c01a80370ba6106c4b84077806a00dc009868f0a9615a420d85e9000a18fc33891eb048a1dec2be91bd12be45e452a400f9d16004a006c74510161ba2002c0131d16) (ReplayFast.packedGroup 6 0x5ee0878021038500b62f886df0ba2087c1ac8026801b082411582950606003418c802d064a29d2016c02d005623940bd85e5103a21d433c887b04ee3d2a0bdc02d005e00ac14d853d078e05ec48d8899109626b433c912f2ae225520bdc02d0056169433c817b0dca20243ae882d04ee0a720bdc029005605ec93c45a5902a24ac1cf893a878f0c941e38a668a7b00a4015889f109e2484515911f02f72034399817a853700a401586170b4a1ba44068733053616c429e884f02f706540bd45b18dd2202c3a2802d110e018419188d08a7b16942f8853d0ad248f22d2c02d1236226488f880b0e8a018419188de8a7b17e42bb802d0dd2202c40687450f861ccca9c861d0a7a207441e80610762201c9bf453d805200ac287817a801b003410443d1805200ac67f400d852a0c0c0068861133229d419387ef11e100360068881102614a4016802f11f6227c45b83270d3e0e7c43788a90bae1ba488c880b111a20a4449400d801a083c10588cb064e267a006c5e5005200b400643c7a6c6293214dc029005a00bc2f186e910161e6c3a283cb0b6208cc44c85a511510a561818029005a00ac18f831b26aa0a5473a956724ee174c3e288270536083c11987430e8e1e2c399879d02f205441e883c7134d0f46017891b222a28aa1e3c5a5078d0a6e4b98983131e0a6c4c342958cfa1b6c181802f0aee00b401586ed07a225f44b98833120222044c1912f0eba13d44bc86a308ca475c33682c504ea0a521e8c029005e00ac29e83d1122a241c43a81510bce05e4abe92f88a7b00a4016802f108e20e440e83ad0bce083c11987b707950f4613c8029005a00ac29e83d1112514f6014802d005e00ac29e872f225e05e40a889a68a7b083c13c8029005a00bc015878b0eba445414e829511d20b1450689a7141e475c88d89f30e8e1e7427d85a5078a273429e83c685370a6c9ba85a5805200bc396453d883e162c8cc453b8d4613448f844ef8d02136c235c69f0d950f460a888e929250f1e014802f136e285c2f392f88537175429d422b841213bc29e86f70456291c33f8a7522460c9c34f89e711e20a6c96586c70d9624d42b482c507a2259214dc4d10a0e2802117c0d704e508ae37b853d0456082411792db149a19fc14d88d914090a6e2eb896b078e136c367829b0ebe1e6c332850713d90f1e23588f703a222dc47787410fa908be11583c7149a448c11743c7878e16944f68505144916961e385690bae08242d288f70cca25aca4887988b4b16943ca8664853700b401582c505b624ec33c829a8b4b115c2d24665a342289433289c08b4b25ac191899f0a96219a235c27b0b490f1e2c8867f041215dc1e3867f0ad2175c26d83250d3e0c9c89192cb0d960b14398846b12920f4448647318056230c45f88cb0cf209dc184829888d7141c4a6891107a309dc96243c78d3e448c36e83d084570824294822b22464b6c117858b078d0f46268846b202a55a21e3d12313ba141450b422f93aa1414507422b8daa00a4016802f149a206c533858b0bd20f44369822b116e27b447b89c10bca082c1d594d70e7e1e54117944d078d139633f84d10d461b1c36585910b260b8c27280470e6221f2272c6a309a24602115c67f0b16541c1af888909ca08aa398c8a124c90f462c583d08def1bdc4fe8a6f245e278c2828a1a8def140c50d4665805200bc97c453d841213bc29e8665143e29d4891850513cd1996016802f11f51696191899e8a7b08242778a6b0bba23843e48749115a13bc5358029005a14f4119831710b514f6107820b13260c8c47644ef805200b401785a5246e290429e89b909de1bdc8c2892f06060c6c4569115132617843e4820f2b9114f62d28a1b246e29042ef93cd0b5636ec181885b0a7a22b22d2c5a50cca48dc50746658b4a199429484ed280a45ac9e685ab24ee174c1818987113e28ec427820f0bf23b2a332d409246e26c22d2d4090b4a177c2f088868b4b00a401788430b4a224c97c87990f1650146dd87308b4b210c01593cd06060c7c18d88530a7a24544be940504f2199450b453d805a00bc897878b0b4a14f4474890090a714cca0288269087502441c89a7110e4f34015831f0636241c42189728f8b00b40158875113e220433d82790f8a1692332c56b0cc9209e01588571066209c427856b04f21992398c5a5125614ee016802f0ad614ea104c20914251cb621483c48413082442945a5805a00bc33d853c841308242d28d2b064a297a2d2c30b11450826014802b0e62169c2d282091a5605440bc872d0f62115c274864b05dd082639888a3041229642f09239146d23a631f863d005200ac0a88179148a1cb2398c7310c7a00a401788e9136a0eb41e587950f62053c27448e98cde082452c85f3270213c44748a370cf60c7c49348e9805200bc015836322423d4c7fa82ad28b20074010955b01391cc61048a59005200b4017802b029e05e4398870f0f3614f497c8a37136a4e04278836322423d4c7fa9067055a4544032922891cb177483b91e711c1082610489d90a0a284a3f7c02900560534a7083cc84570b8c3674209805200bc3f78209136a178c4728a128413228c2f287ef0412294c014802d005e53c43e8856904be08ac3a187450f16202c29d86e5146e19c49b18a5691cf00a401785e325f11fbe3f7885291c3)) (q (ReplayFast.packedGroup 6 0x4ca0291ef23b109a62c5860927c20ce423b86ce817b13c473a40138b16493c1a68013036639d49c98303017a31649b3877b078e13c466740bd841e162c927834d002606cc9c9830304f60ba43bd83c7245a3612006c64527260c0caa980bd04d22d945bc800d0fb909a632280bd042a09843ed858b0f6e4e4c181815105da00345c040bd8fb609842f5858b0da61914aa98b43168a2d346ec800d8c8a1f6c2c587b70bd61b4c006821516b100363bd91bd22ce1f6c2c587b70bd61b4c32286ad2726199400683032aa6185c5b78bdb11762d6434d860103a22f3c41f9179048e155c16382c9017a0e1c13442618fb6162c3db8a970bd61f6c2c586d32726191453d83032aa60984174936704f62ac2130c7db0b161edc2f586d30c8a1ab49c98665001a0c0caa986170ef646f456a8b3510d62abc561869b0c0207445e7883f04c245e42ab82c705920e1c2bc47db8c8a554c332874310262cc45968abd064e1edc9b38acf0fb62a92409d42b0e86191440987190efa1ccc3bd879b27260c0c73a85eb103645ac704481b902a13c46ca48158126179caab48138e861914aa986651be637bc64983270f6e4d9c6798c350fb715a477547d9841e179c76547c5997e13e465e46458c8a162c3db939306361f12322d393063619143db87c5a80a018c6a787c51a8d1ede9c9832f1d891e7665b827718c119169c9831b2aa61edc32283270f391f1e633827719791e76664827718e119163db93930636554c3228b5d04ee2dc2322c7b70c8a15a49c9831b0cca34ac29495530f3a09dc5f38c6b0c0245e4105922d0bc21f343ed8c67075a31823ced3930636199469595530bd631445628bf5245a180465e8cb7075a1e723dbc56927260c6c3328d2b0606554c33e87c70fb21edc36582c5102620549628c510e02330240acbe70e023052409cb71258a2d1a3dbd39306360c0caa9869f0f6d1f66193939306360c0caa987b7a80a1eda3eac257241217423e3d39306361ae41819553280a46943dbcb9518e2353c3db8d468f3b179c04985690b16330497494470f8e2fd43ce94aa8f8b13d469d47b78ad2162c6aa8701058a13d48eb8d3a8f3f111c92947438e862f623b0c27f03891d260ce819b0e92235c27185190c711d260ce819b1156235c226939c8e8f0744300821504f648843f04743a5222f541928b8d17820c9c5a882150c022df40e8827b25be1dec3bc91672392091c95e80a9177248bc5d747138aee19b235bc31d2ba51ace2b592e8892b1a543e787bb25c6154c24a86b0863b1accaa98323063a0c9418d8cfb1a1e30249e693811a06334c3a186b71a264d84a1987488d6f17641d685fd0dae13d467781c71a1614a42b8861d0fce1f6c1058b808d670c7435b832518bd0d6e0e282d726d10c762d587470f3e0c9418d91370ec20c8c13e9553063a174caaf87b70d2e0d6c3898ded179237fc6f98c3d1642024c214857304c63d5c7af94271e8d0d6e6ca8d9b184a2e9c2b986b30fd20d6a389c6d704fa0eb427c8e111c1230fc5e985730a4e17f410586b30e251ede70084f9164d1d8619286b70ec11e7e35b832506361ab48e194330e921d8664c84f919451d2618d913704fa0b6c892847b10c60ac2359c6730f161eec29c86b303660b14158474786364e0235bc31b226e1ada3a1cd0f19a610a468146b78e8e1adc1928749179206e418d867d2462361414493cd1bda50cc59081c90e851d263a3831b0d6e19f49189393064a1b5c3a48b811a1e334c1d68323181217f4a238ad48e930c6c19293cd0e921d7e27c8bd28e931adc18d93cd0dae1d1c33d85270cfa445c2e985b524624e4c144832503720c8ca1981c90ebe1d8457a937f075a082c2fe93bf0fb21f6c59a87bf0e911d8618887611b1e30941318195213e0cdc83d47619e6251543db475f9676366c7088743832a1d0a3a4d2e90e9a1a8496181cd0fa91d1e18d86b70cfa48c41928d952726387c5ec8df3222e174c9e68e09166210a4049949d0f3e1d24a81875e8d6f0c9418d88130d6e37cc7008b2106221d84a8f8dfe8d6f204c35b832506362cc418886870e8e1bc470f4747864a0c6c9e693811c12365421487470ebf0c8c62146b7902a1b5c40983250636149c9e693810d0e1bc435b8d9d167e09141d6831101261e041918c4c8d6f09dc16586b71c221f1459546b78d2e0b2c0dc82770d6e366c59d84f50622207c6ee805d0ad215b43af8e290f364bb48958dbe902b0c946848813064a0c6c2f085ab1a26340c9c0868719a61bc456a83ad1a1e024c2b9842925d24dd41e44813864a204c2d58bd290270c943f7c4f917911f2636b91708ec315cc97487c90ec2017467d47c58ae6207a3dbc14f0622412a3a3c20b1a951d0e18883bd20f64c1479847418be63d44a1190f086a7100c8eb400b80160d4a20bc06d25590ad60ff8205056909b6220826d0156105c31a473f856209fc0eb47318a5619fc336472f83f60ac2396c6a10afa19fc364471982a2373a37bd1370cfa1b6c16d8683243a11bc23d866d055e09fcacd4665a72617ac33246ed8c960baa332c6a10b0240fc19c921c8ac705442b145b1875a45a491f41f383e652622d2c5eb0c6914f61318718878b024c3cd874525e20f121e3c5e70e8a1e6c049912c86b7098c8c5429d8126527214dc6d72aa90a561ad810b004d) (ReplayFast.packedGroup 6 0x445c2da92431791026618e800d0aae009489b80070cca02640bc8d551aa20c9c60a83ad0dae2b7c3268093029e39e43c041798132199400683ad0842155c33e91170ba616d489b800704f20c1410793670ef61df43cd87450e6609a404981511bd2446cab282c904620f2473c83d1275a05e409481b501960fec30c8a3f086109a69218b308133199436b8421001a19f488b85d304d209e49b3883b01321de4348869f0d46393c22f8b1284d31084332867d222e174c00386db0e0609a40dc867b0a4e2b9c5708327153a2b1413185fd04164efc27a87a11a562b646748ad684d300343328703084206e42ab8025000e0c4401a8269064e305c10592892902446a381c4210aae00940038703006a4f346a44703a79a2b7201ac311037244dc01a90f726e642c201ac67d222e16d489b92310de615a401a856b08f634ac37b86a122b61592332c665279a1d7a332c67d222e16d49214421801a009433e91170ba644dc00384210e862d945b58527075a0c745ae8b6f0dae0c9c5a18b5b042a17f413d916f25bd108618e80250cca001c33e923119320c9c2108ab88ccb00341d686d70aae009433e91170ba644dc00393cd063a1c0c39b8719157a2b0c5598527064e083c54c8ab10bfa45bc332471988520eb404983c90f2a115c27a871918d631c46328527064e48bc5f38c6304c617f410587a08e6f0eb436b8c9b19462aec6348527064e024c185878117d91c0e6368abf2a42054483246f7862206e47ed904b274e0584982907a85c3072c9b982e10d9d00369e680250cfa445c2da9231001a490c63f46d384f20266182809882bb4a2c0ae43718d460dd41b8926c8d7f034c93a832302b11ade21f843900e116de1ca82388843319c5b28c7718b22fac4d78c94878f10a42108afe804b0b6c33e86f3222e16dc37b865f056611ec36786a1226e001c9af81ff0b3a0e94acd91d7004a4fa434f8dbb0b7616d41e34423964a2bb42118afa8ccb09ec10787e08c8b33c45668cfd16f6149c1c345df8e121f2a2cbc06900de09ca2bcc6a32ad5155e18e8158806f00dc9798d48806f00dc68e84251a2d13fe5c4814f1501131682b906d07ff186c83a43c78826004a1c3c30b0fb109a618e8d5a848313f427c8dca820f1a8c08341bb8a1e14348814107a9821b1a071c50f2061018629581a8801b0034030831d01c61a8408391191a49041e144860f020e1a8433e8279060a4d9c22b81bb22323652071c00d0512090413c80e284830c740038d251a4234ac1938c0b04c6082c1308cb70eca347a071c061000e038c8918d9a81c7003412080612246176c1348d7b0d46038a176c56b29b509a627a8d8481c7038c9b38457060a0a2433e925b1b2a44dc19681a9a4ee17bc33e86db0351098634f867d0db614ac2f7913724ee0cb40d4c6cb243a11bc23b86bf294a06a42a64241863a018400680071b1634746c785db04f20c149b3832708ae308c12082631b1220fc6684241851219f4350860f24b6041c6c341bb8bc2496a083c6a104c1018600680611aca001c6c5831d1b1e3474193820f26ce308c3bd826322ce4afa030c007001a19f40838279060a083c9b3877b08ae1d140dd8d6b0bb635b4193869f183e496c13180611ace06cc3a9857d1ad2090466541bb801a041c00381bb09ee36020ddc1bb09ee36120ddc4250bf60c9c0dd84f7184109862be94e48377176c9b3877b0f861c0a083c4ff063a345a006cb9d001a2e5c27b8b9a801b448c5d34007a80a001c9c9867d001a0cb4365869f0d46554c6518c9109ea3262006d393001a02f619691d6801b4e4c19680070cfa1b3c36585690d3e4e4c1818645001a001c05e940517921adc27a8bbe817b09e4a6d93670ad21dec3bc86cf0e1e1d7416284c4800f4e4c08386b9001a554c3328e75065a001c32286d9060619f436d81bb04c2083c05e940523ae11bc17682690ef60ba413a871285db321464184f519010b26399881484d317841d5948d1d4632bc1938bee817b003413085e10c8a083c00380bd0db2554c3328c7318f609a43bd948d075e31da134d553017a4e4c322830305d209ec6294261a726554c196800716c250148eb8b6709f62d8a0ddd393020e00342b48665017a0cb4003864529b609843e6940523ae06ec3bd82690bbe0bb4164832700250bb65d58bad09ea2ea2164c3ab05922f0c27b8bca85931b643f1948d042a2d2a134cb97173e1f8c5cc4261a23a06ee9c98645020e15a400694db065a001ca0291d728622a2c54384fb1509041e083832f2725041e9c98e75065a487435187b7000e18dc2898013a3b2004a003d5530bd64e4c304800726264732003c5eb27261824003832f0c61001e2f583ff1cea15a42cb82610882144c083800703761384aa988d7123e475c48c84f5122506ee2b4800d0c8a536c27088d7113a06544104107817a003432281bb29b6222c08341bb817a554c485810789c201c2003d3930662001c73a847b1fb1001e73a82610a26110400685332aa64dcc2b485eb272602f430494cd07fe19143568331000e041ca6d91d709c2235c44e889109ea225a083c4e10b2e235c3c8809310f1001e7918f21025607ac14782d50eda1c7c39b8105000e039c0dd8de9020d09862f593930c12551a009c82f1bd900369c995531cea1f6c2c5924f04d2191400682610f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b478f43f387e61d9a456d037204a186c81848ab8b6a54ba454c2db0561228e0cf9303019e15262a49072902f093c8884725a12a43d40b2907285434f5415088168a8f221c262817d0e4a151c30d9036854b120415248a188f6204a44fc41709cd227699988129127060c7da4813a20a437c30d910c8e331c644098892913307fc94348939f02060c805481382fe05f47b9403181a200c229ac53521291d4e7f2861b1ff5151e40990568a6b14d483940258ea600942a38f8c8e831d0484a488d9ff242540b090729117131444381611fed16262c48070910f451c84048538f5a214a435c6110dba20b43ff80af0b76007c9518d5710d522061d8924a876b0ed40454347a2420d1c9254829855e0acc98b8828868f4eac1a3484f909e3d923b0c761056519f61d9867d10851d863b082ae86cb0d94410487da02e062c823487b82da0f1a419c611254620ca3a9c025200d1d0678e8fc902c63c0a166c2cd0e821d4ca5a8fbe90eb01bc99842a5902e0a94429486f902236ba435c61124264f8a433d3070c411e163c293d48a571a2c295847f0a9a218e0a080ed2636205a430c4c3013d21767f7816120c11af642e86bd1fad2176809817102de3c0a35ecf851e51108e30b86bc878f185c21183c7084a2ba235ed14d0d79216e1cc837c90af06540cc485382824952427c16d1de51d562ea86730eaa4e12425cd01084a337a423c617194e15cc6524843804e12d41a5481b90363f347e7828b1fa10a4642182911fde0a3c857484385220a341458fde907b38847158e18852342ac7f4829121c520ee03781ca90730e9c8d5483386f64f8a417c181030a4022416c41507322072414c6571c45209e164837887d316f41f4481d8c22106420a83b706f51f762eb85730fb9021e043802685ab0a3416a476b872a0d1436141d383a61daa40dce39051a0a3c83d4815a1023e740c19024902742040be90248fe300ac9db477183e21dc214fc68f0b6a170414f854c8333066459347df81921f7a3f0cfb1030640c205ec73701791f7e05d8fb0833315c47024129825206622bec3a1068a0e542be83788fbb41dc33b8fdc8fb71a3c15a91450b411c96836909102fa40c22fac53f0be90b56095872505a91f661ed93ce8f73039408a43498692123a328c03b0ca11ede81b81831f6d0efe06983be8f6b0dfc9e2477187261dc23d0c5031695143e2f695608483090428745b98732129409d84e6848316e436e82408b733b7c36d85090b723b9c27983bd0926142c77184a508ee3b6c76b83f7279116e62848ee70cc6196425887a1033e172c2dc86db09e611dc95a47a18cc6196409b814509611e5636e878789f2560a287cedf0a1e3a623c2c2a5102d1e0634782a70cd9069686081e3219903be0d280ee8ee707d40eb476d8ee60b42166c74102e21f7a160c2cd0582049c35a475f8ae6536a3a9c16902d63be23a0cf2514e51cde0c087198e32063471e47199eea063c7fe4703a20a3d741e090f88def0ff41fb8fac845308a4913885c8da73adc7a346cd9cd61fc233ec357004d19ee0e887bc8ccb13d456c46458b320e6c8b1945c8aa70ecc1f64471953e2a842808aa288b713d456543bf873a116a1b2c837061a2192176c14301ba0efa151c68f05450bae23284c9091909a607592fc800b010400240f9872607c435780f8835f069c0e141a98a8250449e7415d86ca0ef436640e999b60b2c12240e380d653d205ecf79207a060c80040618cda06bc2e84037803a09a2006c0931e6d001e006831f245a001c91b84ed09b60bb40ae84710d9e03a419d925d0a4a008c3884007801a06a434f8007065a4872012c1111f1a05f40c18f7c800f003418f922d03521a7c01280610cfa1b2c2b480e3064e0c6c05e8303000e1b6c948924322460cc4adb85b50bee16fc051956708de19b413a845102b2062c130803705d61dec8de86650c8a1a6c8bc8553093a30ba322c64519a119966d585051bc90986836850f2091038e0d4869f001a0c6c0ac922d017a0c7c003867d0d5a1b6c9219123065e0cb419882610b7e114490e92730a8a1b2c9b980f527aa057449f90290cca038c21046658cf61e143328ffe81c7038c80c467b825604bc7dd466583d640047fe90031f724014063828f007e0e048b2464d8a5217e41c3411b823618662bb93488aaf501c24645278aee4f52176c67d09da136c9b8415da45a003418f831b000e19f436d815d26d611c401182ed0a4e13b426d957509161a841b9810e85db1aec1764527a45a0574238800d063e0c6c33e86db03521a7c17641a9817a0fea0aec577017a003418f9237065a10c40d4403788a2347401b8add1716024c78c40f781ee0572218c69f07f510862108add029e34f2210c14d02a62c521fdc2411ba6140c6f643d18a824dca05ec0bd00190bb69b582c98aee47b2143c14d032a37a20d7c1af044209a600d828682f31ed43dc879b0e8a1dfc1e482310c321e1a04cc4f9164100d602281f900e10096196800d8cfa44dc88b8007001a108404c8179279a00946f18df108522c5c18880930e8100960bc8421013200342ab80250cfa445c2de913724621bcc003826910760b2401a8d4285934cfc18081c90cbe0a1437b847b26dd09a60bc8421013219f488b85d3000e2c6c13482ed0da61a8458c4269863a2b6a0bcc0990cfa) (q (ReplayFast.packedGroup 6 0x4acc0ef414b82961cda2ffc6d70bfd09b6305826c8f0b048c9a1476782461ee2297c13d0a5d06a60ff81a886a303041a842998cf20a6237bc5f9290d1af674c81811d09196e84a818120e5186e7da909502fe41ca309d07f2042060c7cc45bf830e3df217cc2f902b116763c394c48a9b01e404e45478b82172c20e43c7a20a03dc1e343f387e6425229fc0d32b550be636f82f88a571a0436444558d164d3a228cb131642140458243ed9dee232c78a43dd9d9e059474141dfa632077c13f82b087b3506c35e43d58ec2072a1a5cf7f047a414a0aec34b2092062c80c40b7816e11ec192815902ba4ec429a43b5a12a3d740b1907282bb05748919291064e20a20aec0b702ba4ec41da8269261e1c621dac337076905760ae80b7076a05049ee88b682bb02dc23f847b02ba4f6c948885b02824f743819105206a440487c83f70fed0ed61da80b704d20ed405b847b261e4ec42a443b5816e11ec23f93b1064e0ed41f5923307b10ed605b847b0c2e0f541da93b107b348942a443d5816e11ec0ae92910c2e0f641ea881287b302dc23d847f02ba4a4430b83d910720cc447c43d9914202da1eac3a72666068c22a43b587461672150c3ed21f905760ae92430b6a1a7c05b92910dba0ccc30b848109be1b2429591fe82bb490c36e80b70d3e16fc0ae88f111f6050429782a12ae9057605b847b02b9092616d833e82bb490c0ae80b70c2e11fc26d88ab08a2204c36292430b7e1a7c05b81410dba1e1419f415da48616d436e80b70d3e16fc478861708fe120423984db115619b4228815d0a9a221c47c415d8d3e23aa05bd2b7016e0ed40ae83d907ba0f9c1ea8249277a108ea0d871887bb02dca35815c87b302dc0ae80d725220f641ee876722310f6621180b702ba0ed430b83d901ae205c988871887b30f64a11852087b3446432d9291113e0c9c41642498492184a12bc187030a3dca0aec3b5016e185c211815d0dee1b741ec930f25a64ef488c82570cb64d0497d43d9a522185c38c861b00f623840d1809e82bb02dc2a383d922321f6c1ec86110a8e0e8c05b8423076a057494893470a7d0f6605b930f07b11d9e3b387db87b636ba3b3c86f27751bde1ef887a8a8f108c1da92910c2e148444e453f8ff6027a211d12307bb02dc98788a3076b0cdc30b842325220f7447093db076a0d9a211c0b7066a1a7c06a81452aea067a1eed305016d0f667da818f20690aae37b93f4840f02fc0658f9c82bb4cbc06c8520816f4adc05b820702ba0c9c30b929111c21b7491e84eb265e0d9c15580b5015e446430883b1003e196c3ff8d5707ba104a155c7b710e2215c211415d864e081c29f83d902ba1484219923282bb14fca5f83d9040e185c05b929111c248f4193932f055602d405792750df20ec400f8daf254605721ecc53f040e185c05b929111c248f4a5f83d88a7f081c30b80b7252223849ed833710250f6621187b6855718443b3429189d61482103d2b7064e02dc94882912232197c414820706660cbc89f82b30fb6099406880af003a50a416682ab069706041a542ab903623945584207a52202dc19382911052446432d86110dba185c2a3887b113e10fc3ed887d015e49d400e81df003e0e8c32e864f09ba36bca9882ab0a7e0f644468207065a20bc1148a930ae22a3a3edd291016e0c9c14888291145151e94880b7064e0a4441483252232196c32e865f0c2e20b429092910c2e13b426c81590a8e4c943ed8321067d20b6997886a905318449ed882d019e02bc00f83b923810a461488829116f205c4514829866e0a4222ac4550a410a469488327016e185c1488829034602d4451c325114520a61488327064a20a491988a382b21c62438d019031e3e2a414c54724b2186a148d29110b60c9c05b861727b64c041b38515102620e42cc932524ee0c941988829297a08a443886f70a0e0a445b1487d8faa1ffa417c82f10f9227e1d1889e818b030c06290da9127408c0c78f9a80a7014c845487b8746144c44f466ba3f6398c45b8fca8b3b034c22a441183d6079484e41d982da0762200c17102de3c121f9c89320690fb62008fae876b1454409434b830a402a07bd0731ff2059c7ae40b7a4864a44891885b0d3e1b7430b868109c2136c43d88a3016e09f40ac83f30cd6170c2e285b5076a11dc1f6834b2b56001407b43b58b8617142da83f10ece10441ab80f780aa0ed445c40b7a48621ec36e869f0d02228c2df80b705fa03da05bd123248621ec36e869f0d02228c27085bf064e0c942ce8335269600dc05b87188b3b1a0426d887b0dba1a7c92188a30c2e448c1f984df25221b242ce928722410fce033932707e503de36e80f6914716fc99088ec90f7489443d84db000e13ca43dc4db2246185c228887b09b6138445148fb82820a8419f48f98e0608a45cc8507172d23ce7b6908a8a9b164c2a682a7250d23c60a08784910f0a9c0ff931c902b06bc2e847b78f6e425a30dc8870f6e205430d87e091df02ec0608ef491db19b423788aa8fc31f84848487ba12a3d74882887b1ff123ae34083350d9123a666b80a917fd23968429019057a41fa470c3a70b4207fc9fb415d88463d7c84b8ffb02ba41d20ebc1ab03ad222e0b0816f20c91d4e44384c5111605843a948d182264d32465c28f1e2122fe23b83ec9177059c0b48f50916f) (ReplayFast.packedGroup 6 0x25ce2f4942c8ea717a42f6931f0e2218da317c89d0ea50e7613885c50b7a22242c6862f073a449a4a5c94b2125189e00d811e834b189c0d2495f84d222da2fac3e30be924366028bfb09762ffa044c08902ad05a6486816912be3f62346c6370d1a18d24b8c0e919390a3e14790b692db0be405b496b81b61dba0b1cf5f212e058c83a491d866e0cbc166415b82b613ca0b2c16512390c4618883071721259e036817a8c83193c32048fb896a256a3bbc1af0eee072a247c48f11f5056ea5c848328e9041e35184af094612c4023810702b500462bc806304720e6c008457da78215f411c48538902214a0b2c1652a1641220b2c16502e23c7a445d419080105a6445816920911006200805291df100419780528803100479581731fb1163e477858f1e5525962328397073a12b432782ea92c3119425192bb095d257e0b28fca92b70d8c345848c92af3fe4839816921e905b60b68e4292ab06ec216885a8bbf0c2c2ef4951898e55bca8d494f8b7a3b1a0b0cfbd02c240124a6d3470cd5252e83881631eb124d6916892a8e7b119449a448f891e05ac0b98fc0891f3bec0b48f1486db1194247434386860e0439e836c929301242bc49478b1a48f24a1c3c10ca512ce23284b292773afc25740fb88da0a1407d486f87d651a49a38e308947193c32a84b082cf3d3c0b39062893f128c24f42a185420fdc1fe8faa90bb1194723919e82db05b478081631f8d05b60b681611e35192649d885c862b192418a886e927f04ac0978fd48b13135c26a80708b0f161c2c4493d884a2dd242ec85d210d24ee49d816502de3f1249dd04102d23f4a49bc4652a3252ba49ac049126711ec2584931871e0132497ccad04890f9e06b83e682cf059c7f843d389160f4c2464815a6e607fc2f888148bc306e42f082329097212c686492389ee371a437c30f10dd192618a864918dd0c561888307062a2e4a311c9231791176e2ed8623062a2dba496c1611ec924ae050955d014524a600e8916924f18249a38f6300fd248e0498d84924314a4300829a923f3634acb475588be1a7474443ef888e17b41f74679a82e1b3a2edccb506222f8a274c671196619e471b41798bb6083c0a88911075a024c0bc4387875a0e1c18584e88c7715cc3aa44e98c7613a248ed08b1ea2058c832483d9eba43d40b98ff88f6320f470e4649860e0c2c5b646418cba12322efc20f0bbe08c2148c4330521057e1d6815e8b5f136c93544e98c8e190432485af09d119de13d867729f912563d884570929246e8c18bc88ddb48b466844958dda522a15dd4970576125248bc5f1122d246632f86ca922f0d8c3459458922b15cc9744913a1e6126481645af8db216ba488c45f2a29243e305826b27c11c8e338926f0e45101e2bb840690a71b7c429490d9fe6422c0b0906492171dfc407935c916f22dc87a48bfa74a17b445f45c38b76170c31745019b5a37342808de6921317042e58418920f1a3c159865f0d9123ee7a48fe702ce41621f3c3e727a10d266ab8811069107de0fb95088c4f07940f790bc8b1f23bc05c8f8a88cf119c8ca445980da019422c41bb8376163a04ac1ef012906ee0dd88fa8b1f06ec849458d8b1e163403841a7834e50b217dd33f05f6087c07d80268497482431586270495240e2869048920343d46a090de8d83093c19546bb8526007c9f9466d8d821aec33648fb8a16424242bc62710ad0c4e47d890106251f1e1cd84148da71b4c3e3490191f60c5418b8b6691fb23f44808317061e2e2a480cbd10616353247ecb2928022a2a189cabb06262a2a47dcbd116520c4465048f991f623e418991e091f73284634830d16cd23e65e883051a990f8606c942325320f82478d109206a126c88048578c56215a243c65d090d23b65728ac1060a2a52475cae116720c3454848e1a1ea232e84a81711eb922de84a816f1ff1228ea908ae0914354845c7831118d9227e5a08623152d22760349550910f2e3c1898c6c90f707ec038477182661dc2438c6830cbe44922a6c5e50a9921be18b8b5c90d70c341898ab285bb0b7c16e44458896111403841bd834e07ec0de485ba12a1434884485781b251b2427c5e3250920b62dd85c30c6901fe9a380a1284601fc20c4829909e3e2240dcd8f01262f4a147c28f044a2d7a058c0d30161021e99c947301e2021a3fdcf73047a40823fbc3a7074618da3edc2cb179d1ee6020804708290b7616e80708da709ec13c8c588c2b02a43a345b99a5a14146a1454d8bba1d0a1ddd3051eb900c60208030806f00dc1dd42f9865e15dc17c453f8da63f9229bc8830c2907660b081d8878f0f1c737818d1c950f1e0c081871c910be619884cd05f211e4953815d094e1af4a9a42f99dca185c265853f0f7211941e385312562068c97586a90d160be21e3c617099614fc3dc853103461aa42a686170a7e132c3dc853125624bac067853708ca1f6c22a85490b7210541e3425784ae21c23dcc4cd0f7246dc32d454d9dce0a9229fc53f0a9a1f6e06a85308a9b153429f87870cb51536409853f01b21534a3387188a7f1f6c266853f0fee48ac40947f7a59252fa29fc33110261fdc30b853f245e02623fbc7db099a46dc30d47db90261ee4266922a8f734a9c0ae478781e24bf239bc73715f6141458a473789f254ea04cc0991655003e197800e83bf))) (q (q (ReplayFast.packedGroup 6 0x12e291804b0866368a025c04b0533002c59040e981d2465c35f825681d324fc0ae404b9b46002c025852280c70bdc19f404b9bfe36140258d851c0219c491f880308ae20243dd91c910161f0c3cd8dcb0d2a175c20f8cfb0226152c6a380e900c616a411cc6230791018e310825f00c503a634a82c527161ad412b84970d7640ba031c33f06324bd464c404b8bae10fc21c841f080633ecaba86cf0d4215a46fc85f9009618746a387e7223a152a025c0e91932565c40591bd22f20c8c61e401180c6475c10280108017002c5a084eb0532002c291898f15ce054c025843d0785012e57a84651676012c115c681045608e48eb84e506e10a660058523083e0d4c228846500ee0a7457a8b3f15aa2b0c16582770bc62b0c54b85b1113e208c405829916621e6c07e868b2b8a502a228c43d08a10d4e1a983c38a0a2c121a9c41f131e01dca8b8af516762cfc37b8b34801713ac005835307850f9e2bb83e68eeb15dc4bb476b8aee1dda030c57700c11cd62bb8814893f15dc24f46fd8aee214a125c57704951bee2bb87808d8715dc42b43e18aee0f82152c5770549021e2bb80868d6f15dc43e46b38aee1daa358c57710c50a7e2bb829e854715dc15146ad8aee1f52336c57728d900b62bb802c8c9715dc40340b18aee02c2323c577109912de2bb84b68c8715dc466438d8aee0e322ecc577281d17462bb87ac84a715dc129457d8aee4e82254c577095113a62bb92ee88c715dc36140f58aee03d2230c577264110ae2bb87fe81db15dc07644278aee17421a9c00b06a6367c291843d042e545c6b08e351c5e17e41c38be286a7002c2918353087a0f0a1a9c00b06a60f0e2828dc486a7002c291841f1b3e10e421f83531c6e38d42ec83ad042e1194a8b84611a2a38bc65a8571059609dc213842b0d161b441a683c30f321f3c8bc9588885738dc71a8e2f0ae2389440f8be2884f4b24257840b1ed6453c38c435386a6085a005c4eb001502468be91d480ef15dc36f91f48017002c03b8091084e19c42828ce11ada34c42f19478884f14146e140778122002c291843d083e14242138465270e01dc6ad82451b36336c18786710bc61dd203bc5d7085619c4371807710061bdc22b8d2b0a96342a215cd5f1b3a38b42fc838717c1109e0a785031a76377c6778d7b061e19c413d884e812302446d1822b8af2018c964857c8123002c2918439087e0d4c21e841f0a0634ec6778ddd0a961dec3cd85d70121002e291800b0456109a14ec577089a113c14e87ac884f368c20f84270cda178c1d68505191649e4405879b0792024c5db44278aee11942498509038e1eb4213844f089a0a7614e82d705b22312213c66d0a0a370c6df89ed02ea36e2115c0e91b4625242be806281d30b6c21386ce8017148c21e8439087e002c1a9846508c208ac405879b270e107c284842b1b3603a41a6940a8857119424985d700ee0eb4473842b079111862bb843f08721eb414e82d705b21ada14ec31908ba0cfc9af810d10f5002e005852281232efc14e8d7a8017053c21e85090016140c6bd8ddd0122377a115c4e926a6366cacb8cb08017053c21f843d08721b5c35684030d9e55d4350822b084e140c6488d7b1bba28246eb95970bc60eb448f85290bf2202c3eb846308c21c3c3cd800b177d109e21383190492043445745b1952e447c56145ad83a2184a2bac5d70bc62bba025c04b167d0e1e0a8838688bb0c643f940779b3a19b41fa80770a0635ea215c09312fe05d45ed4427863221c21e5caf7158e16b456b42bb9b92141c6d3429790d629f4540420d8aee0c643d6827d267e1aac180937b0419085e6f085031c0508360e4894f03c70ccc1584149821a05220bac67126a620243dd880b0f86175c9ef87bd0dee51c4a4b803d03c610ac10640e9829e0914338923f0b622024401880d08ba190c325845f0eba472422b87330a0a37746df93871c52336c12286710a96356c10b817525921b44347868b057632c473280e9052d05d642e80fd057605d210bc185042d0aee18b8bde842f0b0c0e883231891012e33885050b622c143218461270e012c59a42138ce24d4c40487bb0daa17e42b882bb0f79012e338935310121eec40591bd27be1bdc4c494970266012a108c54b19f501de338935310121eec40587c30926175c4e289c11ada4e1c6cc85f90ae24f7c3de9471292e01dc30e420d826624c2005c3ad012655943598211041a002c1e540918ce216c423084630c96191c321935310121eec8e4880b141228143e1879b0ce2175c1918c3119de17f4160829b0426085c37e86fb0f5e109ca0595a10c3a02442ba8734884f109c21584bf0e1615d4358493fa76224fa336c5051ad904fe2bb813f24f619b24c8cf0920220f04807498f9626140c590498d86524dfa4c4c5f929cd261e7c38187030a3dba40bc8170e31259666f8c890596370249fc93f0cd5246632b8918927f4bec38c811d1cae047a008c01123ad21be219886e90bb131c42e4179861605e229bc7b90a6d1d46a7f875091030e8c4b2435b826624fa1a3c881068d0b0634b82c083930d6c0e44651870a19421ecc3d90e49155e3408556930b1bc42cc498383fe0ac21f3c0d707ce028a1eec3dd1d2525fe5f080931b391a36303868c92fb4ec43354979a59219aa4bbc6252af525d6092812f2031) (ReplayFast.packedGroup 6 0x10447942338a8a49c4444422d8bca4944a1b822c83d347f419f4193808647920afc619023d031e61188e311be0c946098037029a2d3c5ff85e70616024c10785df23761dec3be879b0e8a1c1411981e91bd2057c0c980c704ce5594619415fa306309c9178c3302be30ba1dfc41d077e104a26bc0b7259512ae89b8742892f1a1c9e686f11b15116e6bd845b08e235e400383251aee346491b94051b762e646b98d750ebe31d2238c4711a32125c1878aea892f11c468c8ccd04f6125c6bb867109562bac942814f1add12ae2f28b98892f35ec8918d630a0a35ba238c3251af5118e005851c88b735c427c8d6e88a309e4107958c848f1a8c34084650e2500de94880371632091c01b922f0a0a2bf2123c0371616140c58c4037806e091c01b8ac90887140c5654247a45e2b1c2828aca806f10e42288443000e2a4c0e882150c0209ec01b94ed0aaa15c43e9934d0e0e06241234037806e2a42228c69b0a52110c36c8037000e083c193841b0c02074491684510bce116c3f684630b660eb458d446384f61c1c3b4877f048e0b0c0c4916c88b7083c1228263107e1d941819137165d11460e88aef15e215548bb949a88870c946958325158a0c9401b8ae11502001c57187ed08730c9c20d403788724a4458c940516460c9c01b84f5161508461088ada887f085434c81d10ec510e621c95530bd60c940039383280a0c9c1818add159a2c9c55d87db083510e6aa985eb064a4e0c1938303083600dc21c8443087e2b243ed8ab68887001c27c8b1c887f116c5e782cb09ea2ae221cc66515b500de19286a7245e119401b42c985962b52030c2db23ad00de30386dd0d0e48b4aa985eb0e260b2401b806088372a8c20d85031541106e5518aaf0d4e44642828a9e86af4c6439f4151898e136c2769237245a1a1c379830306ae16ac18f9405083610e40ac843f02a2188c7ae415182b2054469290cf172910fea11946b1256028c982862e82a30544839443982b237fc0a79072883702dc1228cdb0836350c5e28c952a5a37c220dc14f0872106c2818bba8873140c69a441b8dae083c3e5877b0ef21df43a28705083635d46c8875518f9106e1078911012637542f08c8c86af50142638357016e2c6c2818b0c86af13b434386f3246e501426d85ab063e2cfc59d8a9716622b9c3af8ac2869b13ac2199523086613ac1ab83eb069a146c148835d08fe4e8c07b8a9c86bb468427584330762106c20c941d22ae17042e286b328d10d5e21f85b50b821714275843328d20d741ab84eb0866106c28d84c708c50fbe186950c869b468427584330872114410783ef245a310461d8c47189e5434891947d18964ef41f5834d26ae1efc22b910e87df13ac1d8844307dd114621c922d16ad110e27583b10bda18248d991f7272a035c8d684dd03361e7a21cc43905ce13ac0ac815320e510e661e8439061a2d3221fd3bd1c6110e68d08c3509d610cc1d8912328fa30e49de83eb07de0d343ee8c3687971a3c35182db0d061b2426b88d6879320141954297852e23b21d5c67127210ea6a5484aa84bb253c12e41e7a7fa079c92243538756002c275847b064a4adc1d4898f04ae4bec17b840085e7099419f420d80160eac192851306a6137423c847b08de13644448639041a5104031931306323ac42e886ab26f60722106c82d064a1b7c1069313067e0bcc38986ab0ab215742098da28757002c0ac83a9a56e0572042c0af003e02144194379809605721b9c7f70d190dc66ee85031bfd0d4e26d800a83ab11b40ea8536857717942f18b9a853b0dd49499181082a16ec032842a84731a5c97a42138cf20cfa005c4ed001508462818ad882db140c68c40e98c6a107c1e24091911605a2005c00b0a4600440b68091087a50ac9bc9291064e08440748b03057503a6338847101d202a42838b0716162b243a38ad881d30f2c57c409182da0a74008800b0a460574048832702ba03a4919929109d608e2108caab160202a41b840e9a522107c21c8611086610fc917811f0046006c1bd80af01d20ea420e40e981d2084c1a9850316222c3457586f7161503a659e824516662b8c5558b0f163a15d42fe852902a6085422f87c881234a4436e869f224603a410884490886100c04884a084272ab45548aa1154e084c54d437196662b445718aab0e8e2c72108d53d04210d4e58c8b1b159619ec58f409186f202440119266853b05640b6c325001505860b0816c853333746da81d1185108e6a9e87192592084408e864f126d0846964811d0232220493141618932125c0b0908e81d3199c9c5811d29fe1b3c398837280230044291800b064e48cc074844f26f20c9422380a302b225f438c40e989d60c9c948953d24660c940ac80e90d4e46048cf839723a903a608e87188023002c291922f086603a2005c0110016380a025d27504ad00460058b210532148c025800b089e004414e84471c02361433885e30472351c18786e51006115c1084239887a36a42238d850756178c20f83711932565c405879b04710a762328447087a05641a9829d24d2453c4a8435386a605621b8c319114a0a721a9c6df1fd6018c42882ff0af9096e919825b0d590a66291804b045710f46d1404b89d60a64025800b0a46107c6c28dff06a608ac70043538ce21bdc91f8df91016545c3cd891b1b51)) (q (ReplayFast.packedGroup 6 0x459c3e191c90f76203c95f80f50bae17f4121803922ea187c31080a7039a073c0e88569072251fc1048139164e065414c41398ce20b0491f87a681eb003c10a825f00be09ec0a991390ef6459c95f877f101e09143388563247e03d46d6922f0a06373207ac00f042a097c02f827b02a644e43bd9167257e2bfc02f8333065e0cdc948914103ea0a440e88d9680bf003c199832f064e097c02f80f5027213e45fe8cf716f20854338830d0bca4d44928822d18b2200c0d98457056209d48f5413981ea017c0078189066e04e40cb9379041a54a415c419799e22c9c5bd81530ce212443bf880f0add04e607a805f001e0c9c09c8cf1164e2ffc33882150ac62b3209cc05f19b603d40078189064e0cdc36e8195222204e405b84d30d4e133c94888b3032e1a3c12b81e98c32477a0cbc5d70a72095c991921b0ae2300c9a88c5c82730cdc0c4835681eb017c007818906660cbc19383370272065c66d853704be33c45ff80f5061a2dea07acc9f19ae48bc07a419784e209bc1cf82f104ce153462d935117fd04e634f805f001e0ccc1978327066e04e40cb91a519b5065e284869f016e448c0f441398a12017c007818906660cbc1938325066e48bc888819719b604e4109830d09f22de2109cfa7211605fc8324197a45e4444138826f073e0f2c2c4854d0426065a09cc327245e444419985090d3e017c007832f066e185c0f484d5264604e447987e1061a24f215cc2b906ae0d4c05b852119b6113426e8888857333942838cd683d3097c96586cb0d9e19bc2b482b903d22ffc66b954918b507a6908830922fe17f45f241978dc20b840cb81e9061a48420f4cb5b26a22d120cbcb7b11d233f462d88f91f1d017e02f832f26f2155467c850319d9017e0c4833719b6017c0038cf9032e06542828cde832f001c27c8d0080bf336c0c4832f066e017c0ca93cd2b25065691781e880bf336c007832700be2ffc68085fd0dda00dc5bd838719e1017e66d800f06660cbc193833700be17540ca922f2b2244dc66c84f719e5065666d8337064e0cbc199800f00be175405b8197226e06546838cd91802339c88880a92445065e27e8cec80bf336c12f805f032e48bc05b81951a2233b425d909319f2054c83882f3232e3ecc0c19032832b48bc05b91371a0e339c25d9093032a00da0cbccdb032e44dc66c8c010c0602a42128866832f336c6038cdf109608542fe92bf22f6188202fc05f032e48bc29cccdd0a0a33da0cbc05f09fa33aa02fc53319b615cc02f88c3118e14e45fd890d016e1a54879910b2126439c31d9425025e065c14581eb0f6914e69178bf909ee2ff202fc5730ce6097c2fe861f0fd21f9c3f2878b0f7644743a585390366097c0598215257e017c671815325be490413a82b118ad017e9178cd5042a054c96f924104ea0ac462a400f83120cbc1938325066e003c02f4555a87e1bc202fc05f0f890bc61cf869f05e1029636586cf0cde3a5a02fc0a51986017c29b8cc480bf330c9e68cc717ea17f412f867122fe15c402f41e9816e0d5a052d37919760834a9485071971003e199832f064e0c9405281e9001e155489191110ab2475c07a4559982e2e3c63694bb1a5903d634f80f48aab07a4052800703120c9419b8d590a6e35342aa922f09fa34e22aac0a5000e0c9419b8327031207a46ac8c1b0a6e35342cb911102724fe4697453786ae139626880b681eb02dcab9400f814a4b2c0f48325001e448c96680b70b71003e05283330d3e1a3c36492cb03d20c9c101822f282e15a436e80f5065e0c9419b84e50566003c13a872d1a56475c05b8c1711a234d2272d2cb23ae02dc23f8d491a6a11ec1f5811315c234840ca899085e31a3c96587610d92050446b4267911e002c109889483d350ac052c32500be0bc41388189064e0cdc052937906f24adc1ab40a58a9e4504052832f064e0c940f48c1917222b8c0e88317218d07a6272854f22820ccc1978327064a0cdc29b81d10c0241fc86082cb0aaa082c0f4874f0f9e45e435790c9256e184c810826504cd15565c38b5d02261d448104537982613f460744e5a6f20bc60528333065e0c9c192833704be4a448a082f11a550d5e005851e85e307d40e88c19182e19c42b885f922fd07d683f8181030e41541798f9883b707d41ab40a5864a13943528d2b0d4e1a443278333065e0c9c19b80a504e21bc45c98d5d183634e410581d10c02044c0f4874f23924bd4637875106f1029619284e50d4a34ac8a08333065e0c9c19b8537014a44dc2cc855503b60bc46a84555905e0bcc3db40a584be357460d8d590b5a15c405287ea8a6f1394353832701c60472272c32f064e0c9412f91a522324a4469584e5226e357460d8d591a5e02a471344e5864a4a4437c85b522320c9c19791a504be4e0c6958c1b1a5e1ec496742f18ae215ac6a9426782fa41520c4c327064a0cdc0218041008a4b040c48d2b119e16b44a2418986660cbc193833704ce0624272800705e225a2272d2c103122574020804300b2016c4b182f112d244dc2cf89590ada1eda178c30d10fd06269608189061a0c3c20d80450082010c2d688a68313015402c84e503120bc447a44e580aa016452e82f18d0e1bc41394189842a09ec34d81d10c0207a43a7874d239244741619139008a010417881891f05099e0218337065e) (ReplayFast.packedGroup 6 0x128c232951d25010786842818120b9075e067876e818f00dc59540bd88ca54aa051c6db0bd6190a050c0a1036e54dc192842102b20c7caa9922d0322466c95894150b460cd43b0896b098a125c5e68de91a9102860db832502b20c7c0b29537064a10840ac831f2aa648b459393470142028ca11946b064e007400d889d067e499c06381f728fe131405e8e07069506de19286870db60564210922d252206dc8cd92b1260a075c007833103c215549c1876f0b42505406784c5283a14020f0d291245a003c19883350aaa123c2d09415098a25c20ebd2910d4e48bc2328827096d06de91681590d0e1b6c0db815d039a24fc0e7d291245e24da0e6c1e9094e4ada0dbc159034b4b240ae4173899602da092c31904fa22a2088c137013f4b2408c82810565002632784868003000402b805b00b20154ade400180023e8c19680011f4600247c58ef51f4e05c4199802f044e2082004c001066a3e8a000c17300023d9c0218f73034a01140188767024a3e640f2876c800307340d28045008600c47cc81e51ee604940238fad00aa0054001809f036e0ef40e7872b0f12045400080090e1a0d3c0888fa91f164fc43ef41cf82e6011402180311f3207947b98125278507360b98045008600c47cc81e51ee6011c7d680031dea00a40db95771062023c43f41b787020e147d4847f1f6505ce00c8059051205cc0e18f9482e70a240b941a5808e3eb4021849d1ee505ce02b80171249044609e80d5033e13ac7da410187862c82056c5c32b0100be0e79081005e409408881cf210200bc812818f1f3a4d1c0568f471fca05cc0e79081005e40940c78f9d015a3f940728335219a4e8c12c90bd057a069419881b7020105ce0b9833121a106de14690d0805f04dc0789057005e06341b48f9c805f437c01790dd0a2a06da017c02f204a010c25c800b039a124c0179303204907360179025008612e40058137236e07340179025008612e400585172592415c86d838f0a123f94073c0e723c507360179025039a4d1c7ce8787031a415a0e6c02f204a010c25c800b039a14fc078c0f12549073601792c9204900be01781b7839e4202017c02f0223062c82b401f803e2182017c22d21be00bc9d180810cd23f949a38f47022214540ac84af0652263c0b982f721a100be9d180810cd23f940918213268e3d1c062924703ae00bc86b90db007614241a2840f036e0e5491b90df0a2a056486e864b093224c43a985f50a8643840f690a6836f13ac86f402f84663f94091821321b608342848239005e4d1c7a380c521be14540e690dc805f084c86d82331fca048c11c820d071200bc01d8509040e10bc3d387a50f46078439087830f0a0d5414481b7266e429a11cc3f5248e0ff47ce4233841208b60c78f9c841b0ef41e0820c8427145c86f420da7ce3d1a104c0eb236902b60c7818b1f3a415c9d19247015a19a20e7c1cf030a40920ebc029268e3d1a0e7c18703023e7482b80f124ce02040c8806302a9073624c865283671be46d140f9826603e20cbc60f2322109c8c781d6832b06740cd8070832718b4292414b804a0bdc82d41138a0611c202fc4d10d46044c46c86550a5a1b3c02f8637089a113c201405f8296134408986cf04021a8c46c86550a5a0b8c00588c500bd052e268814a822714ec351811307f255d42db84650d021a8c268813f0da1052e0c987488273010c38c4113888e16ba02fc6cf067a149201cc3a72a8a01c2018cf99057a3dca007c05f001e0624199832f064e0cdc01c869f23ae1a042a29271046604742358031016e448c003825f2522490c0a588f30bee044c1f7830d0271044e5d8811316a504e6089916d1b6e1dec0e8958482270854a3d916c80730cbc192833700724e0c2da8138807300e419b8325064e0cbc199800f00be044c0cb825f245e06542828c2a832f097c917819504f6085496f877b22ce4afc0cb81d1252236da0cbc27b04be065496f8779239208543bd9167257e065c6e0869702a60b0c11f818302b240ea0cbcdc10d2e07340ed8965057d065613d8c3b1b4e085495f81b30e99044e01c800f00be09ec1938197022630ec6e4947722da1de48e491b9252237da089c1cf032e044c01c81950a0613e46e8419583120cdca9481950411073e0cb81130072062419b81cf032a002c0438dfd0413140c6ed41cf832e00e40e78deb0a0637420e7c197007213f427c8dc883674474a3b9138832f044c308832f064a0cdc09cc6dd26c20f9c0ac8165006d044e08992b7064a0cdc0ac881682270c9c888833704ae465c964818906ae0cbc0b4873681eb044c11c40a7862a0a5a043c4dd09b2222201cc00f0072021c186830f1511021e1978327064a0cdc043922f2222422c7d3817f01e9021e1978327066e422c043826520ca05f481680d10c4e02ba043d08b289e029a01cc4f9001e054c370805f04f60624199832f064a0cdc36e80390c0e04e4593867111fa419417980868273003c0a9805f04f61b640c4832f064e0cdc12f9379041a54a488880a706120c343d0821522721dec3bc9167257e2d845d48bb30ea21a74089845f0ce21b32053d065232e23ca043d28520ca23cc2e98086807313e40078153065e0c9c1928039014e03d60ac9064814f0c3c20d4039801e054c02f827b03120c9c19b825f042a44e43bd87790efe)))) (q (q (q (ReplayFast.packedGroup 6 0xd8c89085f10d164ea4a5b834f02f648f41a980d701aa0aa4156833e86a74d1c75f8414869f0194086892901390d2e2f8868b06c64ea491e83b107e246c428780d9013a0e94ade801d0b421384a52810d09110ca625384e885f71a9c8cf41f988ca07e20d5c34508124cf49f5855f0356101421342f18a2a14c2176d2b1233604dc9ec92a485d311949648932818f0ba4063841a85d30c9c59540c79656031c9488b22818f0ba456e8b2b159a031c1768b09245e2bec30a8b1485db23f421f42e9864a2caa172c6a10b0214aa171c4f309110b761718b0d05ba2c445898ad905d250ac1728b0e85d30b745888ad9061a2a1a172c671159209ec193841b2a02179454342e385c6106c1728b0f16262b64583929102a62b24a768b0a85cb0b7458885d7162602dc56c82e308364b2c9a88ab685c70c9c58942dd806e2c4a161c517001508361068a96850b06b49c3426d86ba368a12ec469050a1c4a055c161088202ac136915d04b90a7614e8c0f0a06304214ecc1d18221a9c88c85051819065e30686dd0d520dd40d687392302065c14e42c1908e07b2069c0d30d6d0afe2b9853c857700dc59f42b995e600dc57a41ad86ea06b201cc5c50b7a034c2154001800200e2043c001010d065600081948147000405142998002118a14bc00106ad0a5600083ca852300041a9401180020042005c001001509d6000839c84cf0004176425f800223ea12cc0010b0d09560008946848700042c4423f80020bea11ec0010b1908e600082dc8463000422242258002210a110c0010cf9085600087488427000414a402d800200b20f3c0011091076600093ee836b000433a4189800217220b0c00111ad055e00088d282ab000432141398002232207fc001118902a600088b8812300049e5408f800222ba038c0011149016e000889a80b3000444740578002222202ac0011105011e00083b28087000425a40418002457a013c001004d00660008070802f0004241810b0aa5005604888b6800302a43dc80470082010c02b84af00aa005c00a805b03ce03fc96081570e32145c192808f00b2006400089fb134a27dc4fa897b0c9a224207fc0470086015c2578a0b0a0628a2054c0470086015c25780a90a06141c4e840a9939614144fa408f8002053c0a6898080af015c02a8139033e146428a808f0082011c09c805700aa067c28c8415098e006405b89fb0a0e2782047c041008e105415089f080b3011c021906f20d2126c80340198272016c00c8519008e016200cc13900020cc402d8019008e010402184af011e145ca5e831704722242047c04700b60166020920100b2011c02082ab13e1016e02b8055033e04e202cc05926f2011c02092010c0e0064370832703121ecc11f405980ae01540cf804100861c6400b8015064a0552022c607084d0066000805700aa011c00b80150032016402d80450646023c003831b2aa648e4378810f013a193c32b927f0b3e055c180891d2b3d023e022832514f101160478007008a22d2047c161116a0584022c617042623d4047800100aa005404e899d0616085400b8041008605540a683cd0ef61d148b38045137e46cc4f580a9257e3dec776822506623ddc7ba82ad03b23d82022c00100aa005404e80450082024c1188eed047a3c4a047c00100aa005404e899d0616206402b8047002e0064020804300b2043c1908939038609e40aa82cd274e05340c8819f20c64c540da8f171ef6417c284851701fe023c11280a9100224744494161aaa6084c000816110e622f4442887f116221e4960830705962f3c4534161aaa6005402a809d0486088447f827902c10886aa98055002a0274121827b02c3554c0008055002a0274121820f0616006402c81c30442005c0aa8057021e17ac36d80470086016c48e832b05d24b043038ec50ef6167c346842724ee44dc34294b3083e0f3c1e4833108ee0f140b0845a8487016402b82e50002005c00a8155021e25144cb8905059619ac198848e8427000402b8055002e005402c832704d6182c04e8155117a084c4ce89450b4a001caa98997021e0b9448282cb0cd63d3428b819e8427000400b801502aa015404e832700ae006402c8a79000e554c0a6810f1282070c17283ed0126084a11fd2c1047e141428189ca847f288c50a889713a226ac15d895311ba1b5410592d68473011c02188f0842748b44e340018002219401b886c8003000443641399316010409c400180021b84418832708360c9441b92c110aa21649bc884506ca10fa000c001064e2092000c00110be4b0442a857100b2185c02d85a1008a20c40e890ca80030004192883680030c9c20d800100ae01543fe882b001e4b2c0cf896d04910006000883709ca1a7c02b805500b2016c193868308361ff43c84001a2462104020898d015200020fcd32b255e1224256868b072906b6a8b92ed074e46440fc86a90c1e527c2329513027601c40d6841501561ce20d6c4652a2604ec97684cb0d52183ca4f83a7232207e40388441086e001497592130a8e1a2c1db83b90e2618641098027050606b2119c6970e45065e331865525da46443079485082e0ec42f8841d084e09540cb422d90220efa109c68f11721c4a106c20f061a242c17442078be251720fbca8915961fb458c41ed992e32cc2828503190e48bc64741e9895e) (ReplayFast.packedGroup 6 0x2b5216bc4eb059f13e40634295852a2b0a163d23b00810b0e1ba81ad095d0af6263851e852b2ae414a8503156d0a569178ab50a0a2ae2133c56728861592046c3bd0d1202340c88295011a06441da826726c10a56a2a89351119092610782430e121782046c249011a024c839831d00a5023684a86892ac609240468159063620f2133c31b02b109261de83bb212908de1908122816b02d4304842a842b0b6c02a8249067e198410a942b046e0cac22e827d027a0c04915894e849308dc18c942b065508b602a831904910156007805481cb039446d41ab835608b20c0c0070301032628880c88327112c0c9411785ea045a12ec0e711d507ae34581ea84870c14228423f88e61bf201cc5cd007108e636f825c83bb144c161419381aa22fa08bc2ff047d00b6023802c806300c47d1405f8ec2162c483405989be138400c4055866e09c4137833300b201541fd405980b2002c0c986ce80ab0ccc138826f04861b3c0b0940304d607742ca86290c5a189448c86a323e20a54170805f07f2128408b842b00aa06c62e784190b3901563ba81b100aa483a116cac515a60c3453f41eb86c208f489341b5a2c22cfa0d5c1ab061e2dfa0d5cb71062e331a047c1b5011e146a0cfc0212851060689b8984825b195c655412b882a368a093c315260a059a091c0a7002904860a7814d1a89045627185910d9d041e45088a2820b0c440f641038bb6227a073c0e7061e0c2c5ee40e7971e0c5c6ac40c189d60d8c92585f1275204e205cc119023a11b40798646803f0d1400f403fa68e41cc01f83b4816310343568039080d026e28c91c0807f03dc19892c9031600fa029c14d09fd01362688106807f00fc7854035874e00d201fc16b2055005600a803f0182422a01fc015007e3e9c05c8f51017e43c421690f4807f4d1c00a8f5101860cdc8684015833e0054284805121e63b5428590f1007e0dfc1c2812b016100fe02890f3002a142c878920921ea1434845803f12261424816804d07ea102c20690ef095e014c1b7836b0e36153c1a090ed07ae08b4388818b0bd2049c832405380a200fc48990f3205a026c7f980e5024600ac01d878f0f1a1c7c3d48103020a130402990e5059e1bfa026c03f205a491c0c0401580a200fc48980e7007e013400a4053866a014a026c33500a623ca00ac0e7002a0144879803f205a026c7f98123005600ec02690e500a243cc01f902d01363fcc09184bf0f521eac393871f0ece0b1ca17401580a243cc01f902d01363fcc0728123071e0e2c1c98385024243c487690f721de005413390e5025a0454394871f0356481c3c241aba79e1f641eb883c825b00fc8168ed5057a06ac86340e781ce0144879803f205a026c7f980e502463b548f18103071e0e2c1c9838502421c7487890ed21ee43bc99e872708121d9c0d590c7057a4394069826711e5039e028803f122501460968051007e40b407381eb033f00fca5e405381364d1c02941279daa491c9d1840d0d59026e096812721e204f4915812d024e026c8784127807e40b40c090f508f600fc489812d027a0b5c0cf80cf1f4e120c876852f1ea200fc816847b21e6049c11c42d7807e40b4096847b21e6049c24190ed041213ac4898fa727ce08e47a8425f8a2e48aa11cc0b90a160ff44a1418183164192098c091003104b601f902d01cf061484540c98262032432940c1818208e47a840cd898e148a01fc03f2116530c0c0906524d20bca01fd2c9007e039c7f9934704bd00fe06690f100063e9c05f803f21e63fcc096802b019a43c41c7850b2606124c19a833721ca00bc0f7804c84bf22ec12f40e7807e4c0c24990f3019a43c41c7850b1fe603c407390648257102c87740cd813603743fa403f807e014628a90f4807f04dc91592b7094a43bc87883f7070600fc25384931daa477c96480f31fe600ac19b802f01961184876871b0f260cd487280cd025601420f5c0cf0a61033687281e503de07ac86390d1019a42c212fc0f120c908e606480bb21ea43c49dc8fa6835f011ca534121870a0e2c877834521d903360fd824d2719026e28b90f481230b5c9b482b080830d8c02089272971010691e80410d160d8c0488663091a0e9c2e085f127520ec42d084e104aa0064a5b80cd0831024604d809100da019491e85f10d160d8c9d481210b4208e402084e10aad0486a5c92990bb1026e048806d008217c434583632752468491e9121035e0d542ec85a127820fea048c0410be21a2c1b193a9247a448412a94b7268e02440d78359122e176400e809d03464f049f4841481230d8c2f8923d0d164ea412a94b7268e44840df80910f8e0d8c2f8923d0d164ea412a94b70082006404d825f0d8a048212ac3a5086e0062048c5f10d160d8c9d4923d296e4d1c12a87c7012109561b185f1296e4d1c91e87c706c617c4a5b9121037e010434593a9247a0064ae3809b04be010c09086b905460cfa090c5f1296e249c10340418be21a2c1b193a900820d7ca5c834f04aa571c21d4041869611ec27885f10d160d8c9d4923d22420ef41a983a5086e0f7c2d08041003204840868135027a245c9d583570dbe399c1909339014e3b347478ec31d563b2473e8e4503ca0e2c1a84357a24248f41d285f10d160d8c9d48437003204341aa88992342091c1fd435587621b74308873486a7)) (q (ReplayFast.packedGroup 6 0x44c5e78c20821313e46674105a26e31e4183801481a70c7ca9b93650956347c0378036814701ac9168d95246e48b4084406b863a01ac0518d2501a617cc8b540d3863a353c27c8d46814748b405192e10b6a20140b68d1a814748b463080fd0f3a32dc9488327059634ac3ad829c80d70414916806b006e001c051831f25c216d46dd880508b6028427a801506162e6a051c0370a6603f40039291064e034c0518c5317d231ec0a694ea81a7034c5b98cdb057e2fda069c2cb04f254b45d08b9f286a2d22035c0370a6603f400386db2aa617ac303801326f218c42d283a5245a116ca0281b709764a442aa91a50b3e0cc4069864f00d621d405c8986820b48b408294050213363c27c8d84820b03f4370922d0572366c0848c7f029a04145d34109a45a36146dd922d09f2363a082c279122a083c18294dc81ff0b341ef864881fb48b400382bb063a001c07e8b2701fe04240f68105024237ec193813109f23512098c00704f2166c177877d0e662d5400384f9178d042600380fd164e4b842da80e102120c2c5f0800701c203f459392e10b6a04241858bc7100a13d45de41099a8a13d46af88051a6d03fe00380fd164e13e46c140fd800e16ac6dd84ed02a248dc0f68109011a03fc0ac81211a46364c37581b901fa413c41d84668213001c15d40ff800e02345d140e1863e0052048c19704aa492a044cd090122339c04493791a0902462818cf281133424193800f180200bc131874280df0c2c00a405b86ea06b4a6384af268a0a62025c1c103d6006201cc0050096016c01c894f02120b640a4405b800a012c14c832504fa00e431b806700de016c0e383fa80b700140258299045a09f401c86370d1e1b7c2cf83a10736022402d847525921c4c25786aa80b709f402d82b680df012c13e80050072253c1808637105a17a411e863508760e3492c80e100f601bc15982b7037e15040218641053d01be13e80050072253c134830080cf01bc03380910569012e13e80050072012c4a7830101d646d413e80050072012c4a78301264611ec1f94091803206244c1404b80721fdc116827d000a18dc416868f0dbe0acc15a81470032012c997849f02b656042ce404b84fa001401c8637129e0c0434786df009614842378feb26761c4a02dd4330391012e0028039129e09f431b82b50fee0acc0a3801906020c8c41685212b0213ac92c945501c100e602d8005002600e40a082990376031a01cc33300b64b2413e82b104e20c8c347803900960c02044d28107f5016e13e8333056500e613a81a6800b00e400282e080730014192822a800b001402d827d06020224227844108964b9401c91b709e607a2044c03904fa016c18091b7000a0224048922b04be10f40f44089807209f402d8301236e001400c8397095d016e01c827d0d1e087402d820104ea07140f1405b84fa17142de80390262016c06e83350032260cacf405b84fa00e402d809101fd016e2e2827d007216f4347805b02621aa409a8067011104d62e2827d0b7a0874098868f0de2087c0b080050462567c19f93d3026a0adc1098e52826b0aa40d482e282630e94318408984fa04c401cc089043200e417f82d908ba04d409e8718811309f418086df05b2117409e8063011215f2084c27d060249a409a87f281130b6422e8109011102060408293095d009e36f8155043e009a0b0c16105be1fcc09e822c82c30b6c0fe800502c21b3a0fec0dd0459001613e826b224a0e8c13e826b0566051c15b81fd0032037400280ff0dbe139c194825684d70e8c0a0826b04de006407f8441090a4de42ce42258b9e087c10e822484df09f48ac809084d74564116420184021cba0f3c37d2522368a0adc4650c8d055e948922f1039044e63b8ccf0596360a056c1131b09028e160892e810f03742e3405788f6021c00980c704de05040f383372b31004e1978012808b1b74022401382ae09bc19b80a307b205040f38057074e09c446a84d902b6003c056801282af0cbc02a80a3066e147c42d8b27001e09ac13886f507b20fec232833302ae012418984a3095e12c4a6888f325020d1432c931f0169055e05183370a3e003c1fd846504de09c40ab946b11c1056e26684c900ad028e19b826b04e2028c96483788147028c19b941b11dd028e19b80a30e324b2419b832f02d1028e16b826b04e24ef40579111003a006c04180a302b6247216bc337010e002a147c28f1b4a13d46d0428f89f6248a133c7f303b30a3414a41cb89120a3c958919b0396076441e831904cd0a3e2448daf098e14641479305107a4a9c07b428f90de51a40d941cb89120b5c11b82f3028a0cdc01792b1233648ac1b381d906da0fac381883d0d160cec0e590e91ff20a3c7ae42f388a6136c170c32507f50b5e244868702a20db4003836684cf056407b41f79792140c5df4197a47a0d8c2f8924b07e20e949964173963e00dc59040b3a756099a052c4eb018e0b5c59080a501662be427d9379160d02ce00787d0814b0b5c54484f1163e13ac06380a5163a19c496888090f76202c3e185e516422c6c0598b0702e62be4193819703ee106a0b9d48302e654e2059d173016605ce2b4923d162d029627882d7163e2c84275869f0d022a2406383272856106c58d85fd04c605cc052802f0d061b1c19e941706724b1c14a405d80ba) (ReplayFast.packedGroup 6 0x1c192898f00a6255a054c32502b60052034c4c700d1021604282dc8027004c13940a381262b5413d814d041a024a04dc163041e49444018457012b46ec56a4085810a2b540428a97029a058c0518b3b02de025459f867124a2200c22b809a812b024c1078085029a179404a8ad50cee2cc2051c08502c605349ae808502c62a5c401845715aa026e049820f2375025610a890f0835021604284390886024c281929116322a24186843e80c304542a44023887a008a02ac09500aa0b74030816e80ab50ac04d8b310bba024c051841b02de0b6c743929d2856160459a85690c16124c02a880b237a1f8c2a280ab1609028e10a93510529026ea158ad500aa024c33f890f0b16536420d86c91d0e2cd41628151179d0256a15814c81271fe4573922f04210216281817280f31a3c0e64075850209fc0548345044101a6089829680b700540828053a7f620f2028c2152189008e07f805a803f13e47084007800e01a409e801f033a139a00fc47b000e035406e847f07d6120406d801f047e1c0c77382a50d6200541148a8317060c3c090401f89b610c2003c76f09b61dbc28a8519000e11fc00f83eb0e06008c57780b715e9008e003898f027a0cdc3b785190c6e145404780072522469419283730c0e028c0ff833105ba4d7c08780230136140c2838af8803f001c3b7847f0a2a146400f8051261e0aac57b850315f1007e1cc801f06f60ddc437934712125074307866c80a34d1c20a4035851e1402006c22700ea0252003c76f0a2a146419b8007001a11fc03c400d827a0cc419b80070a2a146426c801908fe0faca3483e927f625bc3d9800d054e0c0401a80b704d900d60738050801b1454198813d066e001c28c833509b2006423f83eb28d225bc437935f0365001e003847b02921dba003c331027a14c4043833505e211fc26c8019010a18dc01a81ff001a021c02980ad000d014e19291a5064e05649af803f014e055c7d28868801b21dc00681f7064a46940ac805326be029c8314085827a14c417884d9003211fc0438331010a07fc0c08188801b024c00682231e9d062638182291741060605b870304522e9a042c2f1010e204c29884d905e2021c0c0837125220c9c0429300830306040ab8370830306040f382a0830336942818da080f30fac03c84c282f3223498280f68293508c9828520825304c42818148809f013c14682d5097a04a20b8c3e50229022e10d808a800f001c10b416f800e08da093c007024d05b600395cc82c7001c2b04161800e06aa073c00701cd029e00380a68023001c0084103800e040a0adc0070bb50556003825c82a3001c72d414d800e2d020a5c007189d05260038dda828f001c6de4135800e38d2098c0071bf9048e00383208243001c5d24115800e13ca089c00705f60c9419883350222048a084c4470c0e1ecc10191a8804b3e2401281590212052c0b781711eca09a47794109a5920422012cf89004a3df4964892c80730c6401c41098f0e20a2082c30312be232a052c115014903fe142919106ea075207ecb8116f2140c2828b77245e2dd2059c68b016503d69d5937314a102c6058825a81db03b49eb871281d303fc39240e19c262f7a069c331002902ce89083590165023e290851b105a170c0a2808e814b164c0ca40a3840a0dcc99240a189d610cca9140338dce1ba431e863f0b4e00cc177408d874a037400c4089898e02da03fc03f0b7e4112037c1fb046a08bc361857d0c560f6c0de406b800e0294279403792aa19aa003c03700d6001c2f7916b0131001e18e806b006e2b9c07e806f052a01fc0038a97166206d413c830505921c0203fc07f006e01aca02809880ff01ac01b8b3a80df36ec01b809900d701ac044806f006e01ac1de831d1a9e1a1c6f6807f1c22554c2f580131946552c5e9881b0492090c10783871c121dec2fb80e880ff01bc01b8ded063a353c0358bd3070e05e42fc85fb1ba6383c6d88465050901be037803700d60ef418e83a902b24c14a11826080df01ac0468037063a0ea40ac806f1206252c23d866a80df0cc4a8f806f006e1fba037c06b011a00dc18e809300de10a41d4815920da10b478f406f806e13e46ff4037800e028c01b80a109f200dc037806b063a01fc65e8b7901260c2c070824918b101fe035808d000e13b4050806f2522034c03f806b011a13b429983bd063a001c082859901ea10a48838417085a05649158162820b0c9c94880fd2aa61554181810481eb01fc07a806a81a703f42b485730ada034c6fa40f58e2a2f1203fc06b0d0e01bc18e8b8901260c9c14e808d09da34f41de80fd252234ac2b681d1288a1f343cb87c1225653546938c670c220c7c0ef807f03023d02037c31d01ea00dc18f84ab2a6e01bc69f40f5806e028c035831d000e06dc07a8cbd050e2de207ac0a3000e0c9c94881b701ea44dc181806b063a03f4369810518ce34ac14e8b8905960744962823b0ad2034c6a141058e2a2d945e187db169903d60518007036e01ac18e8d3f0e2a1d0a051c06b006e0226276808c80d70c7403580a3245a0222069c0131d89022601b80891a3e48dc68e84f91a35022606980fd020a1a1c0848c790e86090c3bc91c902261bbc2da8805011203d422d411381a6041408484ed1afa13e46c341098606001c91b81b725220c9c08484f91afe))) (q (q (ReplayFast.packedGroup 6 0x140c01a8d5b1a92010e0348d34806b00f418b832517bd002601e907725ee366c0048e1e804337fc1928d43004200f41878b1a8043008440184571636350c01e854b19e900b623c81cc804300f483b92f71be200246c0401d80060cfa004c009008600b4890923d03fe0d8c00e84eb1b5e122426d84dd107204e41a3401d80920ec40219121247a07fc020860f0041002600482c7001248f489081ff003a168430783b10086008601e876b0dbe015c055401d801248f42bf8040801300b401a9121247a07fc0218021005a259c2759121247a07fc1b185a1003a00240a0817a803b13ac890923d03fe070c00e836301660d1c455844901390086021802d224248f40ff80350386008492e84ef28c1015e4438309061a2daa024c02d0069010e02184eb005a00d4020804309d64a4400f4043a24206fc91e81ff06c617c402484550912198c2348043074e011c92583f101b201f402c8019107213748aa8458809344840df923d03fe1a2c085810d008e0304048402da24248f40ff83630be21a2c02b86df005a09f40df81c7048e01042d088390c8a0bac1d2930b044a088415681af00f60c02016c0570dbe119491e83630d1600b435193c12476149c09f917c805b015c2329121247a07fc1b1868b00ce123401686a912ce1682016c36308ca1a2c033848d00921b7c91e925704721c4c259806d0506081c2ad802c80cf1b7c2329121247a07fc34588390d524a1c389405780ce48f4890868b06c6493402b806f0972041c1228569007a08cc66d406f88ca123400f86dd0d4e03b2033c05706c61a2c35184cb27821cf4940405788ca0d8c890805700ce1a8c37d93c080cf01bc890923d03fe0d8c34585a105d60ab4033406f80ae448423286a90546019e0aa801480af493436e80570f2a384202bc49306c60ef402083750a9e3b6c1a18ed6809f019c046403d826204a42828135245e051a009c1030029003e22e832a8007015c01e800f065e0ccc0018757003a1b0496487f32851000e19b832f002a034c00980570006003c199804f25920cac1338fd8809f061c037400380de000c01e805701de004c069832f002a0ccc19b92c901120d6c0398e991d6a397c77180bb03ca013a044c13b23be027c0cf407380ae4b24037833700e6061c7ec4073866e015c96480d3065e01bc1288097007a07ec19983d501de004c0398187212501ce00a828d25920d6c0018073009e07940fa404f851a013c3f8407380560d6c83f808903ca1504039908c812f02ec05f858f07c24242037c03d00ae03bc0fd801301a60cbc00a800f06660cdc7c58e551f3204bc0f2806f06464b241ea8f67051a02d47d980970b1e03143ef40b58d160732037c0d3007a015c0778f9903ca0cdc7c5812f1caa07ec009832f002a003c199806f25920cac1ea8f670fe60a34a1480970042477c7d9406f8b1e01bc3ef40978056000c3b88fb70a823ea4039c38b0fe1015e01e81fb01c6015c7368073066e095a039c0d104e602bc05a801d12e5015e0c280e301aa0cdc0698975007a07ec1998e9901b6015c068827300e6025c2f480b4812f034419b921f22b650b4144907f003a06840e982d080e7079406e915b20fd015e19b803d01a6015c0f2931920fd015e19b8f2b0052163c02b90911f1601cc01d803d0026034c197801501ca3f6406f9097012e0e3c1c4909308fe423204bc0290e164f1438b8289012e0f4484640df866e4244795858f0052034c199856907220b4c3ac847b2129015e01d803d03f6004c069832f002a0ccc19b80df282e09cc84b81f101ca3f6402b90930eb20e4c16940e3866e093c12b406fa82e01ba06ac33701aa108a06ec1f103ca425c83f857b03e5036e07788e4807b0cbc19b803d0666036c15882af04fe542406e92c911c90376197833301b60ac413e81610029036e0698337007a41f419780150516004c14a403d8026034c1978015007a0a2c14a8013065e00540078333056209f40b140d784fa0ac2062ce55065609441f0403d81ba036c84e80d30822003c19580e304e200f47ca80c5066e00e40698013065e005496480d6807b185c01e8ea704ca444406a824b015e41441fa8f392166006c0be8029203e4c348ef90b481c7038c0738f9501a209940579051003605f408c901e81cf060c80f91b702fe414206dc32f049a1dcc073933f04ca036a073c32f049a0ccc0ed8015001e054206ec24f01b7061c7ca40d783b23f82062c183203d004e1978337018a05940b4801501ae003c197929902da0c8c180801304fa25ba062c0c5066e0994964825681ab093c9de40d386660cdc84281e1030e09947d140c5866e0cbc200941b02d102de94891a50b4102b61fd82c30b3902ae0918014814f0cc400a803fa68e0c0c01f820902c900fe0539347007e08240c58f1e807f075c00082090a120cdc053803b005205ac01f8517066a417483680c5005e41c409981ef093224c2054d451015d029e964934704123c340b5900a811f006c0574089a10a424c3b8909680a701ac42d401f803e37fa003c3310151000628a8053098e001c0428001015602240ac817901ee4d1c13640018a2a131c0038053010a072c23e84d9032a067428c8337028a023c31b858506920564ac083310002029c093816702124c3c13640ab80a6131c04280e701a5014e26383310a2a) (ReplayFast.packedGroup 6 0x14414a8029166a00842b4806d16621cec54b402980322b5402a8051052a09dc001807f16622a5c03288228043006402a90c50032000c019805500a22c8400c8a9700221794105880b0bfe2484582804315e9006600c8325152e0c8c20d8263000600ba00cc0190145006e00c814c801705640054019864a004e0ac8006801b01a40338018800f002c009816f008a002c198833500260cdc003801b031606347b9802f205200549a38f0d02d60084750800c80270c940058335066200a422e80128053006c0c5818d25923dcc964800b0662001c192819d000200b40539309131d008619281130109006e0058331066a0cdc003819d0336000428480210cbe41c482e802f0036146c01592c9201600ec0c784991f024d1c0168f1f02de00a4061804f01f241d2015c01520ba0acc7e5895703b1006e0058337066a001c19880210cbe193c0cd81dd006a006c32f800b06620cd4003819d03360004016816f056600ac0538084805b0c8c054402b86620cd49af80451275006e836905d002a006c0058f81031e0ff480592c9260602e425482b31f9610541468c8a804341cc0058331002a00840058337000e077401a802f20da032c1988015000241c40ce819b0a1200b40154035a0da027c017402da59211d480582e90ba2063c042803f1f0100ae19a905d066e00bc0f78331055e3f2c75f8045005641ac328900a804305bc00ec3250205006e74286df0dba0ea2005c6bd000e0a5c005861b001600b438c400b834a006c005800703ba0af200dc00b019a001a005c00700160a4429a400b8016001c95b82988017002c0b7801d000e077429a400b800e002c00d851d268e1d04042827d016216f4ac3401d8646008200dc00b0d1e073429a400b82ba001c03c800a800f011c00e803d000e006c01a92c9006e014c1fd811502de1a3c23286d109d205c41e9807501160caa029c047022a006c01a801d02de1a3c003803d25920fec2ce84650da213a425683e300ea020c1294037803600d400e816f000e00f4964868f039e057a00dc0350036001c96480370c3604540298641018e0f5c0dd40538cba00d400e816f0d1e006c00392c902e225e201bc007006a006c96493470cd6014c0634035803a05bc3478007007a073200ec32507f60c942ce801d008e01ac01e8007005a045400d92c9129a1194142895b00e60cb48eb8037006a066490d40478036196a00ec32507f601c400d933f064a001c01e92c9003a499c0798077008e3ac42e88079038e4c2c0e493ed265648f408a40478602543c94c82cd0131007600e801b800e4ac48cd813705da230400d83250662046407983010b8a06c200dc007026e00f40b7868f00361974232811a8037001c01e813705da4ac48cd88c1003605ba022c3350662044200dc0450d1e4b241fd859d00f21054957848d023212a408a801b00e9011634780b8807b1b7c331816f008e00f41e386dd0b3a011c2058047083e1b74331865901320fec256804500860be41ee847b01d1011e36e85cb0b821b7c0038241084239fc1fd859d09260fd44848413094a3a041768e6f01920ef4022c1151dcd00f6347922b010e043424680450915001e0ae800702de011c01e922b010e04340a182b3233a04b4022c3d7022900f60ae919b066e4ac401e80b3008a15e403e83fa808b01bc94880ac807b05740238335066e0274019809123364ac4003816f007a075c022805700c101160408045065500f6159805f0ec2197c05b80490079011e198815c807b0204195400782ba0b8400185792562466c19a8331267e001c04680870a62023c07d845d00c2245c0238097007a02ca047c47b0a9102361708331000615e4232950526120c04046813d0ede48ac04e808f016502362328961022d001e1988323019e075c29880af28a20cd422e919d000e01aa031c00300c501f603e84d70119009e7f59433004e167205ad14f2ac6018a059c4c5031622b2002c2f7000902ae9a3803f0801027e1ff803280f701ec0424055810a1a8c02a408d864a05ba032c2c5013d009600180650119008e30b80248013008c004405180a2002202ac055001100e601c8008814303d4004401f803e0022002c0050011009e0138008808b0114004404b8096002204fc2e50011017e02f8008813b253c004409783260022048c82d0011023e30b81a2811b1ecc00440898c660022040d1a7001101fea6c800880fb50ac004407ba6f20022039cf63001101be30b85a080db162c00440698b0a0022033c58300110196304800880b3181400440578bda0022024c5e90011010e21a8008807b185c2d140358c2e1662019c637001100960128493064a00240a588f70066313401a8509187a1414616834d2a2e30940ba8c44806b30fc27c8c3c806701dc012c325187a140c6184021823a047c032808e803f0c6400240118b620532004c02100662cec0a785031bba007c263803d077a00240c8818700220a6403f802503f24b240404009807a0ef401980350012008459d814f101a1ccc0708176807b00cc01085031bba14146df801f0142366a00fc01f0067010c0108153006a00f40198495100500d6024803d006a0c3c173805700d2021202bc03d006a0c3c1678020809300f401a830f167500d601a8b3b0087008428184f900860c946a44043864a010a01ac02109f2)) (q (ReplayFast.packedGroup 4 0x14bc96480010662000c19280072562466ca2080b5245603ac0e28017000e00440248026802f04542f880168023204c056806e801b0c8c19a8325001e001c9589441038500060038011033a066c19a80010d9e09640068323274603c41988325009a3faca20959b27d20494ab1801903ba04aa00cc05b0011004617e82e10dbe091a006c001066a0294367400980360064004807b064a002601080090032009459a8b3f0ce2000c03f8b310bba4a744018457001a024c54b816d041e0252006c80b0e1e0064001807f1662031c02c8b21152e01ac0068319003e00e4480809101124c12006ca970032000c03f8b31052a06e427a90b716261aa405040098032009459a8021167e000c03f8b31152e0024006829502060044404875d00b90036001801f007200cc0cd819d0019002600c8025166a02140048100804b008459f86930a9e2c8454b85e500522cc4ad3873b052a1a3c01280c700d613d42a883ab017a2c4a012ca9700522cc40108529167e2c8400c802b0836180401a8b05004a2bd41d6802c806b180454b8029166200842948b3f16420ebc016c8350f9a511456a402b8646004a014ca970bca008459f85290a9e19c459080290646106c37186010416202c14d85ff15ea01045824029952e008459f86710136024a010c01900aa) (ReplayFast.packedGroup 2 0x90002002c00382f7002a018c93480ab04ad00060098331066a000406b801d002900061918001000e51040ce819b06620cd41928015001a000c00781028007000c05a80050096566c019400d866a000c1919319005e001c07893a30046098c3fd80fd031e00c2000c00d027a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27069 : (runProg 6 (evenMask 217) (s27069,get4 s27069 0) p27069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27069 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,Z7176,(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),Z4613,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u47 Z1995 47),(R Z5216 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2819 53),(R (R Z5836 u63 63) u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4133 u86 86),(R (R Z7433 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),(R (R Z4754 u78 78) u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2178 106),Z5364,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6276,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z461,Z4257,(R (R (R Z7829 u46 46) u64 64) u128 128),Z461⟩,⟨Z1498,(R Z4856 u78 78),Z1498,Z1498⟩,⟨(R u47 Z2412 47),(R Z5492 u91 91),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3331,Z6743,Z3331,Z3331⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4392 u109 109),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u4 Z1822 4),(R (R (R Z5101 u63 63) u86 86) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2697,(R Z5683 u109 109),Z2697,Z2697⟩,⟨Z3613,(R (R Z6931 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3980 u78 78) u86 86),(R (R Z7226 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z4642 u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2032,(R Z5250 u109 109),Z2032,Z2032⟩,⟨(R Z2883 u64 64),Z5860,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4166 u86 86),Z7504,(R (R Z279 u78 78) u86 86)⟩,⟨Z1317,(R Z4775 u78 78),Z1317,Z1317⟩,⟨Z2219,Z5401,Z2219,Z2219⟩,⟨(R u121 Z3027 121),Z6362,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z546,Z4289,Z546,Z546⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R (R Z4882 u63 63) u78 78) u109 109),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2504 u111 111) u128 128),Z5528,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3415,Z6779,Z3415,Z3415⟩⟩,⟨⟨Z811,(R Z4418 u63 63),Z811,Z811⟩,⟨(R u68 Z1860 68),(R Z5134 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2717,Z5721,Z2717,Z2717⟩,⟨Z3684,Z6990,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4008 u78 78),Z7301,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1151 u31 31),Z4681,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2066,Z5301,Z2066,Z2066⟩,⟨(R u57 Z2920 57),Z5974,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4190,(R (R Z7587 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1364 u31 31),(R Z4797 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2266 u42 42),(R Z5425 u91 91),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3093,Z6494,Z3093,Z3093⟩⟩,⟨⟨(R u68 Z587 68),(R Z4312 u63 63),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1659,(R (R Z4903 u63 63) u78 78),Z1659,Z1659⟩,⟨Z2602,(R Z5561 u109 109),Z2602,Z2602⟩,⟨Z3528,Z6816,Z3528,Z3528⟩⟩,⟨⟨Z905,(R Z4509 u63 63),Z905,Z905⟩,⟨Z1937,(R (R Z5166 u86 86) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2743 117),Z5750,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3776,Z7057,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4041 u78 78),Z7356,(R u68 Z166 68)⟩,⟨Z1185,(R Z4706 u63 63),Z1185,Z1185⟩,⟨(R u57 Z2100 57),Z5328,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2939 121),Z6170,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z384,Z4226,(R (R Z7687 u64 64) u128 128),Z384⟩,⟨(R u96 Z1438 96),(R Z4822 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2284 106),(R (R Z5463 u63 63) u91 91),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3158,(R (R Z6686 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z653,(R Z4358 u91 91),Z653,Z653⟩,⟨(R u106 Z1752 106),(R Z5077 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2659,(R Z5586 u63 63),Z2659,Z2659⟩,⟨Z3570,Z6885,Z3570,Z3570⟩⟩,⟨⟨Z970,Z4540,Z970,Z970⟩,⟨Z1966,(R (R Z5191 u63 63) u86 86),Z1966,Z1966⟩,⟨(R u53 Z2760 53),(R Z5816 u63 63),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3809,(R (R Z7094 u64 64) u128 128),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,Z7186,(R u1 Z16 1)⟩,⟨Z1023,(R Z4619 u63 63),Z1023,Z1023⟩,⟨Z2009,(R (R Z5221 u63 63) u91 91),Z2009,Z2009⟩,⟨(R u117 Z2835 117),(R Z5842 u63 63),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4142 u86 86),(R Z7449 u46 46),(R u65 Z219 65)⟩,⟨Z1288,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1288,Z1288⟩,⟨(R u106 Z2184 106),Z5371,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2979 121),Z6302,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z469,Z4266,(R (R (R Z7845 u46 46) u64 64) u128 128),Z469⟩,⟨Z1507,(R Z4869 u78 78),Z1507,Z1507⟩,⟨Z2454,(R (R Z5498 u63 63) u91 91),Z2454,Z2454⟩,⟨Z3341,Z6749,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z716 15),Z4398,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1831 4),(R (R Z5107 u86 86) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z5688,Z2701,Z2701⟩,⟨Z3639,(R Z6942 u46 46),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3986 u78 78),(R (R Z7247 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R (R Z4648 u63 63) u109 109),Z1093,Z1093⟩,⟨Z2044,Z5265,Z2044,Z2044⟩,⟨Z2898,(R Z5865 u63 63),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z301 15),(R Z4173 u86 86),Z7512,(R u15 Z301 15)⟩,⟨Z1328,(R Z4780 u78 78),Z1328,Z1328⟩,⟨Z2230,Z5406,Z2230,Z2230⟩,⟨(R u121 Z3039 121),Z6410,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4294,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 Z1594 95),(R Z4887 u78 78),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5535,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z6789 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4482 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5139 u86 86),Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R (R Z5731 u63 63) u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3725,(R (R Z7015 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4018 u78 78) u109 109),(R (R Z7306 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u95 Z1157 95),Z4686,(R u95 Z1157 95),(R u95 Z1157 95)⟩,⟨Z2071,(R Z5309 u63 63),Z2071,Z2071⟩,⟨(R u57 Z2927 57),Z6040,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4196 u91 91),(R (R Z7626 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1397,(R (R Z4804 u78 78) u91 91),Z1397,Z1397⟩,⟨(R u106 Z2270 106),(R (R Z5430 u63 63) u91 91),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3100 u128 128),Z6540,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z595,(R Z4325 u91 91),Z595,Z595⟩,⟨(R u65 Z1700 65),(R Z5061 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z5568,Z2609,Z2609⟩,⟨Z3534,Z6829,Z3534,Z3534⟩⟩,⟨⟨(R Z915 u86 86),Z4518,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1948 u46 46),(R (R (R Z5171 u63 63) u86 86) u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),(R Z5794 u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3783,(R Z7064 u46 46),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4046 u63 63) u78 78),(R Z7379 u46 46),(R u68 Z170 68)⟩,⟨(R Z1208 u32 32),(R Z4718 u63 63),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5333,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2943 121),Z6194,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4234,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1469 u31 31),(R Z4838 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2320 u46 46),(R Z5477 u91 91),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z6710 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z658,(R Z4364 u91 91),Z658,Z658⟩,⟨Z1782,(R Z5082 u86 86),Z1782,Z1782⟩,⟨Z2666,Z5658,Z2666,Z2666⟩,⟨Z3579,Z6902,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z982 4),Z4546,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1971,Z5196,Z1971,Z1971⟩,⟨(R u117 Z2780 117),(R Z5820 u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3828,Z7122,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,Z7196,(R u65 Z22 65)⟩,⟨(R u53 Z1033 53),(R Z4626 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2022,(R Z5227 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2846 117),(R Z5849 u63 63),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z243,(R Z4156 u86 86),(R (R Z7478 u64 64) u128 128),Z243⟩,⟨Z1305,(R (R Z4764 u78 78) u86 86),Z1305,Z1305⟩,⟨(R u106 Z2188 106),(R Z5389 u63 63),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2999,Z6326,Z2999,Z2999⟩⟩,⟨⟨Z493,Z4277,Z493,Z493⟩,⟨Z1517,(R Z4874 u78 78),Z1517,Z1517⟩,⟨Z2472,(R Z5506 u91 91),Z2472,Z2472⟩,⟨Z3355,Z6765,Z3355,Z3355⟩⟩,⟨⟨Z758,Z4406,Z758,Z758⟩,⟨(R u4 Z1837 4),(R Z5112 u86 86),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z5694,Z2706,Z2706⟩,⟨Z3647,Z6953,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3992 u78 78) u91 91),(R (R Z7282 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1100,Z4658,Z1100,Z1100⟩,⟨Z2055,(R Z5284 u63 63),Z2055,Z2055⟩,⟨(R Z2907 u128 128),Z5869,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4180 u86 86),(R (R Z7530 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1336,(R (R Z4784 u78 78) u91 91),Z1336,Z1336⟩,⟨(R Z2238 u111 111),(R Z5414 u63 63),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3073 u64 64),Z6430,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4302,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R (R Z4893 u63 63) u78 78),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5541 u63 63),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3455,Z6796,Z3455,Z3455⟩⟩,⟨⟨Z859,Z4489,Z859,Z859⟩,⟨(R u117 Z1900 117),(R Z5144 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),(R Z5737 u63 63),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3733,(R (R Z7026 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4026 u78 78),(R (R Z7319 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u95 Z1164 95),(R Z4692 u63 63),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨Z2077,(R Z5313 u91 91),Z2077,Z2077⟩,⟨(R u121 Z2931 121),Z6077,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4205,(R (R Z7651 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R Z1415 u32 32),(R (R Z4810 u78 78) u91 91),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2274,(R Z5447 u91 91),Z2274,Z2274⟩,⟨(R Z3104 u128 128),Z6562,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z609,(R (R Z4338 u91 91) u109 109),Z609,Z609⟩,⟨Z1735,(R Z5067 u86 86),Z1735,Z1735⟩,⟨Z2623,Z5573,Z2623,Z2623⟩,⟨Z3540,(R (R Z6847 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z935,(R Z4524 u109 109),Z935,Z935⟩,⟨Z1954,(R Z5176 u86 86),Z1954,Z1954⟩,⟨(R u117 Z2752 117),Z5800,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3789,Z7072,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4122 u86 86),(R (R Z7391 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u96 Z1228 96),(R Z4726 u63 63),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2164 106),(R Z5339 u63 63),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2947 57),Z6238,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4245,(R (R Z7758 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1473 u31 31),(R Z4846 u78 78),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u106 Z2391 106),(R (R Z5481 u91 91) u109 109),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3206 u128 128),Z6725,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z666,(R (R Z4368 u63 63) u91 91),Z666,Z666⟩,⟨Z1796,(R (R Z5088 u86 86) u91 91),Z1796,Z1796⟩,⟨Z2671,Z5673,Z2671,Z2671⟩,⟨Z3585,(R Z6913 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z990 4),(R Z4552 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z5205,Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R Z5824 u109 109),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3837,(R Z7133 u46 46),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3966,(R (R Z7201 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z4634 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2027 u111 111),Z5232,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2869,Z5855,Z2869,Z2869⟩⟩,⟨⟨Z251,(R Z4161 u86 86),Z7491,Z251⟩,⟨Z1311,(R Z4768 u78 78),Z1311,Z1311⟩,⟨(R u47 Z2196 47),(R (R Z5396 u63 63) u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3013 57),(R (R Z6348 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4284 u109 109),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1527 96),(R (R Z4878 u78 78) u109 109),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2498,Z5523,Z2498,Z2498⟩,⟨Z3375,Z6773,Z3375,Z3375⟩⟩,⟨⟨(R Z784 u32 32),Z4413,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1853 68),(R Z5129 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2713,(R Z5701 u63 63),Z2713,Z2713⟩,⟨Z3674,(R (R Z6970 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4001 u78 78),Z7293,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1130,Z4674,Z1130,Z1130⟩,⟨Z2061,(R Z5289 u109 109),Z2061,Z2061⟩,⟨(R Z2911 u128 128),Z5962,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4186 u63 63) u86 86),(R (R Z7566 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1340,(R (R Z4791 u78 78) u109 109),Z1340,Z1340⟩,⟨Z2242,(R Z5420 u91 91),Z2242,Z2242⟩,⟨Z3086,Z6469,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z580 68),Z4308,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1643 96),(R Z4899 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2582,Z5557,Z2582,Z2582⟩,⟨Z3491,(R (R Z6805 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨Z882,Z4501,Z882,Z882⟩,⟨(R u117 Z1913 117),(R Z5159 u86 86),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),(R Z5746 u63 63),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3741,Z7037,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4036 u78 78),Z7343,(R u68 Z162 68)⟩,⟨(R u95 Z1172 95),Z4701,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2081,(R (R Z5319 u91 91) u109 109),Z2081,Z2081⟩,⟨(R u121 Z2935 121),Z6114,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4220,(R Z7674 u46 46),(R u68 Z373 68)⟩,⟨(R u96 Z1432 96),(R Z4817 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2279 106),(R Z5458 u91 91),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6650 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4348 u91 91),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1744,(R (R Z5072 u63 63) u86 86),Z1744,Z1744⟩,⟨Z2644,Z5582,Z2644,Z2644⟩,⟨Z3550,(R (R Z6877 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z966,Z4533,Z966,Z966⟩,⟨Z1962,(R (R Z5182 u63 63) u86 86),Z1962,Z1962⟩,⟨(R u53 Z2756 53),Z5811,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3801,(R (R Z7081 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4128 u86 86),Z7400,(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z4732 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),Z5357,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2953 57),Z6253,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4250 u63 63),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1479,(R (R Z4851 u78 78) u109 109),Z1479,Z1479⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z5486 u91 91) u109 109),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R (R Z3258 u111 111) u128 128),Z6733,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),Z4385,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1814,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1814,Z1814⟩,⟨Z2692,Z5678,Z2692,Z2692⟩,⟨Z3593,Z6920,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1006 68),Z4606,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,(R Z5211 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2807 53),(R (R Z5831 u63 63) u109 109),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3860,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3873,Z7180,(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),Z4614,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2000,(R Z5217 u91 91),Z2000,Z2000⟩,⟨(R u53 Z2822 53),(R (R Z5837 u63 63) u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4134 u86 86),Z7434,(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),(R (R Z4756 u78 78) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2180 106),(R Z5365 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2976 121),(R Z6280 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4258,(R (R Z7836 u64 64) u128 128),(R Z462 u42 42)⟩,⟨Z1500,(R Z4857 u78 78),Z1500,Z1500⟩,⟨(R u47 (R u15 Z2414 15) 47),(R (R Z5493 u63 63) u91 91),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3335,(R Z6744 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z710 15),Z4393,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1825 4),(R Z5103 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2698,(R Z5684 u109 109),Z2698,Z2698⟩,⟨Z3620,Z6933,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u78 78),Z7232,(R u65 Z32 65)⟩,⟨Z1087,(R Z4644 u109 109),Z1087,Z1087⟩,⟨Z2033,Z5251,Z2033,Z2033⟩,⟨(R Z2885 u64 64),(R Z5861 u63 63),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4169 u86 86),Z7506,(R (R Z280 u78 78) u86 86)⟩,⟨Z1319,(R (R Z4776 u78 78) u109 109),Z1319,Z1319⟩,⟨Z2223,(R Z5402 u63 63),Z2223,Z2223⟩,⟨(R u121 Z3028 121),Z6364,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4290,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4884 u78 78),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z5529,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3417,Z6782,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),Z4478,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z5135 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2718,(R Z5724 u63 63),Z2718,Z2718⟩,⟨Z3690,(R (R Z6991 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4014 u78 78),Z7302,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1153 u31 31),Z4682,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2067,(R Z5302 u63 63),Z2067,Z2067⟩,⟨(R u57 Z2921 57),Z5986,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4193 u91 91),Z7589,(R u4 Z346 4)⟩,⟨(R Z1367 u31 31),(R (R Z4798 u63 63) u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2267,(R Z5427 u91 91),Z2267,Z2267⟩,⟨Z3094,Z6496,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z589 68),(R Z4314 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1663 1),(R Z5057 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z5562 u109 109),Z2605,Z2605⟩,⟨Z3530,Z6823,Z3530,Z3530⟩⟩,⟨⟨(R Z911 u86 86),(R Z4510 u63 63),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1945 u46 46),(R (R Z5167 u86 86) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),(R Z5751 u63 63),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3778,Z7058,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4042 u78 78),(R Z7358 u46 46),(R u68 Z167 68)⟩,⟨Z1186,(R Z4708 u63 63),Z1186,Z1186⟩,⟨(R u57 Z2102 57),Z5329,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),Z6174,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,Z4227,Z7691,Z387⟩,⟨(R u96 Z1439 96),(R Z4823 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2285,(R (R Z5473 u91 91) u109 109),Z2285,Z2285⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6688 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z654,(R Z4360 u91 91),Z654,Z654⟩,⟨(R u106 Z1755 106),(R Z5079 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2660,Z5654,Z2660,Z2660⟩,⟨Z3574,Z6886,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z976 4),Z4541,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1967,(R (R Z5192 u63 63) u86 86),Z1967,Z1967⟩,⟨(R u53 Z2761 53),(R Z5817 u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3823,Z7112,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R (R Z7187 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),(R Z4620 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,Z5223,Z2010,Z2010⟩,⟨(R u117 Z2836 117),Z5843,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z225,(R Z4144 u86 86),(R (R Z7452 u64 64) u128 128),Z225⟩,⟨Z1299,(R (R Z4761 u78 78) u86 86),Z1299,Z1299⟩,⟨(R u106 Z2185 106),(R Z5372 u63 63),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6306,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4268,(R (R Z7848 u64 64) u128 128),(R u106 Z476 106)⟩,⟨Z1508,(R Z4871 u78 78),Z1508,Z1508⟩,⟨(R u47 Z2459 47),(R (R Z5502 u63 63) u91 91),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3351,(R Z6760 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4400,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u4 Z1833 4),(R Z5108 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,Z5689,Z2703,Z2703⟩,⟨Z3641,(R (R Z6945 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3988 u78 78),(R Z7253 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1097,Z4649,Z1097,Z1097⟩,⟨Z2046,Z5266,Z2046,Z2046⟩,⟨Z2901,Z5866,Z2901,Z2901⟩⟩,⟨⟨Z317,(R Z4174 u86 86),Z7516,Z317⟩,⟨Z1329,(R Z4781 u78 78),Z1329,Z1329⟩,⟨Z2235,(R Z5407 u63 63),Z2235,Z2235⟩,⟨(R Z3050 u91 91),Z6412,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z560 4),Z4297,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R (R Z4888 u63 63) u78 78),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5537,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R (R Z6792 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R Z4484 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1874 53),(R (R Z5140 u86 86) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z5733,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3726,(R Z7018 u46 46),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4021 u78 78),Z7310,(R u4 Z146 4)⟩,⟨Z1158,Z4688,Z1158,Z1158⟩,⟨Z2072,Z5310,Z2072,Z2072⟩,⟨(R u57 Z2928 57),Z6044,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4197,(R (R Z7632 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1398,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1398,Z1398⟩,⟨(R u106 Z2271 106),(R Z5443 u91 91),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3101 u128 128),Z6542,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z599,(R Z4326 u91 91),Z599,Z599⟩,⟨Z1706,(R Z5064 u86 86),Z1706,Z1706⟩,⟨Z2610,Z5569,Z2610,Z2610⟩,⟨Z3536,Z6833,Z3536,Z3536⟩⟩,⟨⟨(R Z916 u86 86),Z4520,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1949 u46 46),(R Z5173 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2749 117),(R (R Z5795 u63 63) u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3784,(R (R Z7067 u64 64) u128 128),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4047 u63 63) u78 78),(R (R Z7382 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u96 Z1217 96),Z4721,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2123 121),Z5334,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),(R (R Z6229 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4238,(R (R Z7732 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1470 u31 31),(R Z4840 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u106 Z2385 106),(R Z5478 u91 91),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3183 u46 46),(R (R Z6712 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z660,(R (R Z4365 u63 63) u91 91),Z660,Z660⟩,⟨Z1787,(R Z5084 u86 86),Z1787,Z1787⟩,⟨Z2667,Z5659,Z2667,Z2667⟩,⟨Z3581,Z6906,Z3581,Z3581⟩⟩,⟨⟨(R u4 Z984 4),Z4548,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1972,(R Z5200 u109 109),Z1972,Z1972⟩,⟨(R u117 Z2781 117),(R Z5821 u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3829,(R Z7124 u46 46),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3902 u86 86),Z7197,(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),(R Z4629 u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z2024 u111 111),Z5228,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2847 117),Z5850,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z248,(R (R Z4157 u86 86) u109 109),(R (R Z7482 u64 64) u128 128),Z248⟩,⟨Z1308,(R (R Z4765 u78 78) u86 86),Z1308,Z1308⟩,⟨Z2189,(R Z5391 u109 109),Z2189,Z2189⟩,⟨(R u57 Z3001 57),(R Z6336 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4280,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1518,(R (R Z4875 u63 63) u78 78),Z1518,Z1518⟩,⟨Z2491,(R (R Z5507 u63 63) u91 91),Z2491,Z2491⟩,⟨Z3357,Z6766,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z4409,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1838 4),(R Z5113 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2707,Z5695,Z2707,Z2707⟩,⟨Z3651,Z6954,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3993 u78 78),(R (R Z7286 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1101,Z4666,Z1101,Z1101⟩,⟨Z2058,(R Z5285 u109 109),Z2058,Z2058⟩,⟨Z2908,(R Z5870 u63 63),Z2908,Z2908⟩⟩,⟨⟨Z330,(R Z4182 u86 86),(R (R Z7556 u64 64) u128 128),Z330⟩,⟨Z1337,(R Z4785 u78 78),Z1337,Z1337⟩,⟨Z2239,(R Z5416 u63 63),Z2239,Z2239⟩,⟨(R Z3074 u64 64),(R (R Z6446 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4303,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4895 u78 78),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2560,Z5554,Z2560,Z2560⟩,⟨Z3456,Z6800,Z3456,Z3456⟩⟩,⟨⟨Z864,Z4490,Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z5145 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),(R Z5742 u63 63),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3737,(R (R Z7030 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4029 u78 78),Z7330,(R u68 Z159 68)⟩,⟨Z1165,Z4693,Z1165,Z1165⟩,⟨Z2078,(R Z5315 u91 91),Z2078,Z2078⟩,⟨(R u121 Z2932 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4206,Z7661,(R u68 Z367 68)⟩,⟨(R Z1419 u32 32),(R (R Z4811 u78 78) u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,(R (R Z5453 u63 63) u91 91),Z2275,Z2275⟩,⟨Z3105,(R (R Z6566 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4340 u91 91) u109 109),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1736 u42 42),(R Z5069 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,Z5574,Z2634,Z2634⟩,⟨Z3543,(R Z6859 u46 46),Z3543,Z3543⟩⟩,⟨⟨Z938,Z4526,Z938,Z938⟩,⟨Z1955,(R (R Z5177 u63 63) u86 86),Z1955,Z1955⟩,⟨Z2753,(R Z5801 u63 63),Z2753,Z2753⟩,⟨Z3792,Z7076,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4124 u86 86),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1231 u86 86),(R Z4727 u63 63),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u106 Z2166 106),Z5352,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2948 57),Z6242,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R (R Z7762 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u95 Z1474 95),(R Z4847 u78 78),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z5482 u91 91) u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3207 u128 128),(R Z6727 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z669,Z4373,Z669,Z669⟩,⟨Z1799,(R (R Z5090 u86 86) u91 91),Z1799,Z1799⟩,⟨Z2677,Z5674,Z2677,Z2677⟩,⟨Z3586,(R (R Z6916 u64 64) u128 128),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z999 68),(R Z4589 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,(R Z5207 u63 63),Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R (R Z5827 u63 63) u109 109),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3854,(R (R Z7136 u64 64) u128 128),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3970 u63 63),Z7202,(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),(R Z4637 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2028 u111 111),Z5233,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2878,(R Z5856 u63 63),Z2878,Z2878⟩⟩,⟨⟨Z258,(R Z4162 u86 86),Z7496,Z258⟩,⟨Z1312,(R (R Z4769 u78 78) u91 91),Z1312,Z1312⟩,⟨Z2198,Z5397,Z2198,Z2198⟩,⟨(R u57 Z3014 57),Z6350,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4285,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1530 96),(R (R Z4879 u78 78) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5524 u109 109),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3376,Z6774,Z3376,Z3376⟩⟩,⟨⟨(R u96 Z803 96),Z4414,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1854 68),(R (R Z5130 u86 86) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2714,(R Z5704 u63 63),Z2714,Z2714⟩,⟨Z3675,Z6976,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4002 u78 78),Z7294,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1132,Z4677,Z1132,Z1132⟩,⟨Z2062,(R Z5290 u109 109),Z2062,Z2062⟩,⟨(R u57 Z2916 57),Z5965,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4187 u63 63) u86 86),Z7576,(R u4 Z339 4)⟩,⟨Z1343,(R Z4792 u78 78),Z1343,Z1343⟩,⟨Z2248,(R Z5422 u91 91),Z2248,Z2248⟩,⟨Z3087,Z6471,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z581 68),(R Z4309 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1644 96),(R (R Z4900 u63 63) u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2583,(R Z5558 u63 63),Z2583,Z2583⟩,⟨Z3496,Z6806,Z3496,Z3496⟩⟩,⟨⟨Z885,Z4502,Z885,Z885⟩,⟨(R Z1919 u109 109),(R Z5161 u86 86),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2740 117),Z5747,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3756,Z7038,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4037 u78 78),(R Z7349 u46 46),(R u68 Z163 68)⟩,⟨(R u95 Z1175 95),Z4702,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2082,(R Z5320 u91 91),Z2082,Z2082⟩,⟨(R u121 Z2936 121),Z6126,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4222 u109 109),(R (R Z7677 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R u96 Z1433 96),(R (R Z4818 u78 78) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2280 106),(R Z5460 u91 91),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6652 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4350 u91 91),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1746 106),(R (R Z5073 u86 86) u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2645,(R Z5583 u63 63),Z2645,Z2645⟩,⟨Z3563,(R Z6879 u46 46),Z3563,Z3563⟩⟩,⟨⟨(R Z967 u91 91),Z4534,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,(R (R Z5186 u63 63) u86 86),Z1963,Z1963⟩,⟨(R u53 Z2757 53),Z5812,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3803,Z7085,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4129 u86 86) u91 91),Z7401,(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R (R Z4751 u78 78) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2175 106),Z5358,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2955 57),Z6254,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z436,(R Z4252 u63 63),(R (R Z7817 u64 64) u128 128),Z436⟩,⟨(R u95 Z1484 95),(R Z4852 u78 78),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u47 Z2406 47),(R (R (R Z5487 u63 63) u91 91) u109 109),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3319,Z6737,Z3319,Z3319⟩⟩,⟨⟨(R Z678 u46 46),Z4388,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1815,(R (R Z5095 u86 86) u91 91),Z1815,Z1815⟩,⟨Z2693,(R Z5679 u63 63),Z2693,Z2693⟩,⟨Z3594,Z6922,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1008 68),Z4608,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u47 Z1985 47),(R Z5213 u91 91),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2809 53),(R Z5832 u109 109),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3861,(R (R Z7172 u64 64) u128 128),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3874,Z7181,(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4617 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2004,(R Z5219 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2833 117),Z5838,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4136 u86 86),(R (R Z7443 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R (R Z4757 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2182 106),Z5366,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2977 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4260,(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z464 u42 42)⟩,⟨Z1505,(R (R Z4858 u63 63) u78 78),Z1505,Z1505⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z5495 u91 91),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3337,(R (R Z6747 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4394,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u4 Z1827 4),(R Z5104 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2699,(R (R Z5686 u63 63) u109 109),Z2699,Z2699⟩,⟨Z3633,Z6935,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3984 u78 78),(R (R Z7237 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z4645 u63 63) u109 109),Z1088,Z1088⟩,⟨Z2038,(R Z5257 u63 63),Z2038,Z2038⟩,⟨Z2892,(R Z5862 u63 63),Z2892,Z2892⟩⟩,⟨⟨Z281,(R Z4170 u86 86),Z7507,Z281⟩,⟨Z1320,(R Z4778 u78 78),Z1320,Z1320⟩,⟨Z2224,Z5403,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R (R Z6398 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4291,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4885 u78 78),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R Z2506 u128 128),(R Z5531 u63 63),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3418,Z6783,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z840 65),Z4480,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1863 68),(R Z5136 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R Z5728 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,(R Z6997 u46 46),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4016 u78 78),(R Z7303 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1154 u31 31),Z4683,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2068,(R Z5306 u63 63),Z2068,Z2068⟩,⟨(R u57 Z2925 57),Z5992,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4194 u91 91),(R Z7593 u46 46),(R u4 Z347 4)⟩,⟨Z1394,(R (R Z4799 u78 78) u91 91),Z1394,Z1394⟩,⟨(R Z2268 u42 42),(R Z5428 u91 91),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3098,(R (R Z6530 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z590 68),(R Z4316 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),(R (R Z5058 u86 86) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,(R Z5563 u109 109),Z2607,Z2607⟩,⟨Z3531,(R Z6825 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R Z913 u86 86),(R Z4511 u63 63),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1946 u46 46),(R (R Z5168 u86 86) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),(R Z5752 u63 63),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3780,Z7062,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4044 u78 78),(R (R Z7361 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1203 u32 32),Z4714,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5331,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2941 121),Z6182,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4230,(R (R Z7696 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R Z1444 u91 91),(R Z4824 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,(R Z5474 u91 91),Z2287,Z2287⟩,⟨(R Z3180 u64 64),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z655,(R Z4361 u91 91),Z655,Z655⟩,⟨Z1761,(R (R Z5080 u86 86) u109 109),Z1761,Z1761⟩,⟨Z2661,Z5656,Z2661,Z2661⟩,⟨Z3575,(R Z6897 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z978 4),Z4542,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1968,(R Z5193 u91 91),Z1968,Z1968⟩,⟨(R u53 Z2762 53),(R Z5818 u109 109),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3826,(R (R Z7117 u64 64) u128 128),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,Z7191,(R u65 Z20 65)⟩,⟨(R u53 Z1030 53),(R Z4621 u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2013,Z5224,Z2013,Z2013⟩,⟨(R u117 Z2843 117),Z5844,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R Z4145 u86 86),(R (R Z7467 u64 64) u128 128),Z228⟩,⟨Z1300,(R (R Z4762 u78 78) u86 86),Z1300,Z1300⟩,⟨(R u106 Z2186 106),Z5386,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2981 121),Z6310,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4269,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u106 Z482 106)⟩,⟨Z1509,(R Z4872 u78 78),Z1509,Z1509⟩,⟨(R u47 Z2461 47),(R Z5504 u91 91),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3352,(R (R Z6763 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4402,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u4 Z1834 4),(R Z5109 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,Z5690,Z2704,Z2704⟩,⟨Z3642,Z6946,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3989 u78 78) u91 91),(R (R Z7256 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z4650,Z1098,Z1098⟩,⟨Z2047,(R Z5267 u63 63),Z2047,Z2047⟩,⟨Z2904,(R Z5867 u63 63),Z2904,Z2904⟩⟩,⟨⟨Z323,(R Z4177 u86 86),(R (R Z7521 u64 64) u128 128),Z323⟩,⟨Z1331,(R Z4782 u78 78),Z1331,Z1331⟩,⟨(R Z2236 u111 111),Z5408,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3052,Z6422,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z561 4),Z4298,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4889 u78 78),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5538,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3451,Z6794,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z851 65),Z4485,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),(R Z5141 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z5734,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3727,(R (R Z7021 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4022 u78 78),Z7315,(R u4 Z147 4)⟩,⟨(R u95 Z1160 95),(R Z4689 u63 63),(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨Z2073,(R Z5311 u63 63),Z2073,Z2073⟩,⟨(R u57 Z2929 57),Z6046,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4198,(R (R Z7642 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1404,(R (R Z4806 u78 78) u91 91),Z1404,Z1404⟩,⟨(R u106 Z2272 106),(R Z5445 u91 91),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3102,Z6552,Z3102,Z3102⟩⟩,⟨⟨(R u15 Z602 15),(R Z4333 u91 91),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1712,(R (R Z5065 u86 86) u109 109),Z1712,Z1712⟩,⟨Z2611,Z5570,Z2611,Z2611⟩,⟨Z3538,(R Z6835 u46 46),Z3538,Z3538⟩⟩,⟨⟨Z917,(R Z4521 u109 109),Z917,Z917⟩,⟨(R Z1950 u46 46),(R Z5174 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2750 117),Z5798,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3786,Z7068,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4048 u63 63) u78 78),(R (R Z7387 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1218,Z4722,Z1218,Z1218⟩,⟨(R u121 Z2125 121),Z5336,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),(R (R Z6232 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4241,(R (R Z7747 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1471 u31 31),(R Z4842 u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2386 106),(R Z5479 u91 91),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3204,Z6715,Z3204,Z3204⟩⟩,⟨⟨Z663,(R (R Z4366 u63 63) u91 91),Z663,Z663⟩,⟨Z1789,(R Z5086 u86 86),Z1789,Z1789⟩,⟨Z2668,(R Z5662 u63 63),Z2668,Z2668⟩,⟨Z3582,Z6907,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z986 4),(R Z4549 u63 63),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,Z5201,Z1973,Z1973⟩,⟨(R u117 Z2782 117),(R (R Z5822 u63 63) u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3830,(R (R Z7127 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3910,(R Z7198 u46 46),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z4632 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2025 u111 111),Z5229,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2848 117),(R Z5851 u63 63),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z249,(R (R Z4158 u86 86) u109 109),(R (R (R Z7485 u46 46) u64 64) u128 128),Z249⟩,⟨Z1309,(R (R Z4766 u78 78) u86 86),Z1309,Z1309⟩,⟨Z2191,(R Z5393 u109 109),Z2191,Z2191⟩,⟨(R u57 Z3002 57),Z6342,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,(R Z4281 u109 109),Z517,Z517⟩,⟨Z1519,(R (R Z4876 u78 78) u109 109),Z1519,Z1519⟩,⟨Z2493,(R (R Z5508 u63 63) u91 91),Z2493,Z2493⟩,⟨Z3359,Z6768,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),Z4410,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1848 68),(R (R Z5114 u63 63) u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2709,(R Z5697 u63 63),Z2709,Z2709⟩,⟨Z3671,(R (R Z6958 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3994 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1102,(R Z4670 u63 63),Z1102,Z1102⟩,⟨Z2059,(R Z5286 u109 109),Z2059,Z2059⟩,⟨(R Z2909 u128 128),(R Z5871 u63 63),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4184 u86 86),(R (R Z7560 u64 64) u128 128),(R Z332 u79 79)⟩,⟨Z1338,(R Z4788 u78 78),Z1338,Z1338⟩,⟨(R Z2240 u111 111),(R Z5417 u63 63),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3075 u64 64),(R (R Z6448 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4305,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4897 u63 63) u78 78),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2576,Z5555,Z2576,Z2576⟩,⟨Z3470,Z6801,Z3470,Z3470⟩⟩,⟨⟨Z875,Z4493,Z875,Z875⟩,⟨(R u117 Z1907 117),(R Z5146 u86 86),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z5744,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3738,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4032 u78 78),(R (R Z7331 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1167,Z4694,Z1167,Z1167⟩,⟨Z2079,(R Z5316 u91 91),Z2079,Z2079⟩,⟨(R u121 Z2933 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4210,(R Z7663 u46 46),(R u68 Z371 68)⟩,⟨(R Z1420 u32 32),(R (R (R Z4812 u63 63) u78 78) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,(R (R Z5456 u91 91) u109 109),Z2276,Z2276⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6568 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4341 u91 91),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1738 u42 42),(R Z5070 u86 86),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2635,(R Z5576 u63 63),Z2635,Z2635⟩,⟨Z3546,Z6872,Z3546,Z3546⟩⟩,⟨⟨Z956,Z4529,Z956,Z956⟩,⟨Z1959,(R Z5178 u86 86),Z1959,Z1959⟩,⟨(R u53 Z2754 53),Z5803,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3797,Z7077,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4125 u86 86),(R (R Z7397 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1235,(R Z4729 u63 63),Z1235,Z1235⟩,⟨(R u106 Z2169 106),Z5354,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2950 57),Z6246,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u95 Z1475 95),(R (R Z4848 u63 63) u78 78),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u47 Z2402 47),(R (R Z5484 u91 91) u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3208 u128 128),(R (R Z6730 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4374,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1808,(R (R Z5091 u86 86) u91 91),Z1808,Z1808⟩,⟨Z2684,Z5676,Z2684,Z2684⟩,⟨Z3589,Z6917,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4592 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1977,(R Z5208 u91 91),Z1977,Z1977⟩,⟨(R Z2805 u86 86),(R Z5828 u109 109),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3858,(R Z7148 u46 46),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3977 u78 78) u86 86),Z7205,(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R Z4638 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2029 u111 111),(R Z5234 u63 63),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2880 u64 64),Z5858,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4164 u86 86),(R (R Z7500 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1313,(R Z4770 u78 78),Z1313,Z1313⟩,⟨(R u47 Z2207 47),Z5399,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3015 57),Z6354,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4286,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1533,(R (R Z4880 u78 78) u109 109),Z1533,Z1533⟩,⟨(R Z2502 u111 111),Z5525,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3412,(R Z6775 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z804 96),Z4416,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1857 68),(R Z5131 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2715,(R Z5706 u63 63),Z2715,Z2715⟩,⟨Z3677,(R (R Z6981 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4005 u78 78),Z7295,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z4678,Z1135,Z1135⟩,⟨Z2064,(R (R Z5291 u63 63) u109 109),Z2064,Z2064⟩,⟨(R u57 Z2917 57),Z5966,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4188 u63 63) u86 86),(R (R Z7577 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1349,(R Z4793 u78 78),Z1349,Z1349⟩,⟨Z2259,(R (R Z5423 u91 91) u109 109),Z2259,Z2259⟩,⟨Z3088,(R (R Z6490 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z583 68),(R Z4310 u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1649 96),(R Z4901 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2585,(R Z5559 u109 109),Z2585,Z2585⟩,⟨Z3498,Z6808,Z3498,Z3498⟩⟩,⟨⟨Z887,Z4506,Z887,Z887⟩,⟨Z1924,(R Z5162 u86 86),Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z5748,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3763,Z7046,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4038 u78 78),(R (R Z7352 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1178,Z4704,Z1178,Z1178⟩,⟨Z2083,(R Z5322 u91 91),Z2083,Z2083⟩,⟨(R u121 Z2937 121),Z6130,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4224 u109 109),(R (R Z7681 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1435,(R Z4819 u78 78),Z1435,Z1435⟩,⟨(R u106 Z2281 106),(R Z5461 u91 91),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4352 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u106 Z1749 106),(R Z5074 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2647,Z5584,Z2647,Z2647⟩,⟨Z3566,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R Z968 u91 91),Z4537,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1964,(R Z5188 u86 86),Z1964,Z1964⟩,⟨(R u53 Z2758 53),(R Z5813 u63 63),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3805,Z7087,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4130 u86 86) u91 91),(R (R Z7410 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R (R Z4752 u78 78) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2176 106),Z5359,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2973 121),Z6256,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z440,(R Z4254 u91 91),(R Z7819 u46 46),Z440⟩,⟨(R u95 Z1485 95),(R Z4854 u78 78),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z5488 u91 91),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3323,Z6738,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z706 15),(R Z4389 u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1816,(R (R Z5096 u86 86) u91 91),Z1816,Z1816⟩,⟨Z2694,(R Z5681 u109 109),Z2694,Z2694⟩,⟨Z3595,(R Z6928 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1010 68),Z4609,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u47 Z1986 47),(R (R Z5214 u91 91) u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2810 53),(R Z5833 u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3862,Z7173,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R Z7184 u46 46),(R u1 Z15 1)⟩,⟨Z1018,(R Z4618 u63 63),Z1018,Z1018⟩,⟨Z2007,(R Z5220 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2834 117),Z5839,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4141 u86 86),Z7447,(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),(R (R Z4759 u78 78) u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2183 106),Z5370,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6294,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4265,(R (R Z7842 u64 64) u128 128),(R Z466 u42 42)⟩,⟨Z1506,(R (R Z4868 u78 78) u109 109),Z1506,Z1506⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5496 u91 91),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3339,Z6748,Z3339,Z3339⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4397,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u4 Z1828 4),(R Z5106 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z5687,Z2700,Z2700⟩,⟨Z3635,Z6941,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3985 u78 78),Z7238,(R u65 Z34 65)⟩,⟨Z1090,(R (R Z4646 u63 63) u109 109),Z1090,Z1090⟩,⟨Z2042,Z5261,Z2042,Z2042⟩,⟨Z2895,Z5864,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z289 15),(R Z4172 u86 86),(R (R Z7511 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1322,(R Z4779 u78 78),Z1322,Z1322⟩,⟨Z2225,Z5404,Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R (R Z6400 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4293,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4886 u78 78),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5534 u109 109),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z6788,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z4481 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1864 68),(R (R Z5137 u63 63) u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R Z5730 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3696,(R (R Z7000 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4017 u78 78) u109 109),Z7305,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1155 u31 31),Z4685,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2070,Z5308,Z2070,Z2070⟩,⟨(R u57 Z2926 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4195 u91 91),(R (R Z7596 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1396,(R (R Z4802 u78 78) u91 91),Z1396,Z1396⟩,⟨(R u106 Z2269 106),(R Z5429 u91 91),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3099 u128 128),(R (R Z6532 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4322 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1698 65),(R Z5059 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R (R Z5565 u63 63) u109 109),Z2608,Z2608⟩,⟨Z3533,(R (R Z6828 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨Z914,(R Z4512 u63 63),Z914,Z914⟩,⟨Z1947,(R (R Z5169 u86 86) u109 109),Z1947,Z1947⟩,⟨(R u117 Z2747 117),(R Z5792 u109 109),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3782,Z7063,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4045 u63 63) u78 78),(R Z7373 u46 46),(R u68 Z169 68)⟩,⟨(R Z1207 u32 32),(R Z4717 u63 63),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5332 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2942 121),Z6184,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4233,(R (R Z7726 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1447,(R (R Z4825 u63 63) u78 78),Z1447,Z1447⟩,⟨Z2293,(R Z5475 u91 91),Z2293,Z2293⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z657,(R Z4362 u91 91),Z657,Z657⟩,⟨Z1765,(R Z5081 u86 86),Z1765,Z1765⟩,⟨Z2665,Z5657,Z2665,Z2665⟩,⟨Z3577,(R (R Z6900 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z980 4),Z4545,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1970,Z5194,Z1970,Z1970⟩,⟨(R u53 Z2763 53),(R Z5819 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3827,Z7118,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,Z7194,(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),(R Z4625 u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2016,Z5226,Z2016,Z2016⟩,⟨(R u117 Z2844 117),(R Z5846 u63 63),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z242,(R Z4146 u86 86),(R (R Z7473 u64 64) u128 128),Z242⟩,⟨Z1302,(R (R Z4763 u78 78) u86 86),Z1302,Z1302⟩,⟨(R u106 Z2187 106),Z5387,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6312,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4270,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1510,(R Z4873 u78 78),Z1510,Z1510⟩,⟨(R u47 Z2463 47),(R (R Z5505 u63 63) u91 91),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3353,Z6764,Z3353,Z3353⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4405,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u4 Z1836 4),(R Z5111 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,(R Z5692 u63 63),Z2705,Z2705⟩,⟨Z3644,Z6949,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3990 u78 78) u91 91),(R (R Z7277 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1099,Z4652,Z1099,Z1099⟩,⟨Z2052,Z5278,Z2052,Z2052⟩,⟨(R Z2906 u128 128),(R Z5868 u63 63),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4178 u86 86),Z7525,(R Z328 u79 79)⟩,⟨Z1335,(R (R Z4783 u63 63) u78 78),Z1335,Z1335⟩,⟨(R Z2237 u111 111),(R Z5411 u63 63),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3072,Z6425,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z563 4),Z4301,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4891 u78 78),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5540,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3454,Z6795,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z854 65),Z4486,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1885 53),(R Z5142 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z5735,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3729,(R Z7023 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4025 u78 78),(R Z7316 u46 46),(R u4 Z157 4)⟩,⟨(R u95 Z1163 95),(R Z4690 u63 63),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨Z2076,(R Z5312 u63 63),Z2076,Z2076⟩,⟨(R u121 Z2930 121),Z6062,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4200,(R Z7648 u46 46),(R u68 Z365 68)⟩,⟨Z1409,(R (R Z4807 u78 78) u91 91),Z1409,Z1409⟩,⟨Z2273,(R (R Z5446 u91 91) u109 109),Z2273,Z2273⟩,⟨(R Z3103 u128 128),(R Z6556 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4334 u91 91),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R Z1734 u42 42),(R Z5066 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,(R Z5571 u63 63),Z2613,Z2613⟩,⟨Z3539,(R Z6844 u46 46),Z3539,Z3539⟩⟩,⟨⟨Z922,(R Z4522 u109 109),Z922,Z922⟩,⟨Z1952,(R Z5175 u86 86),Z1952,Z1952⟩,⟨(R u117 Z2751 117),Z5799,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3787,Z7071,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4121 u86 86),(R Z7388 u46 46),(R u68 Z173 68)⟩,⟨(R u96 Z1226 96),(R Z4725 u63 63),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2163 106),Z5338,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2946,Z6236,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),Z4242,(R (R Z7753 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1472,(R Z4845 u78 78),Z1472,Z1472⟩,⟨Z2388,(R (R Z5480 u63 63) u91 91),Z2388,Z2388⟩,⟨(R Z3205 u128 128),Z6716,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z664,(R (R Z4367 u63 63) u91 91),Z664,Z664⟩,⟨Z1790,(R (R Z5087 u63 63) u86 86),Z1790,Z1790⟩,⟨Z2669,(R Z5672 u109 109),Z2669,Z2669⟩,⟨Z3583,Z6912,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z987 4),(R Z4550 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z5203,Z1974,Z1974⟩,⟨(R u117 Z2784 117),(R Z5823 u109 109),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3832,Z7131,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3963,Z7200,(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R Z4633 u109 109),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2026,Z5231,Z2026,Z2026⟩,⟨Z2859,(R Z5852 u63 63),Z2859,Z2859⟩⟩,⟨⟨Z250,(R (R Z4160 u86 86) u109 109),(R (R Z7488 u64 64) u128 128),Z250⟩,⟨Z1310,(R (R (R Z4767 u63 63) u78 78) u86 86),Z1310,Z1310⟩,⟨(R u47 Z2194 47),(R Z5394 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z3003 57),(R (R Z6346 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z523,(R Z4282 u109 109),Z523,Z523⟩,⟨Z1520,(R (R Z4877 u78 78) u109 109),Z1520,Z1520⟩,⟨Z2495,Z5521,Z2495,Z2495⟩,⟨Z3373,Z6769,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z767 15),Z4412,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u68 Z1851 68),(R Z5127 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2710,Z5698,Z2710,Z2710⟩,⟨Z3672,Z6965,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3996 u78 78),(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,Z4673,Z1129,Z1129⟩,⟨Z2060,(R Z5288 u109 109),Z2060,Z2060⟩,⟨(R Z2910 u128 128),(R Z5872 u63 63),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4185 u63 63) u86 86),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1339,(R Z4790 u78 78),Z1339,Z1339⟩,⟨(R Z2241 u111 111),(R Z5419 u91 91),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3076,Z6454,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z577 68),Z4306,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4898 u78 78),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2581,Z5556,Z2581,Z2581⟩,⟨Z3489,(R Z6802 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z879,Z4497,Z879,Z879⟩,⟨(R u117 Z1909 117),(R (R Z5147 u63 63) u86 86),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z5745,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3739,(R (R Z7036 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4033 u78 78),(R (R Z7342 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R u95 Z1169 95),Z4697,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2080,(R Z5318 u91 91),Z2080,Z2080⟩,⟨(R u121 Z2934 121),Z6106,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4218,(R (R Z7666 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u96 Z1431 96),(R Z4815 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2278,(R Z5457 u91 91),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6628 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4346 u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u106 Z1743 106),(R Z5071 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2639,(R Z5580 u63 63),Z2639,Z2639⟩,⟨Z3547,(R (R Z6873 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨(R Z964 u91 91),Z4530,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1961,(R Z5181 u86 86),Z1961,Z1961⟩,⟨(R u53 Z2755 53),(R Z5810 u63 63),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3799,(R Z7078 u46 46),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4126 u86 86),Z7398,(R u1 Z186 1)⟩,⟨(R u57 Z1239 57),(R Z4730 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2173 106),(R Z5355 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2951 57),Z6250,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4249 u63 63),(R (R Z7768 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u95 Z1476 95),(R Z4850 u78 78),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u47 Z2403 47),(R (R Z5485 u91 91) u109 109),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3209,Z6732,Z3209,Z3209⟩⟩,⟨⟨(R Z676 u46 46),Z4378,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1813,(R (R Z5093 u86 86) u91 91),Z1813,Z1813⟩,⟨Z2690,Z5677,Z2690,Z2690⟩,⟨Z3591,Z6918,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1004 68),Z4604,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u47 Z1982 47),(R Z5210 u91 91),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2806,(R Z5830 u109 109),Z2806,Z2806⟩,⟨Z3859,(R (R Z7162 u64 64) u128 128),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3978 u78 78) u86 86),(R (R Z7214 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),(R Z4641 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,Z5247,Z2030,Z2030⟩,⟨(R Z2881 u64 64),(R Z5859 u63 63),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4165 u86 86),Z7502,(R Z277 u86 86)⟩,⟨Z1316,(R Z4773 u78 78),Z1316,Z1316⟩,⟨Z2217,Z5400,Z2217,Z2217⟩,⟨(R u121 Z3026 121),Z6358,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4288,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1539 96),(R (R Z4881 u78 78) u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z5526,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3413,(R (R Z6778 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4417 u63 63),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1859 68),(R Z5133 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2716,(R Z5707 u63 63),Z2716,Z2716⟩,⟨Z3679,Z6982,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4006 u78 78),Z7297,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1150 u31 31),Z4679,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2065,(R Z5297 u63 63),Z2065,Z2065⟩,⟨(R u57 Z2918 57),Z5970,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4189,Z7578,(R u4 Z341 4)⟩,⟨(R Z1363 u31 31),(R Z4795 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2264 u42 42),(R Z5424 u91 91),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3092,(R (R Z6492 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z586 68),(R Z4311 u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z4902 u63 63) u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2598,(R Z5560 u109 109),Z2598,Z2598⟩,⟨Z3527,Z6812,Z3527,Z3527⟩⟩,⟨⟨Z899,Z4508,Z899,Z899⟩,⟨Z1931,(R (R Z5164 u63 63) u86 86),Z1931,Z1931⟩,⟨(R u117 Z2742 117),(R Z5749 u63 63),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3775,Z7053,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4040 u78 78),Z7355,(R u68 Z165 68)⟩,⟨Z1182,(R Z4705 u63 63),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R (R Z5326 u63 63) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R (R Z6168 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4225,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1436,(R Z4820 u78 78),Z1436,Z1436⟩,⟨(R u106 Z2282 106),(R Z5462 u91 91),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4354 u91 91),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1750,(R Z5076 u86 86),Z1750,Z1750⟩,⟨Z2649,(R Z5585 u63 63),Z2649,Z2649⟩,⟨Z3568,(R (R Z6883 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R Z969 u91 91),Z4538,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1965,(R (R Z5189 u63 63) u86 86),Z1965,Z1965⟩,⟨(R u53 Z2759 53),(R Z5815 u63 63),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3806,Z7089,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4132 u86 86) u91 91),(R (R Z7422 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2177 106),(R Z5362 u63 63),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2974 121),Z6272,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z452,(R Z4256 u91 91),(R (R Z7822 u64 64) u128 128),Z452⟩,⟨(R u95 Z1487 95),(R Z4855 u78 78),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z5491 u91 91),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3327,Z6742,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z707 15),(R Z4390 u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,(R (R Z5100 u86 86) u91 91),Z1818,Z1818⟩,⟨Z2695,(R Z5682 u109 109),Z2695,Z2695⟩,⟨Z3596,Z6930,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1012 68),Z4610,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,(R Z5215 u91 91),Z1990,Z1990⟩,⟨(R u53 Z2818 53),(R (R Z5834 u63 63) u109 109),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3866,Z7174,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27069 ok27069)
